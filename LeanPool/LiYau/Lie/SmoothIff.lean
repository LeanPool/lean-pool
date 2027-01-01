/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.SmoothEstimate

/-! # Equivalence of smooth and kernel inequalities with the same constants -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

variable {a b δ T M : ℝ} {w : ℝ → X → ℝ}

theorem Solution.pointwise (s : Solution μ V (Ioo 0 T) univ u)
    (h : (dirichlet μ V).SolutionLY ((identify μ V).dominant (dirichlet μ V)) T M b δ u w)
    (i : t ∈ Ioo 0 T) (y : X) :
    horizontalPair V (log ∘ u t) (log ∘ u t) y -
      δ * timeD (fun r => log ∘ u r) t y ≤ b + M/t := by
  have c := (solution_iff_caloric isOpen_Ioo isOpen_univ).mp s
  obtain ⟨a,p,l,_,q⟩ := h
  have b₀ : ContinuousOn w.uncurry (Ioo 0 T ×ˢ univ) := by
    simpa only [iteratedDeriv_zero,Function.uncurry_def] using l 0
  have z {s : ℝ} (hs : s ∈ Ioo 0 T) := VectorForm.agree isOpen_Ioo c.continuous b₀ a hs
  have j := z i
  have m (x : X) : 0 < u t x := j ▸ p _ i x
  have H' (x : X) := c.joint (show (t,x) ∈ Ioo 0 T ×ˢ (univ : Set X) from ⟨i,mem_univ _⟩)
  let f := fun x => Real.log (u t x)
  have g : CMDiff ∞ f := fun x =>
    (Real.contDiffAt_log.mpr (m x).ne').contMDiffAt.comp x (H' x).space
  have r : CMDiff ∞ (timeD u t) := fun x => (H' x).dt.space
  have d := r.continuous.div (show CMDiff ∞ (u t) from fun x => (H' x).space).continuous
    (fun x => (m x).ne')
  have e : ∀ᵐ x ∂μ, horizontalPair V f f x - δ * (timeD u t x / u t x) ≤ b + M / t := by
    filter_upwards [(identify μ V).gamma_smooth ((identify μ V).dominant (dirichlet μ V)) g,
      (q _ i).2] with x hx hq
    have v : (fun s => w s x) =ᶠ[𝓝 t] fun s => u s x :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds i) fun _ hs => congrFun (z hs) x
    rw [j,v.deriv_eq,add_assoc] at hq
    rw [← hx,sub_le_iff_le_add']
    exact hq
  change horizontalPair V f f y - δ * deriv (fun s => Real.log (u s y)) t ≤ b + M / t
  rw [((H' y).time.log (m y).ne').deriv]
  exact closure_minimal Subset.rfl (isClosed_le
    ((horizontalPair_continuous V g g).sub (continuous_const.mul d)) continuous_const)
      (Measure.dense_of_ae e y)


theorem smooth_of_weak (e : WeakEstimate μ V a b δ) : SmoothEstimate μ V a b δ := by
  intro T u s p t i x
  obtain ⟨w,j⟩ := e T (i.1.trans i.2) u (s.positiveWeak p)
  exact s.pointwise j i x

variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

theorem smooth_iff :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ↔ SmoothEstimate μ V a b δ) := by
  have e := h.weak_iff μ
  have f := h.estimates μ
  have g := h
  intro _ a b δ i j k
  refine ⟨fun l => smooth_of_weak ((e a b δ i j k).mp l),fun l => ?_⟩
  obtain ⟨_,_,_,_,_,_,⟨p,K,_⟩,_⟩ := f
  have w : Hormander V := g
  exact ⟨p,K,w.kernel_of_smooth K l⟩

end Hormander

end Horizontal
end
end LiYau
