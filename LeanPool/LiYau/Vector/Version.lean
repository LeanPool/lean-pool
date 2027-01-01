/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Laplacian
public import LeanPool.LiYau.Vector.Weak
public import LeanPool.LiYau.Form.IntrinsicLY
public import LeanPool.LiYau.Vector.Log
public import LeanPool.LiYau.Vector.ClassicalLY

/-! # Continuous representatives of classical solutions agree everywhere -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)

variable {T : ℝ} {u w : ℝ → X → ℝ} {L : Set ℝ}

omit [BorelSpace X] [μ.Regular] [SigmaFinite μ] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsManifold I ∞ X] in
theorem agree (o : IsOpen L) (c : ContinuousOn u.uncurry (L ×ˢ univ))
    (j : ContinuousOn w.uncurry (L ×ˢ univ))
    (a : ∀ᵐ s ∂volume, s ∈ L → w s =ᵐ[μ] u s) (i : t ∈ L) : w t = u t := by
  have e : ∀ᵐ s ∂volume, s ∈ L → w s = u s := by
    filter_upwards [a] with s h hs
    have d : Continuous (u s) := continuous_iff_continuousAt.mpr fun y =>
      (c.continuousAt ((o.prod isOpen_univ).mem_nhds (show (s,y) ∈ L ×ˢ univ from
        ⟨hs,mem_univ _⟩))).comp_of_eq (continuousAt_const.prodMk_nhds continuousAt_id) rfl
    have b : Continuous (w s) := continuous_iff_continuousAt.mpr fun y =>
      (j.continuousAt ((o.prod isOpen_univ).mem_nhds (show (s,y) ∈ L ×ˢ univ from
        ⟨hs,mem_univ _⟩))).comp_of_eq (continuousAt_const.prodMk_nhds continuousAt_id) rfl
    exact Measure.eq_of_ae_eq (h hs) b d
  ext x
  have r : (fun s => w s x) =ᵐ[volume.restrict L] fun s => u s x :=
    (ae_restrict_iff' o.measurableSet).mpr (e.mono fun s h hs => congrFun (h hs) x)
  exact Measure.eqOn_of_ae_eq r
    (j.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ x⟩))
    (c.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ x⟩))
    (by rw [o.interior_eq]; exact subset_closure) i


theorem Caloric.of_version (c : Caloric V A u (Ioo 0 T ×ˢ univ))
    (h : (hV).SolutionLY dV T M 0 δ u w) (i : t ∈ Ioo 0 T) (y : X) :
    LogBound V u t y δ M := by
  obtain ⟨a,p,l,_,q⟩ := h
  have b : ContinuousOn w.uncurry (Ioo 0 T ×ˢ univ) := by
    simpa only [iteratedDeriv_zero,Function.uncurry_def] using l 0
  have z {s : ℝ} (hs : s ∈ Ioo 0 T) := agree isOpen_Ioo c.continuous b a hs
  have j := z i
  have m (x : X) : 0 < u t x := j ▸ p _ i x
  have H' (x : X) := c.joint (show (t,x) ∈ Ioo 0 T ×ˢ (univ : Set X) from ⟨i,mem_univ _⟩)
  let f := fun x => Real.log (u t x)
  have g : CMDiff ∞ f := fun x =>
    (Real.contDiffAt_log.mpr (m x).ne').contMDiffAt.comp x (H' x).space
  have r : CMDiff ∞ (dt u t) := fun x => (H' x).dt.space
  have d := r.continuous.div (show CMDiff ∞ (u t) from fun x => (H' x).space).continuous
    (fun x => (m x).ne')
  have e : ∀ᵐ x ∂μ, horizontalPair V f f x - δ * (dt u t x / u t x) ≤ M / t := by
    filter_upwards [gamma_smooth D g,(q _ i).2] with x hx hq
    have v : (fun s => w s x) =ᶠ[𝓝 t] fun s => u s x :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds i) fun _ hs => congrFun (z hs) x
    rw [j,v.deriv_eq,add_zero] at hq
    rw [← hx,sub_le_iff_le_add']
    exact hq
  unfold LogBound
  rw [((H' y).time.log (m y).ne').deriv]
  exact closure_minimal Subset.rfl (isClosed_le
    ((horizontalPair_continuous V g g).sub (continuous_const.mul d)) continuous_const)
      (Measure.dense_of_ae e y)

end VectorForm
end
end LiYau
