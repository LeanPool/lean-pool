/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.InvariantKernel
public import LeanPool.LiYau.Vector.Version
public import LeanPool.LiYau.Vector.Weak

/-! # Testing pointwise Li–Yau estimates on smooth kernel sections -/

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

/-- The logarithmic Li–Yau gradient estimate for positive smooth heat solutions on every strip. -/
def SmoothEstimate (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (a b δ : ℝ) : Prop :=
  ∀ T : ℝ, ∀ u, Solution μ V (Ioo 0 T) univ u →
    (∀ r ∈ Ioo 0 T, ∀ x, 0 < u r x) →
    ∀ t ∈ Ioo 0 T, ∀ x, horizontalPair V (log ∘ u t) (log ∘ u t) x -
      δ * timeD (fun r => log ∘ u r) t x ≤ b + a/t

theorem solution_iff_caloric (o : IsOpen J) (p : IsOpen U) :
    Solution μ V J U u ↔
      VectorForm.Caloric (invariant V) (fun i _ => -haarDiv μ (V i)) u (J ×ˢ U) := by
  have e (v : X → ℝ) (x : X) :
      VectorForm.laplace (invariant V) (fun i _ => -haarDiv μ (V i)) v x =
        laplace μ V v x := by
    simp only [VectorForm.laplace,neg_mul,sub_neg_eq_add]
    rfl
  constructor
  · intro l z hz
    filter_upwards [(o.prod p).mem_nhds hz] with w hw
    exact ⟨l.1 _ hw.1 _ hw.2,(l.2 _ hw.1 _ hw.2).trans (e _ _).symm⟩
  intro l
  exact ⟨fun s i x j => (l (s,x) ⟨i,j⟩).self_of_nhds.1,
    fun s i x j => (l (s,x) ⟨i,j⟩).self_of_nhds.2.trans (e _ _)⟩

variable {a b δ T : ℝ}

theorem Solution.positiveWeak (s : Solution μ V (Ioo 0 T) univ u)
    (l : ∀ r ∈ Ioo 0 T, ∀ x, 0 < u r x) : (form μ V).PositiveWeak T u := by
  have c := (solution_iff_caloric isOpen_Ioo isOpen_univ).mp s
  have w := c.weak (invariant_adjoint μ V) isOpen_Ioo isOpen_univ
  exact ⟨w,Eventually.of_forall fun z i => l _ i.1 _⟩

variable [PreconnectedSpace X] (h : Hormander V)
include h
namespace Hormander

theorem kernel_of_smooth {p : ℝ → X → X → ℝ} (K : (dirichlet μ V).Kernel p)
    (e : SmoothEstimate μ V a b δ) :
    (dirichlet μ V).HasLY ((identify μ V).dominant (dirichlet μ V)) p a b δ := by
  intro t j x
  have q := (h.smooth_kernel K).rows
  have c : CMDiff ∞ (fun z => Real.log (p t x z)) := fun z =>
    (Real.contDiffAt_log.mpr (K.pos _ j x z).ne').contMDiffAt.comp z (q x _ j z).space
  have l := e (t+1) _ (h.kernel_solution K x _) (fun s i => K.pos s i.1 x)
    t ⟨j,by linarith⟩
  filter_upwards [(identify μ V).gamma_smooth ((identify μ V).dominant (dirichlet μ V)) c] with y hy
  have r := l y
  change horizontalPair V (fun z => log (p t x z)) (fun z => log (p t x z)) y -
    δ * deriv (fun s => log (p s x y)) t ≤ b + a/t at r
  rw [((q x t j y).time.log (K.pos t j x y).ne').deriv] at r
  rw [hy,add_assoc]
  exact sub_le_iff_le_add'.mp r

end Hormander

end Horizontal
end
end LiYau
