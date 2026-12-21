/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.GroupGrowth

/-! # First-power gradient estimates for the entire horizontal form and smooth test data -/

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
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

omit h in
/-- A heat kernel gradient domination estimate with coefficient `b` at each positive time. -/
def GradientEstimate (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (b : ℝ → ℝ) : Prop :=
  let D := dirichlet μ V
  let d := (identify μ V).dominant D
  ∃ p, D.Kernel p ∧
    (∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f → ∀ x,
      horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        b t * ∫ y, p t x y * horizontalNorm V f y ∂μ) ∧
    ∀ t > 0, ∀ f : X → ℝ, (∃ a, ⇑((form μ V).j a) =ᵐ[μ] f) →
      ∀ᵐ x ∂μ, √(D.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
        b t * ∫ y, p t x y * √(D.localGamma d f y) ∂μ

omit h [PreconnectedSpace X] in
theorem GradientEstimate.mono {a b : ℝ → ℝ} (j : GradientEstimate μ V a)
    (l : ∀ t > 0, a t ≤ b t) : GradientEstimate μ V b := by
  obtain ⟨p,K,s,o⟩ := j
  refine ⟨p,K,?_,?_⟩
  · intro t i f c k x
    apply (s t i f c k x).trans
    apply mul_le_mul_of_nonneg_right (l t i)
    exact integral_nonneg fun y => mul_nonneg (K.pos t i x y).le (sqrt_nonneg _)
  intro t i f c
  filter_upwards [o t i f c] with x e
  exact e.trans (mul_le_mul_of_nonneg_right (l t i)
    (integral_nonneg fun y => mul_nonneg (K.pos t i x y).le (sqrt_nonneg _)))

theorem gradient :
    let : MetricSpace X := h.generates.metric
    ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun t => C * exp (C*t)) := by
  have b := h.generates.control
  obtain ⟨r,p,c,q,d⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) a.metric
  let K := localGroupCost q
  let L := K * (localGroupA q / r^2)
  let C := max K L
  have j : GradientEstimate μ V (fun t => K * exp (K * (localGroupA q/r^2*t))) := by
    obtain ⟨p₁,H,s⟩ := local_gradient a.metric μ q d p
    refine ⟨p₁,H,s,?_⟩
    rintro t i f ⟨v,e⟩
    exact H.group_local_gradient _ (B.leftKernel H) m q d p i e
  have u : 1 ≤ K := localGroupCost_one q
  refine ⟨C,u.trans (le_max_left _ _),GradientEstimate.mono μ j ?_⟩
  intro t i
  rw [← mul_assoc K _ t]
  exact mul_le_mul (le_max_left _ _) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right K L) i.le)) (exp_pos _).le
    (zero_le_one.trans (u.trans (le_max_left _ _)))

theorem gradient_global :
    let : MetricSpace X := h.generates.metric
    (∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) →
      ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun _ => C) := by
  have b := h.generates.control
  intro
  rintro ⟨c,q,d⟩
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  have B := identify μ V
  have m := B.intrinsic (dirichlet μ V) a.metric
  obtain ⟨p,H,s⟩ := global_gradient a.metric μ q d
  refine ⟨_,groupCost_one q,p,H,s,?_⟩
  rintro t i f ⟨v,e⟩
  exact H.group_gradient _ (B.leftKernel H) m q d i e

end Hormander
end Horizontal
end
end LiYau
