/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Application

/-! # First-power pointwise horizontal gradient estimates for the constructed heat kernel -/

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
variable [IsIsometricSMul X X] {R c : ℝ} (A : HorizontalMetric V)
include A

theorem local_gradient (μ : Measure X) [μ.IsHaarMeasure] (hc : 1 ≤ c)
    (Dbl : VolumeBound μ R c) (hR : 0 < R) :
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        localGroupCost hc * exp (localGroupCost hc * (localGroupA hc/R^2*t)) *
          ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  let : CompleteSpace X := complete_left X
  let h := dirichlet μ V
  have B := identify μ V
  have d := B.dominant h
  have m := B.intrinsic h A
  let : ProperSpace X := h.intrinsic_proper d m
  obtain ⟨p,H,_⟩ := kernel_LY A μ hc Dbl hR
  refine ⟨p,H,fun t ht f u k x => ?_⟩
  obtain ⟨a,e⟩ := B.mem _ u k
  have i := B.heat_smooth H ht u k
  let C := localGroupCost hc * exp (localGroupCost hc * (localGroupA hc/R^2*t))
  have b : ⇑(h.formSlope d a) =ᵐ[μ] horizontalNorm V f := by
    filter_upwards [h.formSlope_rep d e,B.gamma_core d u k] with y hy hz
    rw [hy,hz];rfl
  have q : ∀ᵐ x ∂μ, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
      C * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
    filter_upwards [B.gamma_smooth d i,H.group_local_gradient d (B.leftKernel H) m hc Dbl hR ht e]
      with x hx hy
    rw [hx] at hy
    refine hy.trans_eq (congrArg (C * ·) ?_)
    apply integral_congr_ae
    filter_upwards [B.gamma_core d u k] with y he
    rw [he]
    rfl
  exact closure_minimal Subset.rfl
    (isClosed_le (horizontalNorm_continuous V i) (continuous_const.mul (H.pair_continuous ht b)))
    (Measure.dense_of_ae q x)

theorem global_gradient (μ : Measure X) [μ.IsHaarMeasure] (hc : 1 ≤ c)
    (Dbl : ∀ r > 0, VolumeBound μ r c) :
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        groupCost hc * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  let : CompleteSpace X := complete_left X
  obtain ⟨p,H,_⟩ := kernel_LY A μ hc (Dbl 1 one_pos) one_pos
  have B := identify μ V
  exact ⟨p,H,fun _ ht _ u k => B.endpoint _ H (B.intrinsic (dirichlet μ V) A) hc Dbl ht u k⟩

theorem dimension_gradient (μ : Measure X) [μ.IsHaarMeasure] {Q : ℕ} {T : X → X}
    (l : ∀ x, dist (T x) 1 = 2 * dist x 1)
    (v : MeasurePreserving T (((2 : ENNReal) ^ Q) • μ) μ) :
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        homogeneousCost Q * ∫ y, p t x y * horizontalNorm V f y ∂μ :=
  global_gradient A μ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (fun r _ => dilation_doubling l v r)

end Horizontal
end
end LiYau
