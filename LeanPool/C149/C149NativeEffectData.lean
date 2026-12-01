/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EffectPayoffs

/-! The fixed-generator effect problem instantiated by the actual capped
rate generators and literal accepted B_i matrix integrals. The source's
compatibility is retained exactly; all operator bounds are discharged. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateOperators
variable {H : Type*} [Fintype H] [DecidableEq H]

theorem rateMatrix_nonneg (F : Matrix.unitaryGroup H ℂ) (g : H → ℝ)
    (hg : ∀ i, 0 ≤ g i) : 0≤rateMatrix F g := by
  have hd : (Matrix.diagonal (fun i => (g i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0:ℂ)≤(g i:ℂ)
      exact Complex.nonneg_iff.mpr ⟨hg i,by simp⟩)
  exact (hd.mul_mul_conjTranspose_same (F:Matrix H H ℂ)).nonneg

theorem native_data_bounds (c alpha beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hb : 0 ≤ beta) (hab : alpha ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ alpha) :
    0≤rateMatrix F0 g0 ∧ 0≤rateMatrix F1 g1 ∧
    0≤B0 c beta F0 F1 g0 g1 ∧ 0≤B1 c beta F0 F1 g0 g1 ∧
    B0 c beta F0 F1 g0 g1≤rateMatrix F0 g0 ∧
    B1 c beta F0 F1 g0 g1≤rateMatrix F1 g1 := by
  have hG0 := rateMatrix_nonneg F0 g0 hg0
  have hG1 := rateMatrix_nonneg F1 g1 hg1
  have ha : 0≤1-c^2 := by nlinarith
  have hB := B_bounds_crossed_caps c alpha beta hc hc1 hb hab F0 F1 g0 g1
    hg0 hg1 hcap0 hcap1
  exact ⟨hG0,hG1,(smul_nonneg ha hG0).trans hB.1,
    (smul_nonneg ha hG1).trans hB.2.2.1,hB.2.1,hB.2.2.2⟩

theorem native_output_eq_Y (tau E : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) :
    physicalRateOutput (sandwich tau E) (tau-sandwich tau E) c beta F0 F1 g0 g1 =
      Y tau (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) E :=
  physicalRateOutput_eq_trace_B _ _ c beta hc hc1 F0 F1 g0 g1

/-- Primal attainment for the literal native fixed-rate problem. The effect,
its input budget and maximum over every complex effect are all conclusions. -/
theorem exists_native_effect_maximizer (tau : Matrix H H ℂ) (c beta xi : ℝ)
    (htau : 0 ≤ tau) (hc : 0 ≤ c) (hc1 : c < 1) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcomp : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    ∃ E : Matrix H H ℂ, Effect E ∧
      X tau (rateMatrix F0 g0) (rateMatrix F1 g1) E≤xi ∧
      ∀ F : Matrix H H ℂ, Effect F →
        X tau (rateMatrix F0 g0) (rateMatrix F1 g1) F≤xi →
        physicalRateOutput (sandwich tau F) (tau-sandwich tau F) c beta F0 F1 g0 g1 ≤
        physicalRateOutput (sandwich tau E) (tau-sandwich tau E) c beta F0 F1 g0 g1 := by
  simpa only [native_output_eq_Y tau _ c beta hc hc1 F0 F1 g0 g1] using
    exists_effect_maximizer tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi htau
      (rateMatrix_nonneg F0 g0 hg0) (rateMatrix_nonneg F1 g1 hg1) hcomp hxi

/-- The positive-part theorem used here is an actual proved spectral theorem,
including an attained orthogonal spectral projector, not a supplied formula. -/
theorem attained_positive_part (A : Matrix H H ℂ) (hA : A.IsHermitian) :
    (∀ E : Matrix H H ℂ, Effect E → rTr (E*A)≤rTr A⁺) ∧
      ∃ E : Matrix H H ℂ, Effect E ∧ E*E=E ∧ rTr (E*A)=rTr A⁺ := by
  have hp := C003B.PositiveTrace.posTr_variational hA
  refine ⟨hp.1, C003B.PositiveTrace.spectralEffect hA,
    C003B.PositiveTrace.spectralEffect_isEffect hA,?_,?_⟩
  · unfold C003B.PositiveTrace.spectralEffect
    rw [← map_mul,Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  · rw [C003B.PositiveTrace.spectralEffect_mul]

end C149.ComparisonEffects
