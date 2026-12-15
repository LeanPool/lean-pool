/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149EffectDualAlgebra
public import LeanPool.C149.C149NativeFixedComparison
public import LeanPool.C149.C149ScalarEffectDuality

/-! Appendix D's exact attained scalar dual. The matrix and actual native
statements derive primal attainment, a multiplier in [0,1], complementary
slackness and the positive-part expression. No supporting line, dual formula,
or exchange over generators is a premise of the public conclusions. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.ComparisonEffects
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateOperators
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The literal fixed-generator optimum is both an attained primal maximum
and the attained minimum of the stated positive-part dual on [0,1]. -/
theorem fixedValue_attained_dual (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi : ℝ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0) (hxi : 0 ≤ xi)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    IsLeast ((dualObjective tau G0 G1 B0 B1 xi) '' Icc 0 1) (fixedValue tau G0 G1 B0 B1 xi) ∧
      ∃ E : Matrix H H ℂ, ∃ lambda : ℝ, Effect E ∧ X tau G0 G1 E≤xi ∧
        lambda∈Icc 0 1 ∧ lambda*(xi-X tau G0 G1 E)=0 ∧
        fixedValue tau G0 G1 B0 B1 xi=Y tau B0 B1 E ∧
        dualObjective tau G0 G1 B0 B1 xi lambda=Y tau B0 B1 E ∧
        ∀ F : Matrix H H ℂ, Effect F →
          Y tau B0 B1 F-lambda*X tau G0 G1 F≤Y tau B0 B1 E-lambda*X tau G0 G1 E := by
  obtain ⟨E,hE,hXE,heq,hm⟩ := exists_fixedValue_maximizer tau G0 G1 B0 B1 xi htau hG0 hG1 hcomp hxi
  let p : ℝ×ℝ := (X tau G0 G1 E,Y tau B0 B1 E)
  have hp : p∈payoffs tau G0 G1 B0 B1 := ⟨E,hE,rfl⟩
  have hopt : ∀q∈payoffs tau G0 G1 B0 B1, q.1≤xi → q.2≤p.2 := by
    rintro q ⟨F,hF,rfl⟩ hXF
    exact hm F hF hXF
  obtain ⟨lambda,hlambda,hslack,hsupport⟩ := C149ScalarDuality.exists_supporting_multiplier
    (payoffs_convex tau G0 G1 B0 B1)
    (zero_mem_payoffs tau G0 G1 B0 B1 htau hG0 hG1 hcomp hB0 hB1 hBG0 hBG1)
    (payoffs_bounds tau G0 G1 B0 B1 htau hB0 hB1 hBG0 hBG1) hxi hp hXE hopt
  have hs : ∀F : Matrix H H ℂ, Effect F →
      Y tau B0 B1 F-lambda*X tau G0 G1 F≤Y tau B0 B1 E-lambda*X tau G0 G1 E := by
    intro F hF
    exact hsupport (X tau G0 G1 F,Y tau B0 B1 F) ⟨F,hF,rfl⟩
  have hd := dual_eq_of_support tau G0 G1 B0 B1 E xi lambda hE hslack
    hG0.posSemidef.isHermitian hG1.posSemidef.isHermitian
    hB0.posSemidef.isHermitian hB1.posSemidef.isHermitian hs
  constructor
  · refine ⟨⟨lambda,hlambda,hd.trans heq.symm⟩,?_⟩
    rintro z ⟨mu,hmu,rfl⟩
    rw [heq]
    exact weak_duality tau G0 G1 B0 B1 E xi mu hE hXE hmu.1
      hG0.posSemidef.isHermitian hG1.posSemidef.isHermitian
      hB0.posSemidef.isHermitian hB1.posSemidef.isHermitian
  · exact ⟨E,lambda,hE,hXE,hlambda,hslack,heq,hd,hs⟩

/-- The zero budget is included exactly. Multiplier one already attains zero,
because every actual effect obeys Y≤X and the constructed zero-cost effect
has Y=0. No endpoint continuity assumption is required. -/
theorem zero_budget_multiplier_one (tau G0 G1 B0 B1 : Matrix H H ℂ)
    (htau : 0 ≤ tau) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hcomp : G0 * tau * G1 = 0)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hBG0 : B0 ≤ G0) (hBG1 : B1 ≤ G1) :
    dualObjective tau G0 G1 B0 B1 0 1=0 := by
  obtain ⟨E,hE,hX,hY⟩ := exists_zeroCost_zeroValue_effect tau G0 G1 B0 B1
    htau hG0 hG1 hcomp hB0 hB1 hBG0 hBG1
  have hs : ∀F : Matrix H H ℂ, Effect F →
      Y tau B0 B1 F-1*X tau G0 G1 F≤Y tau B0 B1 E-1*X tau G0 G1 E := by
    intro F hF
    have h := (objective_bounds tau G0 G1 B0 B1 F htau hF hB0 hB1 hBG0 hBG1).2
    simp only [one_mul,hX,hY,sub_zero]
    linarith
  have hd := dual_eq_of_support tau G0 G1 B0 B1 E 0 1 hE (by simp [hX])
    hG0.posSemidef.isHermitian hG1.posSemidef.isHermitian
    hB0.posSemidef.isHermitian hB1.posSemidef.isHermitian hs
  exact hd.trans hY

/-- Equation effectdual for the actual compatible crossed-cap generators and
actual B_i integrals. The optimum is the supremum over the original C0,C1
comparisons, is attained there, and is an attained scalar minimum on [0,1]. -/
theorem native_fixedRate_attained_dual (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (htau : tau.PosDef) (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hg0 : ∀ i, 0 ≤ g0 i) (hg1 : ∀ i, 0 ≤ g1 i)
    (hcap0 : ∀ i, g0 i ≤ beta) (hcap1 : ∀ i, g1 i ≤ alpha)
    (hcomp : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1)
      (nativeFixedValue tau c beta xi F0 F1 g0 g1) ∧
    nativeFixedValue tau c beta xi F0 F1 g0 g1 ∈ nativeFixedValues tau c beta xi F0 F1 g0 g1 := by
  obtain ⟨hG0,hG1,hB0,hB1,hBG0,hBG1⟩ := native_data_bounds c alpha beta hc hc1 hb hab
    F0 F1 g0 g1 hg0 hg1 hcap0 hcap1
  constructor
  · rw [nativeFixedValue_eq_fixedValue tau c beta xi htau hc hc1 F0 F1 g0 g1]
    exact (fixedValue_attained_dual tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi
      htau.posSemidef.nonneg hG0 hG1 hcomp hxi hB0 hB1 hBG0 hBG1).1
  · exact nativeFixedValue_mem tau c beta xi htau hc hc1 hxi F0 F1 g0 g1 hg0 hg1 hcomp

end C149.ComparisonEffects
