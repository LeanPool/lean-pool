/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173RightActionJet
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Strong Lp Taylor bounds for the physical path action -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped ENNReal Nat

namespace C173

noncomputable section

/-- The scalar coefficient of the polynomial jet-error envelope. -/
def actionJetEnvelopeConstant (n : ℕ) (C : ℝ) : ℝ :=
  Real.exp C / ((n+1)! : ℝ) + ∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (q.choose j : ℝ) / (q ! : ℝ)

private theorem actionJetEnvelopeConstant_nonneg (n : ℕ) (C : ℝ) :
    0 ≤ actionJetEnvelopeConstant n C := by
  unfold actionJetEnvelopeConstant
  positivity

/-- The degree truncation has a common polynomial majorant in the path's
linear and quadratic action variables. -/
theorem physicalActionJet_polynomial_error (n : ℕ) {C a b u : ℝ}
    (hC : 0 ≤ C) (ha : -C ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp (-u*a-u^2*b) - physicalActionJet n a b u| ≤
      (u^(n+1) * actionJetEnvelopeConstant n C) * (1+|a|+b)^(n+1) := by
  let M := 1+|a|+b
  have hM : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg a, hb]
  have hM0 := zero_le_one.trans hM
  have haM : |a| ≤ M := by dsimp [M]; linarith only [hb]
  have hbM : b ≤ M := by dsimp [M]; linarith only [abs_nonneg a]
  have habM : |a|+b ≤ M := by dsimp [M]; linarith
  have hsum :
      (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), |actionJetRow a b q j|) ≤
        (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (q.choose j : ℝ) / (q ! : ℝ)) * M^(n+1) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro j hj
    have hjq := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hqn := (Finset.mem_range.mp hq).le
    have hprod :
        |a|^(q-j) * b^j ≤ M^(n+1) := by
      calc
        _ ≤ M^(q-j) * M^j := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) haM _)
          (pow_le_pow_left₀ hb hbM _) (pow_nonneg hb _) (pow_nonneg hM0 _)
        _ ≤ _ := by
          rw [← pow_add, Nat.sub_add_cancel hjq]
          exact pow_le_pow_right₀ hM hqn
    simp only [actionJetRow, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hb,
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (q.choose j : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (q ! : ℝ))]
    rw [mul_div_assoc, mul_comm ((q.choose j : ℝ) / (q ! : ℝ))]
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have hfirst :
      Real.exp C * (|a|+b)^(n+1) / ((n+1)! : ℝ) ≤
        (Real.exp C / ((n+1)! : ℝ)) * M^(n+1) := by
    rw [div_mul_eq_mul_div]
    gcongr
  refine (physicalActionJet_error n hC ha hb hu hu1).trans ?_
  have hAdd := mul_le_mul_of_nonneg_left (add_le_add hfirst hsum) (pow_nonneg hu (n+1))
  simpa only [actionJetEnvelopeConstant, add_mul, mul_assoc, M] using hAdd

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The entire one-sided jet error is controlled in every Lp seminorm
by the corresponding polynomial moment of the actual path action. -/
theorem physicalActionJet_eLpNorm_error (n : ℕ) {p : ℝ≥0∞} {C u : ℝ} {A B : Ω → ℝ}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ)
    (hC : 0 ≤ C) (ha : ∀ᵐ w ∂μ, -C ≤ A w) (hb : ∀ᵐ w ∂μ, 0 ≤ B w)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    eLpNorm (fun w ↦ Real.exp (-u*A w-u^2*B w) - physicalActionJet n (A w) (B w) u) p μ ≤
      ENNReal.ofReal (u^(n+1) * actionJetEnvelopeConstant n C) *
        eLpNorm (fun w ↦ (1+|A w|+B w)^(n+1)) p μ := by
  let d := u^(n+1) * actionJetEnvelopeConstant n C
  let M (w : Ω) := (1+|A w|+B w)^(n+1)
  have hd : 0 ≤ d := mul_nonneg (pow_nonneg hu _) (actionJetEnvelopeConstant_nonneg _ _)
  have hjet : AEMeasurable (fun w ↦ physicalActionJet n (A w) (B w) u) μ := by
    apply Finset.aemeasurable_fun_sum
    intro q _
    apply Finset.aemeasurable_fun_sum
    intro j _
    by_cases h : q+j ≤ n
    · simp only [h, ite_true]
      exact ((((hA.neg.pow_const _).mul
        (hB.neg.pow_const _)).mul aemeasurable_const).div_const _).mul
        aemeasurable_const
    · simp only [h, ite_false]
      exact aemeasurable_const
  have hphase : AEMeasurable (fun w ↦ -u*A w-u^2*B w) μ :=
    (aemeasurable_const.mul hA).sub (aemeasurable_const.mul hB)
  have hf :=
    ((Real.continuous_exp.measurable.comp_aemeasurable hphase).sub hjet).aestronglyMeasurable
  have hnorm : eLpNorm (fun w ↦ Real.exp (-u*A w-u^2*B w) - physicalActionJet n (A w) (B w) u) p μ ≤
      eLpNorm (d • M) p μ := by
    apply eLpNorm_mono_ae_real hf
    filter_upwards [ha, hb] with w haw hbw
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Function.comp_apply, d, M] using
      physicalActionJet_polynomial_error n hC haw hbw hu hu1
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hd] at hnorm
  exact hnorm

end
end C173
