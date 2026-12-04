/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.DoubleSum
public import LeanPool.ExpAlpha.ExpTail
public import LeanPool.ExpAlpha.WronskianOrder

/-!
# Value at 1 of Q(x) exp(ω x), minus its first J Taylor coefficients, through exponential tails.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha

theorem eval_one_mul_exp (Qc : ℂ[X]) (ω : ℂ) (J : ℕ) :
    Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)
      = ∑ k ∈ Finset.range (Qc.natDegree + 1), Qc.coeff k *
          (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ)) := by
  have hc : ∀ j, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          Qc.coeff p.1 * (ω ^ p.2 / (p.2.factorial : ℂ)) := by
    intro j
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.coeff_coe, coeff_E]
  have hd := sum_antidiagonal_range (fun k i => Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) J
  have hev : Qc.eval 1 = ∑ k ∈ Finset.range (Qc.natDegree + 1), Qc.coeff k := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have h1 : ∀ k, J ≤ k →
      (∑ i ∈ Finset.range (J - k), Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) = 0 := by
    intro k hk
    have e : J - k = 0 := by omega
    rw [e]
    simp
  have h2 : ∀ k, Qc.natDegree + 1 ≤ k →
      (∑ i ∈ Finset.range (J - k), Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) = 0 := by
    intro k hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hsw : ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k),
        Qc.coeff k * (ω ^ i / (i.factorial : ℂ))
      = ∑ k ∈ Finset.range (Qc.natDegree + 1), ∑ i ∈ Finset.range (J - k),
        Qc.coeff k * (ω ^ i / (i.factorial : ℂ)) :=
    (range_sum_eq _ J (max J (Qc.natDegree + 1)) h1 (le_max_left _ _)).symm.trans
      (range_sum_eq _ (Qc.natDegree + 1) (max J (Qc.natDegree + 1)) h2 (le_max_right _ _))
  rw [Finset.sum_congr rfl (fun j _ => hc j), hd, hsw, hev, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_sub, Finset.mul_sum]

/-- the resulting bound: with `|coeff| ≤ B`, `deg ≤ H`, `H ≤ J`, `|ω| ≤ R`, `1 ≤ R` -/
theorem norm_eval_one_mul_exp_le (Qc : ℂ[X]) (ω : ℂ) (J H : ℕ) (hH : Qc.natDegree ≤ H)
    (hHJ : H ≤ J) (B R : ℝ) (hB : ∀ k, ‖Qc.coeff k‖ ≤ B) (hR : ‖ω‖ ≤ R) (hR1 : 1 ≤ R) :
    ‖Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)‖
      ≤ (H + 1) * (B * (R ^ J / ((J - H).factorial : ℝ) * Real.exp R)) := by
  rw [eval_one_mul_exp]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hterm : ∀ k ∈ Finset.range (Qc.natDegree + 1),
      ‖Qc.coeff k * (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ))‖
        ≤ B * (R ^ J / ((J - H).factorial : ℝ) * Real.exp R) := by
    intro k hk
    have hk' : k ≤ H := by
      have := Finset.mem_range.mp hk
      omega
    rw [norm_mul]
    have ht := complex_exp_tail ω (J - k)
    have hfac : ((J - H).factorial : ℝ) ≤ ((J - k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfpos : (0 : ℝ) < ((J - H).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hpow : ‖ω‖ ^ (J - k) ≤ R ^ J :=
      (pow_le_pow_left₀ (norm_nonneg _) hR _).trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
    have hdiv : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) ≤ R ^ J / ((J - H).factorial : ℝ) :=
      div_le_div₀ (pow_nonneg hR0 _) hpow hfpos hfac
    have hexp : Real.exp ‖ω‖ ≤ Real.exp R := Real.exp_le_exp.mpr hR
    have h3 : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp ‖ω‖
        ≤ R ^ J / ((J - H).factorial : ℝ) * Real.exp R :=
      mul_le_mul hdiv hexp (Real.exp_pos _).le (div_nonneg (pow_nonneg hR0 _) hfpos.le)
    exact mul_le_mul (hB k) (ht.trans h3) (norm_nonneg _) hB0
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hc : ((Qc.natDegree + 1 : ℕ) : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hH
  exact mul_le_mul_of_nonneg_right hc
    (mul_nonneg hB0 (mul_nonneg (div_nonneg (pow_nonneg hR0 _) (Nat.cast_nonneg _))
      (Real.exp_pos _).le))

end ExpAlpha
