/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BinomialConvolution
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Uniform atom estimates for bounded means, including sequences of parameters
converging to an endpoint. No Poisson approximation is needed. -/

public section
open Real
namespace IrregularRegular

/-- An all-miss probability is bounded below in terms of the mean and a
positive lower bound on the probability of one miss. -/
theorem binMass_zero_ge (n : ℕ) {p M η : ℝ} (hp : 0 ≤ p) (hη : 0 < η)
    (hq : η ≤ 1 - p) (hM : (n : ℝ) * p ≤ M) : exp (-M / η) ≤ binMass n 0 p := by
  have hq0 : 0 < 1 - p := hη.trans_le hq
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq0)
  rw [log_inv, show (1 - p)⁻¹ - 1 = p / (1 - p) by field_simp [hq0.ne']; ring] at h
  have hL : -(p / η) ≤ log (1 - p) := by
    have hh := div_le_div_of_nonneg_left hp hη hq
    linarith only [h, hh]
  have hh := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) n)
  have hmean := div_le_div_of_nonneg_right hM hη.le
  have hlog : -M / η ≤ (n : ℝ) * log (1 - p) := by
    rw [mul_neg, ← mul_div_assoc] at hh
    rw [neg_div]
    linarith only [hh, hmean]
  simp only [binMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  rw [← exp_log (pow_pos hq0 n), log_pow]
  exact exp_le_exp.mpr hlog

/-- A bounded mean, bounded below away from zero, gives a uniform lower bound
for all bounded targets when the number of trials is at least twice the target. -/
theorem binMass_ge_of_bounded_mean (L : ℕ) (δ M η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, k ≤ L → 2 * k ≤ n → ∀ p : ℝ,
      0 ≤ p → η ≤ 1 - p → δ ≤ (n : ℝ) * p → (n : ℝ) * p ≤ M → c ≤ binMass n k p := by
  let a := min (δ / 2) 1
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  refine ⟨a ^ L / (L.factorial : ℝ) * exp (-M / η), by positivity, ?_⟩
  intro n k hkL hkn p hp hq hpMean hM
  have hq0 := hη.trans_le hq
  have hkn' : k ≤ n := by omega
  have hchoose : ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast (Nat.pow_le_choose (α := ℝ) k n)
  have hNP : δ / 2 ≤ ((n + 1 - k : ℕ) : ℝ) * p := by
    have hh : (n : ℝ) ≤ 2 * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n + 1 - k) by omega)
    have h := mul_le_mul_of_nonneg_right hh hp
    linarith only [h, hpMean]
  have hPow : a ^ L ≤ (((n + 1 - k : ℕ) : ℝ) * p) ^ k :=
    (pow_le_pow_of_le_one ha.le (min_le_right _ _) hkL).trans
      (pow_le_pow_left₀ ha.le ((min_le_left _ _).trans hNP) _)
  have hFact : (k.factorial : ℝ) ≤ L.factorial := by exact_mod_cast Nat.factorial_le hkL
  have hDiv : a ^ L / (L.factorial : ℝ) ≤ (n.choose k : ℝ) * p ^ k := by
    calc
      _ ≤ a ^ L / (k.factorial : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        hFact
      _ ≤ _ := (div_le_div_of_nonneg_right hPow (by positivity)).trans (by
        rw [mul_pow, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp _))
  have hZ := binMass_zero_ge n hp hη hq hM
  have hFail : exp (-M / η) ≤ (1 - p) ^ (n - k) := by
    simp only [binMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero] at hZ
    exact hZ.trans (pow_le_pow_of_le_one hq0.le (by linarith only [hp]) (Nat.sub_le _ _))
  exact mul_le_mul hDiv hFail (exp_pos _).le (by positivity)

end IrregularRegular
