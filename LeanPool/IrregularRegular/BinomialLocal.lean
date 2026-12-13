/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary local estimates for binomial masses, using Stirling's formula and
an elementary upper bound for the relative entropy of two Bernoulli laws. -/

public section

namespace IrregularRegular

open Real

/-- The quadratic upper bound for Bernoulli relative entropy, for interior parameters. -/
theorem bernoulli_entropy_le (u p : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hp : 0 < p) (hp' : p < 1) :
    u * log (u / p) + (1 - u) * log ((1 - u) / (1 - p)) ≤
      (u - p) ^ 2 / (p * (1 - p)) := by
  have hu₁ : 0 < 1 - u := by linarith
  have hp₁ : 0 < 1 - p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hp)) hu.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu₁ hp₁)) hu₁.le
  refine (add_le_add h₁ h₂).trans_eq ?_
  field_simp [hp.ne', hp₁.ne']
  ring

private theorem factorial_log_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |log (n.factorial : ℝ) - (((n : ℝ) + 1 / 2) * log (n : ℝ) - n)| ≤ C := by
  let lo := 1 - (12 : ℝ)⁻¹ - log 2 / 2
  let hi := log (Stirling.stirlingSeq 1)
  refine ⟨|lo + log 2 / 2| + |hi + log 2 / 2|, by positivity, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₁ : lo ≤ log (Stirling.stirlingSeq (m + 1)) := Stirling.log_stirlingSeq_bounded_by_constant
    m
  have h₂ : log (Stirling.stirlingSeq (m + 1)) ≤ hi := Stirling.log_stirlingSeq'_antitone
    (Nat.zero_le m)
  have hnR : 0 < (↑(m + 1) : ℝ) := by positivity
  have hEq : log (Stirling.stirlingSeq (m + 1)) =
      log (((m + 1).factorial : ℕ) : ℝ) -
        (((↑(m + 1) : ℝ) + 1 / 2) * log (↑(m + 1) : ℝ) - (↑(m + 1) : ℝ)) - log 2 / 2 := by
    rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne',
      Real.log_div hnR.ne' (exp_pos 1).ne', Real.log_exp]
    ring
  rw [hEq] at h₁ h₂
  rw [abs_le]
  constructor
  · have h := neg_abs_le (lo + log 2 / 2)
    have h' := abs_nonneg (hi + log 2 / 2)
    linarith only [h₁, h, h']
  · have h := le_abs_self (hi + log 2 / 2)
    have h' := abs_nonneg (lo + log 2 / 2)
    linarith only [h₂, h, h']

/-- The interior Stirling estimate, retaining the local prefactor rather than
replacing it by a function of the number of trials. -/
theorem log_binomial_mass_lower_sharp : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k l : ℕ, 0 < k → 0 < l → ∀ p : ℝ, 0 < p → p < 1 →
      -C - (log (k : ℝ) + log (l : ℝ) - log ((k : ℝ) + l)) / 2 -
        ((k : ℝ) - ((k : ℝ) + l) * p) ^ 2 / (((k : ℝ) + l) * (p * (1 - p))) ≤
      log (((k + l).choose k : ℝ) * p ^ k * (1 - p) ^ l) := by
  obtain ⟨C, hC, hfac⟩ := factorial_log_bounds
  refine ⟨3 * C, by positivity, ?_⟩
  intro k l hk hl p hp hp'
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hnN : 0 < k + l := by omega
  let n : ℝ := (k : ℝ) + l
  have hn : 0 < n := by dsimp [n]; positivity
  have hp₁ : 0 < 1 - p := by linarith
  let u := (k : ℝ) / n
  have hu : 0 < u := div_pos hkR hn
  have hu' : u < 1 := (div_lt_one hn).2 (by dsimp [n]; linarith)
  have hu₁ : 0 < 1 - u := by linarith
  have hnu : n * u = (k : ℝ) := by dsimp [u]; field_simp
  have hnq : n * (1 - u) = (l : ℝ) := by dsimp [n] at *; linarith only [hnu]
  have hEntropy := mul_le_mul_of_nonneg_left (bernoulli_entropy_le u p hu hu' hp hp') hn.le
  have hEntropy' : (k : ℝ) * log (u / p) + (l : ℝ) * log ((1 - u) / (1 - p)) ≤
      ((k : ℝ) - n * p) ^ 2 / (n * (p * (1 - p))) := by
    rw [mul_add, ← mul_assoc, hnu, ← mul_assoc, hnq] at hEntropy
    have he : n * ((u - p) ^ 2 / (p * (1 - p))) = ((k : ℝ) - n * p) ^ 2 / (n * (p * (1 - p))) := by
      dsimp [u]
      field_simp [hn.ne', hp.ne', hp₁.ne']
    rw [he] at hEntropy
    exact hEntropy
  have hlogu := Real.log_div hkR.ne' hn.ne'
  have hq : 1 - u = (l : ℝ) / n := (eq_div_iff hn.ne').2 (by linarith only [hnq, mul_comm n (1 -
    u)])
  rw [Real.log_div hu.ne' hp.ne', Real.log_div hu₁.ne' hp₁.ne', hq] at hEntropy'
  change (k : ℝ) * (log ((k : ℝ) / n) - log p) +
    (l : ℝ) * (log ((l : ℝ) / n) - log (1 - p)) ≤ _ at hEntropy'
  rw [hlogu, Real.log_div hlR.ne' hn.ne'] at hEntropy'
  have hchoose : 0 < ((k + l).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ k + l by omega)
  have hchooseEq : log ((k + l).choose k : ℝ) =
      log ((k + l).factorial : ℝ) - log (k.factorial : ℝ) - log (l.factorial : ℝ) := by
    have hN : (k + l).choose k * k.factorial * l.factorial = (k + l).factorial := by
      simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial (show k ≤ k
        + l by omega)
    have h := congrArg (fun m : ℕ => (m : ℝ)) hN
    push_cast at h
    have he := congrArg log h
    change log (((k + l).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ)) = _ at he
    have hK : (k.factorial : ℝ) ≠ 0 := by positivity
    have hL : (l.factorial : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (mul_ne_zero hchoose.ne' hK) hL, Real.log_mul hchoose.ne' hK] at he
    linarith only [he]
  have hkB := (abs_le.mp (hfac k hk)).2
  have hlB := (abs_le.mp (hfac l hl)).2
  have hnB := (abs_le.mp (hfac (k + l) hnN)).1
  rw [Nat.cast_add] at hnB
  change -C ≤ log ((k + l).factorial : ℝ) - ((n + 1 / 2) * log n - n) at hnB
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hchoose.ne' (by positivity),
    Real.log_pow, Real.log_pow, hchooseEq]
  have hz : n * log n = (k : ℝ) * log n + (l : ℝ) * log n := by dsimp [n]; ring
  have hn' : n = (k : ℝ) + l := rfl
  linarith only [hEntropy', hkB, hlB, hnB, hz, hn']

/-- A weaker log bound useful when only the total number of trials is known. -/
theorem log_binomial_mass_lower : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k l : ℕ, 0 < k → 0 < l → ∀ p : ℝ, 0 < p → p < 1 →
      -C - log ((k : ℝ) + l) / 2 -
        ((k : ℝ) - ((k : ℝ) + l) * p) ^ 2 / (((k : ℝ) + l) * (p * (1 - p))) ≤
      log (((k + l).choose k : ℝ) * p ^ k * (1 - p) ^ l) := by
  obtain ⟨C, hC, h⟩ := log_binomial_mass_lower_sharp
  refine ⟨C, hC, fun k l hk hl p hp hq => ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hk' := Real.log_le_log hkR (show (k : ℝ) ≤ (k : ℝ) + l by linarith)
  have hl' := Real.log_le_log hlR (show (l : ℝ) ≤ (k : ℝ) + l by linarith)
  exact le_trans (by linarith only [hk', hl']) (h k l hk hl p hp hq)

/-- Uniform point-mass bound within a fixed distance of the mean, including
both endpoints. This proves Lemma 3.2(1) without a local limit theorem. -/
theorem binomial_mass_near_mean (δ K : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s k : ℕ, 1 ≤ s → k ≤ s → ∀ p : ℝ,
      δ / s ≤ p → p ≤ 1 - δ / s → |(k : ℝ) - (s : ℝ) * p| ≤ K →
      c / sqrt (s + 1 : ℕ) ≤ (s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k) := by
  obtain ⟨C, hC, hlog⟩ := log_binomial_mass_lower
  refine ⟨exp (-C - K ^ 2 / (δ / 2)), exp_pos _, ?_⟩
  intro s k hs hk p hpL hpR hd
  have hsR : (0 : ℝ) < s := by positivity
  have hp : 0 < p := (div_pos hδ hsR).trans_le hpL
  have hqL : δ / (s : ℝ) ≤ 1 - p := by linarith only [hpR]
  have hq : 0 < 1 - p := (div_pos hδ hsR).trans_le hqL
  have hp' : p < 1 := by linarith only [hq]
  have hpN := (div_le_iff₀ hsR).1 hpL
  have hqN := (div_le_iff₀ hsR).1 hqL
  have hvar : δ / 2 ≤ (s : ℝ) * (p * (1 - p)) := by
    rcases le_total (1 / 2 : ℝ) p with h | h
    · have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (1 - p) * (s : ℝ) by positivity)
      nlinarith only [h', hqN]
    · have h' := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - p by linarith only [h])
        (show 0 ≤ p * (s : ℝ) by positivity)
      nlinarith only [h', hpN]
  have hV : 0 < (s : ℝ) * (p * (1 - p)) := (show 0 < δ / 2 by positivity).trans_le hvar
  have hD : ((k : ℝ) - (s : ℝ) * p) ^ 2 ≤ K ^ 2 := by
    nlinarith only [(abs_le.mp hd).1, (abs_le.mp hd).2,
      mul_nonneg (sub_nonneg.mpr (abs_le.mp hd).2)
        (show 0 ≤ K + ((k : ℝ) - (s : ℝ) * p) by linarith only [(abs_le.mp hd).1])]
  have hrat : ((k : ℝ) - (s : ℝ) * p) ^ 2 / ((s : ℝ) * (p * (1 - p))) ≤ K ^ 2 / (δ / 2) :=
    (div_le_div_of_nonneg_right hD hV.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hvar)
  have hlogs : 0 ≤ log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have hm : 0 < (s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k) :=
    mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hp _)) (pow_pos hq _)
  have hbound : -C - log (s : ℝ) / 2 - K ^ 2 / (δ / 2) ≤
      log ((s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k)) := by
    by_cases hk0 : k = 0
    · subst k
      have hl := log_le_sub_one_of_pos (inv_pos.mpr hq)
      rw [Real.log_inv] at hl
      have hl' : -(p / (1 - p)) ≤ log (1 - p) := by
        have he : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [hq.ne']; ring
        linarith only [hl, he]
      have hR := mul_le_mul_of_nonneg_left hl' hsR.le
      have he : ((0 : ℝ) - (s : ℝ) * p) ^ 2 / ((s : ℝ) * (p * (1 - p))) = (s : ℝ) * (p / (1 - p)) :=
        by
        field_simp [hsR.ne', hp.ne', hq.ne']; ring
      simp only [Nat.cast_zero] at hrat
      rw [he] at hrat
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
        Real.log_pow]
      linarith only [hR, hrat, hC, hlogs]
    · by_cases hks : k = s
      · subst k
        have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [Real.log_inv] at hl
        have hl' : -((1 - p) / p) ≤ log p := by
          have he : p⁻¹ - 1 = (1 - p) / p := by field_simp [hp.ne']
          linarith only [hl, he]
        have hR := mul_le_mul_of_nonneg_left hl' hsR.le
        have he : ((s : ℝ) - (s : ℝ) * p) ^ 2 / ((s : ℝ) * (p * (1 - p))) = (s : ℝ) * ((1 - p) / p)
          := by
          field_simp [hsR.ne', hp.ne', hq.ne']
        rw [he] at hrat
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
          Real.log_pow]
        linarith only [hR, hrat, hC, hlogs]
      · have hkl : k + (s - k) = s := Nat.add_sub_of_le hk
        have hh := hlog k (s - k) (Nat.pos_of_ne_zero hk0) (by omega) p hp hp'
        rw [← Nat.cast_add, hkl] at hh
        linarith only [hh, hrat]
  have hs1 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have hlog' := Real.log_le_log hsR (show (s : ℝ) ≤ (s + 1 : ℕ) by exact_mod_cast Nat.le_succ s)
  have hleft : 0 < exp (-C - K ^ 2 / (δ / 2)) / sqrt (s + 1 : ℕ) := div_pos (exp_pos _) (sqrt_pos.2
    hs1)
  apply (Real.log_le_log_iff hleft hm).1
  rw [Real.log_div (exp_pos _).ne' (sqrt_pos.2 hs1).ne', Real.log_exp, Real.log_sqrt hs1.le]
  linarith only [hbound, hlog']

end IrregularRegular
