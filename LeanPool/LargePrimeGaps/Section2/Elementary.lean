/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import LeanPool.LargePrimeGaps.Section2.Kummer

/-!
# Lemma 2.2: elementary estimates

* (a) `θ(x) ≤ x log 4` is Mathlib's `Chebyshev.theta_le_log4_mul_x`;
  `primeCounting_le_four_mul_div_log`: `π(x) ≤ 4x / log x` for `x ≥ 2`.
* (b) `div_pow_le_choose`: `C(m, l) ≥ (m / l) ^ l`.
* (c) `log_superfactorial_ge`: `log sf(n) ≥ n²/2 log n - 3n²/4` for `n ≥ 1`. The Lean proof is an
  induction on `n` with `log (1 + 1/n) ≤ 1/n`, in place of the paper's comparison with an integral.

Also `log_ten_bounds`, a numerical enclosure of `log 10` used in §4–§5.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Real Chebyshev

/-- `∏_{b < n} (n - b) = n!`. -/
theorem prod_range_sub (n : ℕ) : ∏ b ∈ range n, (n - b) = n.factorial := by
  rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect]
  refine prod_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  omega

/-- **Lemma 2.2(b)**: `C(m, l) ≥ (m / l) ^ l`. -/
theorem div_pow_le_choose {m l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m) :
    ((m : ℝ) / l) ^ l ≤ m.choose l := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have h1 : ((m : ℝ) / l) ^ l * l.factorial ≤ (m.choose l : ℝ) * l.factorial := by
    have hd : (m.choose l : ℝ) * l.factorial = ∏ i ∈ range l, ((m : ℝ) - i) := by
      have := Nat.descFactorial_eq_factorial_mul_choose m l
      rw [Nat.descFactorial_eq_prod_range] at this
      rw [mul_comm]
      have h' : ((∏ i ∈ range l, (m - i) : ℕ) : ℝ) = ∏ i ∈ range l, ((m : ℝ) - i) := by
        rw [Nat.cast_prod]
        refine prod_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [Nat.cast_sub (by omega)]
      rw [← h', this]
      push_cast
      ring
    have hfac : (l.factorial : ℝ) = ∏ i ∈ range l, ((l : ℝ) - i) := by
      rw [← prod_range_sub, Nat.cast_prod]
      refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [Nat.cast_sub (by omega)]
    rw [hd, hfac, show ((m : ℝ) / l) ^ l = ∏ _i ∈ range l, ((m : ℝ) / l) by
      rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
    · rw [mem_range] at hi
      have : (i : ℝ) < l := by exact_mod_cast hi
      have : (0 : ℝ) ≤ m / l := by positivity
      nlinarith
    · rw [mem_range] at hi
      have hi' : (i : ℝ) ≤ l := by exact_mod_cast hi.le
      have hml : (l : ℝ) ≤ m := by exact_mod_cast hlm
      rw [div_mul_eq_mul_div, div_le_iff₀ hlR]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  exact le_of_mul_le_mul_right h1 hf

/-- `log n! ≥ n log n - n`. -/
theorem log_factorial_ge (n : ℕ) : (n : ℝ) * log n - n ≤ log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hnR.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  have h2 := log_le_log (by positivity) h
  rw [log_pow, log_mul (exp_pos _).ne' hf.ne', log_exp] at h2
  linarith

/-- **Lemma 2.2(c)**: `log sf(n) ≥ n²/2 log n - 3n²/4` for `n ≥ 1`. -/
theorem log_superfactorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / 2 * log n - 3 / 4 * (n : ℝ) ^ 2 ≤ log (superfactorial n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [superfactorial]
  | succ n hn ih =>
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsf : (0 : ℝ) < superfactorial n := by exact_mod_cast superfactorial_pos n
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [superfactorial_succ, Nat.cast_mul, log_mul hsf.ne' hf.ne']
    have h1 := log_factorial_ge (n + 1)
    -- `log (1 + 1/n) ≤ 1/n` and `log (n + 1) ≥ log 2 > 1/2`
    have h2 : log ((n : ℝ) + 1) - log n ≤ 1 / n := by
      rw [← log_div (by positivity) (by positivity)]
      have := log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    have h3 : (1 : ℝ) / 2 ≤ log ((n : ℝ) + 1) := by
      have : log 2 ≤ log ((n : ℝ) + 1) := log_le_log (by norm_num) (by linarith)
      have := log_two_gt_d9
      linarith
    push_cast at h1 ⊢
    have h4 : (n : ℝ) ^ 2 / 2 * (log ((n : ℝ) + 1) - log n) ≤ n / 2 := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2 by positivity)
      calc (n : ℝ) ^ 2 / 2 * (log ((n : ℝ) + 1) - log n) ≤ (n : ℝ) ^ 2 / 2 * (1 / n) := this
        _ = n / 2 := by field_simp
    nlinarith

/-- **Lemma 2.2(a)**, second part: `π(x) ≤ 4x / log x` for `x ≥ 2`. -/
theorem primeCounting_le_four_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 4 * x / log x := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < log x := log_pos (by linarith)
  set r := √x with hr
  have hr0 : 0 < r := sqrt_pos.2 hx0
  have hlogr : log r = log x / 2 := log_sqrt hx0.le
  set P := Nat.primesLE ⌊x⌋₊
  have hcard : (P.card : ℝ) = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primesLE_card_eq_primeCounting]
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ r)
  -- small primes: at most `√x`
  have hsmall : ((P.filter fun p : ℕ => (p : ℝ) ≤ r).card : ℝ) ≤ r := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ r) ⊆ Icc 1 ⌊r⌋₊ := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_Icc]
      have hpp := Nat.prime_of_mem_primesLE hp.1
      exact ⟨hpp.one_lt.le, Nat.le_floor hp.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc ((P.filter fun p : ℕ => (p : ℝ) ≤ r).card : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast this
      _ ≤ r := Nat.floor_le hr0.le
  -- large primes: `#· log √x ≤ θ(x)`
  have hlarge : ((P.filter fun p : ℕ => ¬ (p : ℝ) ≤ r).card : ℝ) * (log x / 2) ≤ θ x := by
    rw [theta_eq_sum_primesLE, ← hlogr]
    calc ((P.filter fun p : ℕ => ¬ (p : ℝ) ≤ r).card : ℝ) * log r
        = ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r), log r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ r), log p := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          exact log_le_log hr0 (le_of_lt (not_le.1 hp.2))
      _ ≤ ∑ p ∈ P, log p := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
          exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
  have htheta := theta_le_log4_mul_x hx0.le
  -- `√x ≤ (4 - 2 log 4) x / log x`
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hl2 := log_two_lt_d9
  have he := exp_one_gt_d9
  have hlogr_le : log r ≤ r / exp 1 := by
    have := log_le_sub_one_of_pos (show 0 < r / exp 1 by positivity)
    rw [log_div hr0.ne' (exp_pos 1).ne', log_exp] at this
    linarith
  have hrx : r * r = x := mul_self_sqrt hx0.le
  have hroot : r * log x ≤ (4 - 2 * log 4) * x := by
    have h1 : log x ≤ 2 * r / exp 1 := by
      rw [show log x = 2 * log r by linarith, mul_div_assoc]
      linarith
    have h2 : 2 / exp 1 ≤ 4 - 2 * log 4 := by
      rw [div_le_iff₀ (exp_pos 1)]
      nlinarith
    calc r * log x ≤ r * (2 * r / exp 1) := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = (2 / exp 1) * x := by rw [← hrx]; ring
      _ ≤ (4 - 2 * log 4) * x := mul_le_mul_of_nonneg_right h2 hx0.le
  rw [← hcard, ← hsplit, Nat.cast_add, le_div_iff₀ hlogx]
  nlinarith

/-- `2.302585092 < log 10 < 2.302585094`, from `1000 = 1024 (1 - 3/128)`. -/
theorem log_ten_bounds : (2.302585092 : ℝ) < log 10 ∧ log 10 < 2.302585094 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3 / 128 : ℝ)) (by norm_num [abs_of_pos]) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 128), abs_le] at h
  have e : log (1 - 3 / 128 : ℝ) = 3 * log 10 - 10 * log 2 := by
    rw [show (1 - 3 / 128 : ℝ) = 10 ^ 3 / 2 ^ 10 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  rw [e] at h
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  norm_num at h
  constructor <;> nlinarith [h.1, h.2]

end LargePrimeGaps
