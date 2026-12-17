/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Last
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Numerical scales for the terminal walks -/

@[expose] public section

namespace Chowla.Lift

open Finset
noncomputable section

/-- The dyadic prime count enters via these inequalities only. -/
structure Scale (Y Q : ℝ) (N : ℕ) : Prop where
  large : 16 ≤ Real.log Y
  lower : Real.log Y ^ 44 ≤ Q
  upper : Q ≤ Y
  many : Real.log Y ^ 16 ≤ (N : ℝ)
  size : (N : ℝ) ≤ Y
  prime_bound : 2 * Q ≤ (N : ℝ) ^ 2
  count : (N : ℝ) ≤ 3 * Q

variable {Y Q t : ℝ} {N k : ℕ}

/-- Number of steps needed for the scale comparison between `Y` and `N`. -/
def length (Y : ℝ) (N : ℕ) : ℕ := ⌈2 * Real.log Y / Real.log N⌉₊

/-- Round count given by the tenth power of the logarithm of `Y`. -/
def rounds (Y : ℝ) := ⌈Real.log Y ^ 10⌉₊

/-- Exponent in the degree-dependent scale estimate. -/
def exponent (k : ℕ) := 12 * k

theorem half_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [show (1 : ℝ) / 2 = 1 - 2⁻¹ by norm_num]
  exact Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)

namespace Scale

theorem log_one (h : Scale Y Q N) : 1 ≤ Real.log Y := by linarith [h.large]

theorem log_q (h : Scale Y Q N) : Real.log Y ≤ Q := by
  exact (show Real.log Y ≤ Real.log Y ^ 44 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 44 by decide)).trans h.lower

theorem log_n (h : Scale Y Q N) : Real.log Y ≤ (N : ℝ) := by
  exact (show Real.log Y ≤ Real.log Y ^ 16 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 16 by decide)).trans h.many

theorem y16 (h : Scale Y Q N) : 16 ≤ Y := (h.large.trans h.log_q).trans h.upper

theorem q16 (h : Scale Y Q N) : 16 ≤ Q := h.large.trans h.log_q

theorem n16 (h : Scale Y Q N) : 16 ≤ (N : ℝ) := h.large.trans h.log_n

theorem ypos (h : Scale Y Q N) : 0 < Y := by linarith [h.y16]

theorem qpos (h : Scale Y Q N) : 0 < Q := by linarith [h.q16]

theorem npos (h : Scale Y Q N) : (0 : ℝ) < N := by linarith [h.n16]

theorem logN (h : Scale Y Q N) : (1 : ℝ) / 2 ≤ Real.log N :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.n16]))

theorem logQ (h : Scale Y Q N) : (1 : ℝ) / 2 ≤ Real.log Q :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.q16]))

theorem len (h : Scale Y Q N) : (length Y N : ℝ) ≤ 5 * Real.log Y := by
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le.trans
  have hq : 2 * Real.log Y / Real.log N ≤ 4 * Real.log Y := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left h.logN hy]
  linarith [h.large]

theorem length_lo (h : Scale Y Q N) : Y ^ 2 ≤ (N : ℝ) ^ (length Y N) := by
  have hY := h.ypos
  have hN := h.npos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact (div_le_iff₀ (by linarith [h.logN] : 0 < Real.log N)).mp (Nat.le_ceil _)

theorem length_hi (h : Scale Y Q N) : (N : ℝ) ^ (length Y N) ≤ Y ^ 3 := by
  have hY := h.ypos
  have hN := h.npos
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le hn.le).trans
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  linarith [Real.log_le_log hN h.size]

theorem power_bound (h : Scale Y Q N) (k : ℕ) :
    (((2 * Q) ^ k) ^ (length Y N)) ^ 2 ≤ Y ^ (exponent k) := by
  have hQ := h.qpos
  have hN := h.npos
  calc
    _ ≤ ((((N : ℝ) ^ 2) ^ k) ^ (length Y N)) ^ 2 := by gcongr; exact h.prime_bound
    _ = ((N : ℝ) ^ (length Y N)) ^ (4 * k) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (Y ^ 3) ^ (4 * k) := pow_le_pow_left₀ (by positivity) h.length_hi _
    _ = _ := by rw [← pow_mul, exponent]; congr 1; ring

theorem walk_size (h : Scale Y Q N) (v : ℕ) (hv : (v : ℝ) ≤ 2 * Y) :
    v < N ^ length Y N := by
  have hlt : (v : ℝ) < (N : ℝ) ^ length Y N := hv.trans_lt
    ((by nlinarith [h.y16] : 2 * Y < Y ^ 2).trans_le h.length_lo)
  exact_mod_cast hlt

theorem reserve (h : Scale Y Q N) (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t) :
    Real.log Y ^ 4 ≤ t * N := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have hn := h.npos
  have h1 := Real.rpow_le_rpow (pow_nonneg hy 16) h.many (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast_mul hy, show ((16 : ℕ) : ℝ) * (1 / 4) = (4 : ℕ) by norm_num,
    Real.rpow_natCast] at h1
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hn.le)
  rw [← Real.rpow_add_one hn.ne']
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.n16]) (by norm_num)

theorem degree (h : Scale Y Q N) (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t)
    {v : ℕ} (hv : t * (N : ℝ) ^ 2 ≤ v) : capacity (length Y N) N ≤ v := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h1 : (length Y N : ℝ) + 1 ≤ 6 * Real.log Y := by linarith [h.len, h.large]
  have h2 : ((length Y N : ℝ) + 1) ^ 2 + (length Y N + (length Y N : ℝ) + 1) ≤
      72 * (Real.log Y) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2,
      mul_le_mul_of_nonneg_left h.log_one hy, h.len, h.log_one]
  have h3 : 72 * (Real.log Y) ^ 2 ≤ (Real.log Y) ^ 4 := by
    have hh : 72 ≤ (Real.log Y) ^ 2 := by nlinarith [h.large]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))
  have hle : (capacity (length Y N) N : ℝ) ≤ v := by
    unfold capacity
    push_cast
    apply (mul_le_mul_of_nonneg_right (h2.trans (h3.trans (h.reserve ht))) h.npos.le).trans
    rwa [mul_assoc, ← sq]
  exact_mod_cast hle

theorem factors (h : Scale Y Q N) (ht : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ t)
    (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (b : ℕ) (hb : 0 < b) (hb' : (b : ℝ) ≤ Y ^ (exponent k)) :
    2 * (b.primeFactors.card : ℝ) ≤ (t / 4) * N := by
  have hlo : (2 : ℝ) ^ b.primeFactors.card ≤ (b : ℝ) := by exact_mod_cast few_factors hb
  have hle := Real.log_le_log (by positivity) (hlo.trans hb')
  rw [Real.log_pow, Real.log_pow] at hle
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h2 : Real.log Y ^ 2 ≤ Real.log Y ^ 4 :=
    pow_le_pow_right₀ h.log_one (show 2 ≤ 4 by decide)
  linarith only [h2, h.reserve ht, hle, mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg b.primeFactors.card), mul_le_mul_of_nonneg_right hk hy]

end Scale
end
end Chowla.Lift
