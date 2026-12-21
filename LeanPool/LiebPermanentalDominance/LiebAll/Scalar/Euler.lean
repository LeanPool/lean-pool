/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp

/-! # A rational upper bound on Euler's constant -/

public section

namespace Lieb.Scalar
open Real LiebAll.Cycles

/-- The initial harmonic sum rounded upward at the integer scale S. -/
@[expose] def harmonicUp (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => harmonicUp S k + ceilDiv S (k+1)

theorem harmonicUp_bound (S n : ℕ) : S * (harmonic n : ℝ) ≤ (harmonicUp S n : ℝ) := by
  induction n with
  | zero => simp [harmonicUp]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      mul_add, ← div_eq_mul_inv, harmonicUp, Nat.cast_add (harmonicUp S n)]
    exact add_le_add ih (ceilDiv_ge S (n+1) (Nat.succ_pos n))

theorem harmonic_1024 : (harmonic 1024 : ℝ) ≤ 75092 / 10000 := by
  have hh : harmonicUp (10^9) 1024 ≤ 7509200000 := by decide +kernel
  have h := (harmonicUp_bound (10^9) 1024).trans (Nat.cast_le.mpr hh)
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

theorem log_1024 : 69313 / 10000 ≤ log 1024 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have hh : upperExp (10^20) 69313 10000 ≤ 10^20 * 1024 := by decide +kernel
  have h := (upperExp_ge (K := 10^20) (a := 69313) (b := 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (Nat.cast_le.mpr hh)
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  linarith

theorem euler_bound : eulerMascheroniConstant ≤ 578 / 1000 := by
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  rw [eulerMascheroniSeq', ite_eq_right (by decide : 1024 ≠ (0 : ℕ))] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [harmonic_1024, log_1024]

end Lieb.Scalar
