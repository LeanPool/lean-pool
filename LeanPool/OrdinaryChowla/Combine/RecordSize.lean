/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Fixed
public import LeanPool.OrdinaryChowla.Prefix.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the public data in a prime-row record

All selected suffix primes are small enough that one residue modulo a
factorial contains their entire table. The estimate uses the separation
of the bins and an elementary factorial bound.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Combine
open Entropy

private theorem factorial_log_le {P m : ℕ} (hm : m ≤ P) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log P := by
  by_cases hzero : m = 0
  · simp [hzero]
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m))
    (Nat.cast_le.mpr (Nat.factorial_le_pow m))
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) (Nat.cast_le.mpr hm))
    (Nat.cast_nonneg _))

theorem record_size {P K L M : ℕ} {ι : Type*} [Fintype ι] {b : ι → Bin}
    (hK : 200 ≤ K) (hP : K ^ 9 ≤ P) (hlog : Real.log P ≤ K)
    (hL : 0 < L) (hD : (K : ℝ) ^ 6 * Real.log L ≤ P) (hm : 0 < M)
    (hM : M ≤ (3 * K).factorial) (hs : Fixed.Separate b)
    (hb : ∀ p ∈ Fixed.S b, p * K ^ 7 ≤ P) :
    (K : ℝ) ^ 5 * Real.log ((L * (M * Fixed.q b) : ℕ) : ℝ) ≤ P := by
  have hK' : 0 < K := by omega
  have hk : (200 : ℝ) ≤ K := by exact_mod_cast hK
  let m := P / K ^ 7
  have hm₀ : m ≤ P := Nat.div_le_self _ _
  have hd : Fixed.q b ∣ m.factorial := by
    refine hs.q_dvd fun p hp => Nat.dvd_factorial (Fixed.prime b hp).pos ?_
    exact (Nat.le_div_iff_mul_le (pow_pos hK' 7)).mpr (hb p hp)
  have hq := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Fixed.q_pos b))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _) hd))
  have hq' := hq.trans ((factorial_log_le hm₀).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))
  have hq'' : (K : ℝ) ^ 6 * Real.log (Fixed.q b) ≤ P := by
    refine (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (K : ℝ) ^ 6)).trans ?_
    have hm' : (m : ℝ) * (K : ℝ) ^ 7 ≤ P := by exact_mod_cast Nat.div_mul_le_self P (K ^ 7)
    linarith only [hm']
  have hm' := (Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hm)
    (Nat.cast_le.mpr hM)).trans (Prefix.log_factorial_bound (show 9 ≤ K by omega))
  have hm'' : (K : ℝ) ^ 6 * Real.log M ≤ P := by
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (K : ℝ) ^ 6)).trans ?_
    rw [← pow_add]
    exact_mod_cast hP
  have hq₀ := Fixed.q_pos b
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hK' : (0 : ℝ) < K)
  linarith only [hq'', hm'', hD, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P : (0 : ℝ) ≤ P),
    Nat.cast_nonneg P (α := ℝ)]

end Chowla.Combine
