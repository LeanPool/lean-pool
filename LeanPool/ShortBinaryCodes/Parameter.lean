/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.SharpBound

/-!
# The three allowed weights at length t(t − 1)

Convert natural number weights to signed character sums and specialize the upper bound.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs

/-- Every nonzero word has one of the three allowed weights. -/
def profile (t n : ℕ) (C : Space n) : Prop :=
  ∀ x : C, x ≠ 0 →
    wt x.val = (n - t) / 2 ∨ wt x.val = n / 2 ∨ wt x.val = (n + t) / 2

lemma data (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1)) :
    8 ≤ t ∧ t ≤ n ∧ 4 ∣ t ∧ 2 ∣ n := by
  have low : 8 ≤ t := ht ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
  have div : 4 ∣ t := ht ▸ (pow_dvd_pow 2 (by omega : 2 ≤ u))
  refine ⟨low, ?_, div, ?_⟩
  · rw [hn]
    simpa using Nat.mul_le_mul_left t (show 1 ≤ t - 1 by omega)
  · rw [hn]
    exact dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) div) _

lemma three {n t w : ℕ} (size : t ≤ n) (ev : 4 ∣ t) (en : 2 ∣ n) :
    (w = (n - t) / 2 ∨ w = n / 2 ∨ w = (n + t) / 2) ↔
    (n : ℤ) - 2 * w = 0 ∨ ((n : ℤ) - 2 * w) ^ 2 = (t : ℤ) ^ 2 := by
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  omega

theorem bound (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1))
    (C : Space n) (h : profile t n C) : Module.finrank (ZMod 2) C ≤ 3 * u := by
  obtain ⟨lo, size, ev, en⟩ := data u t n hu ht hn
  have len : (n : ℤ) = (t : ℤ) * (t - 1) := by
    rw [hn, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨r, e⟩ := ev
  have pow : (2 : ℤ) ^ (3 * u + 1) = 2 * (t : ℤ) ^ 3 := by
    rw [ht, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Nat.mul_comm 3 u, pow_mul, mul_comm]
  exact Nat.le_of_lt_succ (sharp_upper C _ t (by omega) len pow (r - 1 : ℤ)
    (by omega) fun x hx => (three size ⟨r, e⟩ en).mp (h x hx))

end LeanPool.ShortBinaryCodes.General.Pairs
