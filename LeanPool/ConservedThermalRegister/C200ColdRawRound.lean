/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdDigitBits

/-! # Remove non-integer floor/ceil from the fraction-free Taylor tape
Only its retained signed numerator, positive denominator and a power-of-two scale
enter the outward rounding. Both operations can use the verified Euclidean bit divider. -/

@[expose] public section

namespace C200.Coding.Resource
/-- For a natural rational, positive-or-zero ceiling equals one elementary integer quotient.
-/
theorem ceil_ratio_eq (n d : ℕ) (pos : 0 < d) : ⌈((n : ℚ) / d)⌉₊ = (n + d - 1) / d :=
  by
  have pd : 0 < (d : ℚ) := by exact_mod_cast pos
  have spec (k : ℕ) : (n + d - 1) / d ≤ k ↔ n ≤ k * d :=
    by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega
  have bounds (k : ℕ) : ⌈((n : ℚ) / d)⌉₊ ≤ k ↔ (n + d - 1) / d ≤ k :=
    by
    rw [Nat.ceil_le, div_le_iff₀ pd, spec]
    exact_mod_cast Iff.rfl
  exact Nat.le_antisymm ((bounds _).mpr le_rfl) ((bounds _).mp le_rfl)
/-- Initial lower tick of the exact Taylor partial sum, using an unreduced ratio. -/
def lowProject (S : ℕ) (n : ℤ) (d : ℕ) : ℕ :=
  S * n.toNat / d
/-- Initial upper tick, clipped at one, rounded outward by one Euclidean division. -/
def upProject (S : ℕ) (n : ℤ) (d : ℕ) : ℕ :=
  (S * (min n.toNat d) + d - 1) / d
theorem project_exact (S : ℕ) (n : ℤ) (d : ℕ) (pos : 0 < d) :
    lowProject S n d = gridLo S ((n : ℚ) / d) ∧ upProject S n d = gridHi S ((n : ℚ) / d) :=
  by
  have pd : 0 < (d : ℚ) := by exact_mod_cast pos
  rcases le_or_gt 0 n with nn | neg
  · have hc : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun k : ℤ => (k : ℚ)) (Int.toNat_of_nonneg nn)
    have sign : (0 : ℚ) ≤ (n : ℚ) / d := div_nonneg (by exact_mod_cast nn) pd.le
    have low : max 0 ((n : ℚ) / d) = ((n.toNat : ℕ) : ℚ) / d := by rw [max_eq_right sign, hc]
    have cap : min 1 ((n : ℚ) / d) = ((min n.toNat d : ℕ) : ℚ) / d :=
      by
      rcases le_total n.toNat d with a | a
      · rw [min_eq_left a, min_eq_right, hc]
        rw [div_le_iff₀ pd, one_mul, ← hc]; exact_mod_cast a
      · rw [min_eq_right a, div_self pd.ne', min_eq_left]
        rw [le_div_iff₀ pd, one_mul, ← hc]; exact_mod_cast a
    constructor
    · unfold lowProject gridLo
      rw [low, ← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]
    · unfold upProject gridHi
      rw [cap, ← mul_div_assoc, ← Nat.cast_mul, ceil_ratio_eq _ _ pos]
  · have n0 := Int.toNat_of_nonpos neg.le
    have sign : (n : ℚ) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg.le) pd.le
    have rt : min 1 ((n : ℚ) / d) ≤ 0 := (min_le_right ..).trans sign
    constructor
    · simp [lowProject, gridLo, n0, max_eq_left sign]
    · unfold upProject gridHi
      rw [(Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg S) rt))]
      simp only [n0, Nat.zero_min, mul_zero, zero_add]
      exact Nat.div_eq_of_lt (by omega)
end C200.Coding.Resource
