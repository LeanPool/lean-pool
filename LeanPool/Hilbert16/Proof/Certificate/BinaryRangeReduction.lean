/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Data.Nat.Size

/-!
# Binary range reduction for the independent certificate checker

Source: `literature/source/verify_template.py`, lines 56–59;
DAG node `R01_BinaryRangeReduction`.

This statement uses the existing `reductionSteps` and `reductionDenominator` at scale
`2 ^ 960`. It supplies both the strict integer inequality used for Taylor-term decay
and the real reduced-argument bound. The three Mathlib proof leaves are
`Nat.lt_size_self`, `Nat.size_le` and `Nat.size_pow`, all in `Mathlib.Data.Nat.Size`.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

private theorem scaled_lt_pow_size (a cutoff extra : ℕ) :
    (2 : ℤ) ^ extra * (a : ℤ) < 2 ^ (extra + cutoff) * 2 ^ (Nat.size a - cutoff) := by
  by_cases hb : Nat.size a ≤ cutoff
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero, mul_one]
    have hnat : a < 2 ^ cutoff := (Nat.size_le (m := a) (n := cutoff)).mp hb
    have hz : (a : ℤ) < ((2 ^ cutoff : ℕ) : ℤ) := Nat.cast_lt.mpr hnat
    rw [Nat.cast_pow] at hz
    calc
      (2 : ℤ) ^ extra * (a : ℤ) < 2 ^ extra * 2 ^ cutoff :=
        mul_lt_mul_of_pos_left hz (pow_pos (by decide) _)
      _ = 2 ^ (extra + cutoff) := by rw [← pow_add]
  · have hz : (a : ℤ) < ((2 ^ Nat.size a : ℕ) : ℤ) :=
      Nat.cast_lt.mpr (Nat.lt_size_self a)
    rw [Nat.cast_pow] at hz
    have he : extra + Nat.size a = (extra + cutoff) + (Nat.size a - cutoff) := by omega
    calc
      (2 : ℤ) ^ extra * (a : ℤ) < 2 ^ extra * 2 ^ Nat.size a :=
        mul_lt_mul_of_pos_left hz (pow_pos (by decide) _)
      _ = 2 ^ (extra + cutoff) * 2 ^ (Nat.size a - cutoff) := by
        rw [← pow_add, ← pow_add, he]

/-- The actual binary reduction has a positive denominator and reduces a positive magnitude
strictly below `2 ^ (-20)`.

Source: `literature/source/verify_template.py`, lines 56–59;
DAG `R01_BinaryRangeReduction`. No bound on the size of the natural input is assumed.
The integer power in the scaled inequality has a natural exponent; the real upper
bound uses the negative integer exponent `(-20 : ℤ)`.

Proof. Put `b = Nat.size a` and `r = b - 940`, with natural truncated subtraction.
The installed definitions give `d = (2 : ℤ) ^ 960 * (2 : ℤ) ^ r`, hence
`d = (2 : ℤ) ^ (960 + r) > 0`. Positivity of these powers follows by induction
from the positive base 2, and remains true after casting to the reals.

By `Nat.lt_size_self`, `a < 2 ^ b`. If `b ≤ 940`, then `r = 0` and `d = 2 ^ 960`.
The forward implication of `Nat.size_le` at exponent 940 gives `a < 2 ^ 940`.
Cast to integers and multiply by positive `2 ^ 20` to obtain
`2 ^ 20 * a < 2 ^ 20 * 2 ^ 940 = 2 ^ 960 = d`.

If `940 < b`, then `(b - 940) + 940 = b`, so `960 + r = b + 20`.
Cast `a < 2 ^ b` to integers and multiply by positive `2 ^ 20` to obtain
`2 ^ 20 * a < 2 ^ (b + 20) = d`. Thus both branches give the same strict
integer inequality, without replacing natural subtraction by integer subtraction.

Let `A = (a : ℝ) > 0`, `D = (d : ℝ) > 0` and `B = (2 : ℝ) ^ 20 > 0`.
Casting the integer inequality yields `B * A < D`. Dividing by the positive `D`
and then `B` gives `A / D < 1 / B`. The negative integer power identity gives
`(2 : ℝ) ^ (-20 : ℤ) = 1 / B`, for example by `zpow_neg_coe_of_pos` at 20.
Also `A / D > 0`, and `B = 2 * 2 ^ 19 ≥ 2 > 1` gives `1 / B < 1`.
This proves all five conclusions.

For the source's threshold convention, `Nat.size_pow` gives
`Nat.size (2 ^ j) = j + 1`, so `reductionSteps (2 ^ j) = (j + 1) - 940`.
In particular, `a = 2 ^ 940` has `r = 1`, `d = 2 ^ 961` and reduced argument
`2 ^ (-21)`. At `a = 2 ^ 940 - 1`, `Nat.size_le` instead gives `r = 0`, with
reduced argument still strictly below `2 ^ (-20)`. At `a = 1`, `r = 0` and the
argument is `2 ^ (-960)`. The hypothesis `0 < a` excludes zero, whose reduced
argument would be zero; `expAt` handles that case before entering its Taylor loop.
-/
theorem binaryRangeReduction_correct (a : ℕ) (ha : 0 < a) :
    let d : ℤ := reductionDenominator a
    let t : ℝ := (a : ℝ) / (d : ℝ)
    0 < d ∧ (2 : ℤ) ^ 20 * (a : ℤ) < d ∧
      0 < t ∧ t < (2 : ℝ) ^ (-20 : ℤ) ∧ (2 : ℝ) ^ (-20 : ℤ) < 1 := by
  dsimp only
  have hd : 0 < reductionDenominator a := by
    unfold reductionDenominator scale
    exact mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hscaled : (2 : ℤ) ^ 20 * (a : ℤ) < reductionDenominator a := by
    unfold reductionDenominator scale reductionSteps bits
    change (2 : ℤ) ^ 20 * (a : ℤ) < 2 ^ 960 * 2 ^ (Nat.size a - 940)
    exact scaled_lt_pow_size a 940 20
  have hd_real : (0 : ℝ) < (reductionDenominator a : ℝ) := Int.cast_pos.mpr hd
  have hscaled_real : (2 : ℝ) ^ 20 * (a : ℝ) < (reductionDenominator a : ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).mpr hscaled
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using h
  have hneg : (2 : ℝ) ^ (-20 : ℤ) = ((2 : ℝ) ^ 20)⁻¹ :=
    zpow_neg_coe_of_pos (2 : ℝ) (by decide : 0 < (20 : ℕ))
  refine ⟨hd, hscaled, div_pos (Nat.cast_pos.mpr ha) hd_real, ?_, ?_⟩
  · rw [hneg, ← one_div]
    apply (div_lt_div_iff₀ hd_real (pow_pos zero_lt_two 20)).mpr
    simpa only [one_mul, mul_comm] using hscaled_real
  · rw [hneg]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by decide : (20 : ℕ) ≠ 0))

end Hilbert16.Certificate.IntervalProgram
