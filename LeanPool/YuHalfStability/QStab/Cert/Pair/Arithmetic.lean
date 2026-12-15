/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool to share soundness proofs between both fixed-point precisions.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Precision-independent fixed-point arithmetic bounds

These real inequalities are used in the soundness proofs of both certificate backends.
-/

@[expose] public section

namespace QStab.Cert.Pair

/-- Express truncated natural subtraction using real subtraction and its reverse residual. -/
theorem natsub_cast (p q : ℕ) : ((p - q : ℕ) : ℝ) = (p : ℝ) - q + ((q - p : ℕ) : ℝ) := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

/-- Casting a natural left shift to the reals gives multiplication by the shift scale. -/
theorem shl_cast (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [show Nat.shiftLeft x n = x * 2 ^ n from Nat.shiftLeft_eq x n]
  push_cast; ring

/-- Floor bounds for natural division by a positive divisor. -/
theorem div_bounds (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) < ((x / d : ℕ) + 1) * d := by
  have h1 := Nat.div_mul_le_self x d
  have h2 := Nat.lt_div_mul_add (a := x) (b := d) hd
  constructor
  · exact_mod_cast h1
  · have : (x : ℝ) < (((x / d) * d + d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

/-- Floor bounds for a natural right shift. -/
theorem shr_bounds (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
      (x : ℝ) < ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [show Nat.shiftRight x n = x / 2 ^ n from Nat.shiftRight_eq_div_pow x n]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using div_bounds x (2 ^ n) (by positivity)

/-- Propagate symmetric input errors through real multiplication. -/
theorem mul_err {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + (|b| + s) * r := by
  have hy' : |y| ≤ |b| + s := by
    have := abs_sub_abs_le_abs_sub y b
    linarith
  have e : x * y - a * b = a * (y - b) + (x - a) * y := by ring
  rw [e]
  calc |a * (y - b) + (x - a) * y| ≤ |a * (y - b)| + |(x - a) * y| := abs_add_le _ _
    _ = |a| * |y - b| + |x - a| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * s + r * (|b| + s) := by
        gcongr
        exact (abs_nonneg _).trans hx
    _ = |a| * s + (|b| + s) * r := by ring

/-- Enclose the inverse of a real interval that excludes zero. -/
theorem inv_err {X A R : ℝ} (hx : |X - A| ≤ R) (hR : 0 ≤ R) (hRA : R < |A|) :
    |X⁻¹ - A / (A ^ 2 - R ^ 2)| ≤ R / (A ^ 2 - R ^ 2) := by
  have hA2 : R ^ 2 < A ^ 2 := by
    rw [← sq_abs A]
    exact pow_lt_pow_left₀ hRA hR (by norm_num)
  have hD : 0 < A ^ 2 - R ^ 2 := by linarith
  have hXpos : 0 < |X| := by
    have := abs_sub_abs_le_abs_sub A X
    rw [abs_sub_comm] at this
    linarith
  have hX : X ≠ 0 := abs_pos.mp hXpos
  have key : |A ^ 2 - R ^ 2 - A * X| ≤ R * |X| := by
    have he : (X - A) ^ 2 ≤ R ^ 2 := by
      have h := abs_le.mp hx
      nlinarith [h.1, h.2]
    have hsq : (A ^ 2 - R ^ 2 - A * X) ^ 2 ≤ (R * |X|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [he, hA2, sq_nonneg (X - A), mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hA2.le)]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have e : X⁻¹ - A / (A ^ 2 - R ^ 2) = (A ^ 2 - R ^ 2 - A * X) / (X * (A ^ 2 - R ^ 2)) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hD, div_le_div_iff₀ (by positivity) hD]
  calc |A ^ 2 - R ^ 2 - A * X| * (A ^ 2 - R ^ 2) ≤ R * |X| * (A ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_right key hD.le
    _ = R * (|X| * (A ^ 2 - R ^ 2)) := by ring

end QStab.Cert.Pair
