/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Nearest centered rounding for an odd clock length -/

@[expose] public section

namespace C153.PoissonRounding

/-- Nearest integer to (d/(2m+1)), computed by translating before Euclidean division. -/
def nearest (m : ℕ) (d : ℤ) : ℤ :=
  (d + m) / (2 * (m : ℤ) + 1)

/-- The rounding error, before division by the odd clock length, has size at most (m). -/
theorem nearest_rem_abs_le (m : ℕ) (d : ℤ) :
    |d - (2 * (m : ℤ) + 1) * nearest m d| ≤ (m : ℤ) := by
  let q : ℤ := 2 * (m : ℤ) + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hEq : (d + (m : ℤ)) % q + q * nearest m d = d + (m : ℤ) :=
    Int.emod_add_mul_ediv _ _
  have hNonneg := Int.emod_nonneg (d + (m : ℤ)) hq.ne'
  have hLt : (d + (m : ℤ)) % q < 2 * (m : ℤ) + 1 :=
    Int.emod_lt_of_pos (d + (m : ℤ)) hq
  change |d - q * nearest m d| ≤ (m : ℤ)
  rw [abs_le]
  omega

/-- There are no half-integer ties. This centered division commutes with negation. -/
theorem nearest_neg (m : ℕ) (d : ℤ) : nearest m (-d) = -nearest m d := by
  let q : ℤ := 2 * (m : ℤ) + 1
  let r : ℤ := (d + (m : ℤ)) % q
  have hq : 0 < q := by dsimp [q]; omega
  have hEq : r + q * nearest m d = d + (m : ℤ) := Int.emod_add_mul_ediv _ _
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hq.ne'
  have hrq : r < q := Int.emod_lt_of_pos _ hq
  change (-d + (m : ℤ)) / q = -nearest m d
  refine ((Int.ediv_emod_unique (r := 2 * (m : ℤ) - r) hq).2 ⟨?_, ?_, ?_⟩).1
  · rw [mul_neg]
    omega
  · dsimp [q] at hrq
    omega
  · dsimp [q]
    omega

private theorem nearest_eq_zero_of_abs_le (m : ℕ) (d : ℤ) (hd : |d| ≤ (m : ℤ)) :
    nearest m d = 0 := by
  rw [abs_le] at hd
  unfold nearest
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Integer form of Appendix E's pointwise factor-two bound. -/
theorem nearest_mul_abs_le (m : ℕ) (d : ℤ) :
    (2 * (m : ℤ) + 1) * |nearest m d| ≤ 2 * |d| := by
  by_cases hd : |d| ≤ (m : ℤ)
  · rw [nearest_eq_zero_of_abs_le m d hd, abs_zero, mul_zero]
    exact mul_nonneg (by decide) (abs_nonneg _)
  · have hq : 0 ≤ 2 * (m : ℤ) + 1 := by omega
    have hrem := nearest_rem_abs_le m d
    have htriangle := abs_sub_le d 0 (d - (2 * (m : ℤ) + 1) * nearest m d)
    rw [sub_zero, zero_sub, abs_neg, show d - (d - (2 * (m : ℤ) + 1) * nearest m d) =
      (2 * (m : ℤ) + 1) * nearest m d by omega, abs_mul, abs_of_nonneg hq] at htriangle
    omega

/-- Real form of Appendix E's pointwise factor-two bound. -/
theorem nearest_abs_le (m : ℕ) (d : ℤ) :
    |(nearest m d : ℝ)| ≤ 2 * |(d : ℝ)| / (2 * (m : ℝ) + 1) := by
  have hq : 0 < 2 * (m : ℝ) + 1 := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hCast : (2 * (m : ℝ) + 1) * |(nearest m d : ℝ)| ≤ 2 * |(d : ℝ)| := by
    exact_mod_cast nearest_mul_abs_le m d
  exact (le_div_iff₀ hq).2 (by rw [mul_comm]; exact hCast)

end C153.PoissonRounding
