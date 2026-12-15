/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Ring.Parity

/-! # Arithmetic for the auxiliary preparation and refinement bands -/

@[expose] public section

namespace BurnsideX.Proof

/-- Compare two nonnegative offsets above the same half exponent. -/
theorem auxiliary_half_add_le {n a b : ℕ} (h : a ≤ b) :
    (n : ℚ) / 2 + (a : ℚ) ≤ (n : ℚ) / 2 + (b : ℚ) :=
  add_le_add le_rfl (Nat.cast_le.mpr h)

/-- Strict comparison for offsets above the same half exponent. -/
theorem auxiliary_half_add_lt {n a b : ℕ} (h : a < b) :
    (n : ℚ) / 2 + (a : ℚ) < (n : ℚ) / 2 + (b : ℚ) :=
  add_lt_add_of_le_of_lt le_rfl ((Nat.cast_lt (α := ℚ)).mpr h)

/-- Combine two natural offsets above the half exponent. -/
theorem auxiliary_half_add_add (n a b : ℕ) :
    (n : ℚ) / 2 + (a : ℚ) + (b : ℚ) = (n : ℚ) / 2 + ((a + b : ℕ) : ℚ) := by
  rw [Nat.cast_add, add_assoc]

/-- The half exponent and a natural offset together are nonnegative. -/
theorem auxiliary_half_add_nonneg (n a : ℕ) :
    (0 : ℚ) ≤ (n : ℚ) / 2 + (a : ℚ) :=
  add_nonneg (div_nonneg (Nat.cast_nonneg n) zero_le_two) (Nat.cast_nonneg a)

/-- A doubled natural lower bound is a lower bound on the half exponent. -/
theorem auxiliary_nat_le_half {n a : ℕ} (h : a * 2 ≤ n) :
    (a : ℚ) ≤ (n : ℚ) / 2 := by
  apply (le_div_iff₀ zero_lt_two).mpr
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h

/-- A lower bound on the half exponent remains valid after adding a natural offset. -/
theorem auxiliary_nat_le_half_add {n a : ℕ} (h : a * 2 ≤ n) (b : ℕ) :
    (a : ℚ) ≤ (n : ℚ) / 2 + (b : ℚ) :=
  (auxiliary_nat_le_half h).trans (le_add_of_nonneg_right (Nat.cast_nonneg b))

/-- A single doubled bound pays both the half-exponent offset and the full-exponent deficit. -/
theorem auxiliary_half_add_le_sub {n a b : ℕ} (h : (a + b) * 2 ≤ n) :
    (n : ℚ) / 2 + (a : ℚ) ≤ (n : ℚ) - (b : ℚ) := by
  apply (le_sub_iff_add_le).mpr
  rw [auxiliary_half_add_add]
  exact (add_le_add le_rfl (auxiliary_nat_le_half h)).trans_eq (add_halves _)

private theorem auxiliary_nat_le_half_iff (n a : ℕ) :
    (a : ℚ) ≤ (n : ℚ) / 2 ↔ a * 2 ≤ n := by
  constructor
  · intro h
    have hcast := (le_div_iff₀ (show (0 : ℚ) < 2 from zero_lt_two)).mp h
    exact (Nat.cast_le (α := ℚ)).mp (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast)
  · exact auxiliary_nat_le_half

private theorem auxiliary_half_add_self_iff (n a : ℕ) :
    (n : ℚ) / 2 + (a : ℚ) ≤ n ↔ a * 2 ≤ n := by
  nth_rw 2 [← add_halves (n : ℚ)]
  rw [add_le_add_iff_left, auxiliary_nat_le_half_iff]

/-- A half-exponent band plus a fixed allowance fits under a full-exponent bound
precisely when their offsets fit in the remaining half exponent. -/
theorem auxiliary_half_add_add_le_sub_iff (n offset allowance deficit : ℕ) :
    (n : ℚ) / 2 + (offset : ℚ) + (allowance : ℚ) ≤ (n : ℚ) - (deficit : ℚ) ↔
      (offset + allowance + deficit) * 2 ≤ n := by
  rw [le_sub_iff_add_le, auxiliary_half_add_add n offset allowance,
    auxiliary_half_add_add n (offset + allowance) deficit]
  exact auxiliary_half_add_self_iff n (offset + allowance + deficit)

/-- The signed comparison pays 30 periods across the face and keeps 140. -/
theorem auxiliary_high_turn_complement_iff (n wide : ℕ) :
    (140 : ℚ) ≤ (n : ℚ) - 30 - ((n : ℚ) / 2 + (wide : ℚ)) ↔
      (wide + 30 + 140) * 2 ≤ n := by
  rw [le_sub_iff_add_le, le_sub_iff_add_le]
  have hsum : (140 : ℚ) + ((n : ℚ) / 2 + (wide : ℚ)) + 30 =
      (n : ℚ) / 2 + ((wide + 170 : ℕ) : ℚ) := by
    calc
      _ = (n : ℚ) / 2 + (wide : ℚ) + 140 + 30 := by ac_rfl
      _ = (n : ℚ) / 2 + ((wide + 140 : ℕ) : ℚ) + 30 := by
        exact congrArg (· + 30) (by
          simpa only [Nat.cast_ofNat] using auxiliary_half_add_add n wide 140)
      _ = _ := by
        simpa only [Nat.cast_ofNat] using auxiliary_half_add_add n (wide + 140) 30
  rw [hsum, auxiliary_half_add_self_iff]

/-- The ordinary common preparation fork allows 47 periods below the
full-exponent comparison bound with deficit 123. -/
theorem auxiliary_preparation_fork_le {n wide : ℕ} (h : (wide + 47 + 123) * 2 ≤ n) {κ : ℚ}
    (hκ : κ ≤ (n : ℚ) / 2 + (wide : ℚ)) : κ + 47 ≤ (n : ℚ) - 123 := by
  refine (add_le_add_left hκ 47).trans ?_
  simpa only [Nat.cast_ofNat] using
    (auxiliary_half_add_add_le_sub_iff n wide 47 123).mpr h

/-- The common fork also covers a terminal preparation allowance of 46. -/
theorem auxiliary_preparation_terminal_le {n wide : ℕ} (h : (wide + 46 + 123) * 2 ≤ n) :
    (n : ℚ) / 2 + (wide : ℚ) + 46 ≤ (n : ℚ) - 123 :=
  by simpa only [Nat.cast_ofNat] using
    (auxiliary_half_add_add_le_sub_iff n wide 46 123).mpr h

private theorem auxiliary_preparation_wide_reserve_sum (deficit : ℕ) : (77 : ℚ) + (46 + (1 / 2 +
    (deficit : ℚ))) =
    ((247 + 2 * deficit : ℕ) : ℚ) / 2 := by
  apply (eq_div_iff (two_ne_zero : (2 : ℚ) ≠ 0)).mpr
  rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0)]
  have h : (77 : ℕ) * 2 + (46 * 2 + (1 + deficit * 2)) = 247 + 2 * deficit := by
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_comm deficit 2]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    congrArg (fun v : ℕ => (v : ℚ)) h

/-- The wide preparation reserve is separate from the chosen full-exponent
source deficit. The doubled bound records the half-period allowance exactly. -/
theorem auxiliary_preparation_wide_reserve_le {n deficit : ℕ}
    (hn : 247 + 2 * deficit ≤ n) {κ : ℚ} (hκ : κ ≤ (n : ℚ) / 2 + 77) :
    κ + 46 + 1 / 2 ≤ (n : ℚ) - (deficit : ℚ) := by
  have hHalf : ((247 + 2 * deficit : ℕ) : ℚ) / 2 ≤ (n : ℚ) / 2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) zero_le_two
  have hEq := auxiliary_preparation_wide_reserve_sum deficit
  apply (le_sub_iff_add_le).mpr
  calc
    κ + 46 + 1 / 2 + (deficit : ℚ) ≤ (n : ℚ) / 2 + 77 + 46 + 1 / 2 + (deficit : ℚ) :=
      add_le_add (add_le_add (add_le_add hκ le_rfl) le_rfl) le_rfl
    _ = (n : ℚ) / 2 + (77 + (46 + (1 / 2 + (deficit : ℚ)))) := by
      rw [add_assoc, add_assoc, add_assoc]
    _ = (n : ℚ) / 2 + ((247 + 2 * deficit : ℕ) : ℚ) / 2 := by
      exact congrArg (fun x : ℚ => (n : ℚ) / 2 + x) hEq
    _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add le_rfl hHalf
    _ = (n : ℚ) := add_halves _

/-- A preparation source bounded at n−122 admits the full wide band from 491. -/
theorem auxiliary_preparation_wide_source_reserve_le {n : ℕ} (hn : 491 ≤ n) {κ : ℚ}
    (hκ : κ ≤ (n : ℚ) / 2 + 77) : κ + 46 + 1 / 2 ≤ (n : ℚ) - 122 :=
  auxiliary_preparation_wide_reserve_le (deficit := 122) hn hκ

/-- The terminal preparation bound also fits the wider source cap. -/
theorem auxiliary_preparation_wide_source_terminal_le {n : ℕ} (hn : 491 ≤ n) {η : ℚ}
    (hη : η ≤ (n : ℚ) / 2 + 77) : η + 46 ≤ (n : ℚ) - 122 :=
  (le_add_of_nonneg_right (div_nonneg zero_le_one zero_le_two)).trans
    (auxiliary_preparation_wide_source_reserve_le hn hη)

/-- The terminal preparation fits the refinement ceiling using its own
108-period reserve. The full wide offset77 therefore needs only462 here. -/
theorem auxiliary_preparation_refinement_le {n wide : ℕ} (h : (wide + 46 + 108) * 2 ≤ n) :
    (n : ℚ) / 2 + (wide : ℚ) + 46 ≤ (n : ℚ) - 108 := by
  simpa only [Nat.cast_ofNat] using
    (auxiliary_half_add_add_le_sub_iff n wide 46 108).mpr h

/-- The same reserve places the wide band inside the reversible-turn range. -/
theorem auxiliary_reversible_band_le {n wide : ℕ} (h : (wide + 47 + 123) * 2 ≤ n) :
    (n : ℚ) / 2 + (wide : ℚ) ≤ ((n - 46 : ℕ) : ℚ) := by
  have h46 : 46 ≤ n :=
    ((Nat.le_add_right 46 294).trans (Nat.mul_le_mul_right 2 (Nat.le_add_left 170 wide))).trans h
  rw [Nat.cast_sub h46, Nat.cast_ofNat]
  have hbudget : (wide + 46) * 2 ≤ n :=
    (Nat.mul_le_mul_right 2 (Nat.add_le_add_left (Nat.le_add_right 46 124) wide)).trans h
  simpa only [Nat.cast_ofNat] using auxiliary_half_add_le_sub (a := wide) (b := 46) hbudget

/-- The 140-period opposite-side comparison fixes the upper refinement offset. -/
theorem shifted_auxiliary_high_turn_iff (n x : ℕ) :
    (140 : ℚ) ≤ (n : ℚ) - 30 - ((n : ℚ) / 2 + ((x + 31 + 31 : ℕ) : ℚ)) ↔
      (x + 232) * 2 ≤ n :=
  auxiliary_high_turn_complement_iff n (x + 31 + 31)

/-- The ordinary 47-period common fork fixes the same upper refinement offset. -/
theorem shifted_auxiliary_fork_iff (n x : ℕ) :
    (n : ℚ) / 2 + ((x + 31 + 31 : ℕ) : ℚ) + 47 ≤ (n : ℚ) - 123 ↔
      (x + 232) * 2 ≤ n := by
  simpa only [Nat.cast_ofNat] using auxiliary_half_add_add_le_sub_iff n (x + 31 + 31) 47 123

/-- For two 31-period gaps, the lower bound from the winner band, the unchanged
generic preparation cap, and both upper comparisons are equivalent to three
natural inequalities. The refinement entry imposes the same lower bound. -/
theorem shifted_auxiliary_main_bounds_iff (n x : ℕ) :
    ((n : ℚ) / 2 + 15 ≤ (n : ℚ) / 2 + (x : ℚ) ∧
      (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + ((x + 31 : ℕ) : ℚ) ∧
      (n : ℚ) / 2 + ((x + 31 + 31 : ℕ) : ℚ) ≤ (n : ℚ) / 2 + 89 ∧
      (140 : ℚ) ≤ (n : ℚ) - 30 - ((n : ℚ) / 2 + ((x + 31 + 31 : ℕ) : ℚ)) ∧
      (n : ℚ) / 2 + ((x + 31 + 31 : ℕ) : ℚ) + 47 ≤ (n : ℚ) - 123) ↔
      15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ n := by
  rw [shifted_auxiliary_high_turn_iff, shifted_auxiliary_fork_iff]
  constructor
  · rintro ⟨hentry, _, hcap, hhigh, _⟩
    have hentrycast : ((15 : ℕ) : ℚ) ≤ (x : ℚ) := le_of_add_le_add_left hentry
    have hcapcast : ((x + 31 + 31 : ℕ) : ℚ) ≤ ((89 : ℕ) : ℚ) := le_of_add_le_add_left hcap
    have hcapNat : x + 62 ≤ 27 + 62 := Nat.cast_le.mp hcapcast
    exact ⟨Nat.cast_le.mp hentrycast, Nat.le_of_add_le_add_right hcapNat, hhigh⟩
  · rintro ⟨hentry, hcap, hhigh⟩
    exact ⟨auxiliary_half_add_le hentry, auxiliary_half_add_le (Nat.add_le_add_right hentry 31),
      auxiliary_half_add_le (Nat.add_le_add_right hcap 62), hhigh, hhigh⟩

/-- The numerical auxiliary conditions admit an integral shift exactly from 494. -/
theorem exists_shifted_auxiliary_offset_iff (n : ℕ) :
    (∃ x : ℕ, 15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ n) ↔ 494 ≤ n := by
  constructor
  · rintro ⟨x, hx, _, h⟩
    exact (Nat.mul_le_mul_right 2 (Nat.add_le_add_right hx 232)).trans h
  · intro hn
    exact ⟨15, le_rfl, Nat.le_add_right 15 12, hn⟩

/-- At an odd exponent, feasibility begins exactly at 495. -/
theorem exists_shifted_auxiliary_offset_odd_iff {n : ℕ} (hn : Odd n) :
    (∃ x : ℕ, 15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ n) ↔ 495 ≤ n := by
  rw [exists_shifted_auxiliary_offset_iff]
  constructor
  · intro h
    apply Nat.lt_of_le_of_ne h
    intro heq
    have heven : Even n := heq ▸ ⟨247, rfl⟩
    exact (Nat.not_odd_iff_even.mpr heven) hn
  · exact (Nat.le_succ 494).trans

/-- When the band is feasible, clipping the right endpoint at the existing
preparation cap gives its complete integer interval. -/
theorem shifted_auxiliary_offset_interval {n : ℕ} (hn : 494 ≤ n) (x : ℕ) :
    (15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ n) ↔
      15 ≤ x ∧ x ≤ min 27 (n / 2 - 232) := by
  have hhalf : 232 ≤ n / 2 := (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr
    ((Nat.le_add_right 464 30).trans hn)
  rw [le_min_iff, Nat.le_sub_iff_add_le hhalf, Nat.le_div_iff_mul_le (Nat.succ_pos 1)]

/-- At 505 the greatest admissible refinement offset is 20. -/
theorem greatest_shifted_auxiliary_offset_505 :
    IsGreatest {x : ℕ | 15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ 505} 20 := by
  refine ⟨⟨Nat.le_add_right 15 5, Nat.le_add_right 20 7, Nat.le_succ 504⟩, ?_⟩
  intro x hx
  apply Nat.le_of_lt_succ
  apply lt_of_not_ge
  intro h
  have htooLarge : (506 : ℕ) ≤ (x + 232) * 2 :=
    Nat.mul_le_mul_right 2 (Nat.add_le_add_right h 232)
  exact (Nat.not_succ_le_self 505) (htooLarge.trans hx.2.2)

/-- At 495 the refinement offset 15 is the unique offset allowed by
the two fixed 31-period gaps and the shared 170-period reserve. -/
theorem shifted_auxiliary_offset_495_iff (x : ℕ) :
    (15 ≤ x ∧ x ≤ 27 ∧ (x + 232) * 2 ≤ 495) ↔ x = 15 := by
  rw [shifted_auxiliary_offset_interval (Nat.le_succ 494)]
  change (15 ≤ x ∧ x ≤ 15) ↔ x = 15
  constructor
  · exact fun ⟨hLo, hHi⟩ => Nat.le_antisymm hHi hLo
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

end BurnsideX.Proof
