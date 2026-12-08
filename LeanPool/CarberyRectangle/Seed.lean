/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.NewGrid
public import LeanPool.CarberyRectangle.ScheduleCorners
public import LeanPool.CarberyRectangle.Density

/-! # The open grid for a fixed value of the block length -/

@[expose] public section

namespace Carbery

open Set MeasureTheory

/-- At the field size specified in the manuscript, the positive density is
within a fixed factor of the reciprocal of the field size, while rectangle
area gains the full factor of three divided by the top - block alphabet size. -/
theorem schedule_seed (s : ℕ) (hs : 0 < s) :
    let q : ℝ := Schedule.fieldOrder s (3 ^ s)
    ∃ E : Set (ℝ × ℝ), IsOpen E ∧ E ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ∧
      1 / (12 * q) ≤ (volume E).toReal ∧ (volume E).toReal ≤ 1 / q ∧
      maxRectangleArea E ≤ 3 / ((3 : ℝ) ^ s * q ^ 2) := by
  let R := 3 ^ s
  let d := Schedule.before s R
  let T := DigitTower.build d
  let q : ℝ := Schedule.fieldOrder s R
  obtain ⟨t, hlo, hhi, ht⟩ := Schedule.row_count_bounds s hs T
  obtain ⟨A, hvol, ha⟩ := (Schedule.selection s R hs).grid_example hs T t ht
  obtain ⟨hvol, ha⟩ :
      (volume (Grid.region A)).toReal = (t : ℝ) / q ^ 2 ∧
        maxRectangleArea (Grid.region A) ≤ 3 / ((3 : ℝ) ^ s * q ^ 2) := by
    simpa only [q, d, Schedule.fieldOrder, Nat.cast_pow, Nat.cast_ofNat] using And.intro hvol ha
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨Grid.region A, Grid.isOpen_region A, Grid.region_subset (by positivity) A, ?_, ?_, ha⟩
  · have he : q ≤ 3 * (t : ℝ) := by dsimp only [q, R]; exact_mod_cast hlo
    rw [hvol]
    change 1 / (12 * q) ≤ (t : ℝ) / q ^ 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right he hq.le]
  · have he : (t : ℝ) ≤ q := by dsimp only [q, R]; exact_mod_cast hhi
    rw [hvol]
    change (t : ℝ) / q ^ 2 ≤ 1 / q
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right he hq.le]

end Carbery
