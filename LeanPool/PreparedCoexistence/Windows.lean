/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Characterization

/-!
# Prepared coexistence: density windows

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The coexistence threshold `3 * (x - 361)^4 = 19^8` pins the
displacement from the reference density between consecutive
integers: `274 < |x - 361| < 275`, from the exact integer
sandwich `3 * 274^4 < 19^8 < 3 * 275^4`. So any rational
common-tangent pair has one density strictly between `86`
and `87` and the other strictly between `635` and `636`.
No integer density coexists, and no density in the wide
middle region or the far tails coexists either. The squared
displacement is likewise pinned between consecutive
integers, `75240 < (x - 361)^2 < 75241`, which is what makes
the rational supporting line of the next module near-sharp
with an explicit small gap.

These are derived integer bounds, proved by exact rational
arithmetic. No number is added: `361` and `19` come from
Greg D. Partin's published C19 action through
`PreparedStability`, credited distinctly; he is not a
coauthor and no C19Core theorem is imported. Preparation
existence, full C19 stability, and any measured bounce
remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Integer sandwiches -/

/-- Integer sandwich for the threshold displacement:
`3 * 274^4 < 19^8 < 3 * 275^4`, exact arithmetic. -/
theorem threshold_integer_sandwich :
    3 * (274 : Rat) ^ 4 < 19 ^ 8
    ∧ 19 ^ 8 < 3 * (275 : Rat) ^ 4 := by
  constructor <;> grind

/-- Integer sandwich for the squared displacement:
`3 * 75240^2 < 19^8 < 3 * 75241^2`, exact arithmetic. The
upper integer `75241` is the one used in the rational
supporting line `coexistLine`. -/
theorem square_integer_sandwich :
    3 * (75240 : Rat) ^ 2 < 19 ^ 8
    ∧ 19 ^ 8 < 3 * (75241 : Rat) ^ 2 := by
  constructor <;> grind

/-- Threshold displacement exceeds `274` in absolute value,
stated by sign cases: the displacement is above `274` or
below `-274`. -/
theorem threshold_displacement_gt (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    274 < x - 361 ∨ x - 361 < -274 := by
  by_cases hsign : 0 ≤ x - 361
  · left
    by_cases hle : x - 361 ≤ 274
    · exfalso
      have hmono := pow4_mono_coex hsign hle
      have hsand := threshold_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · right
    by_cases hle : -274 ≤ x - 361
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ -(x - 361) by grind)
        (show -(x - 361) ≤ 274 by grind)
      have hsand := threshold_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-- Threshold displacement is below `275` in absolute
value, stated by sign cases. -/
theorem threshold_displacement_lt (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    x - 361 < 275 ∧ -275 < x - 361 := by
  constructor
  · by_cases hle : 275 ≤ x - 361
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ 275 by grind) hle
      have hsand := threshold_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · by_cases hle : x - 361 ≤ -275
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ 275 by grind)
        (show (275 : Rat) ≤ -(x - 361) by grind)
      have hsand := threshold_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-! ## Density windows -/

/-- Coexistence density windows. Any rational common-tangent
pair has one density strictly between `86` and `87` and the
other strictly between `635` and `636`. In particular no
integer density, no middle density, and no far-tail density
participates in a common tangent. -/
theorem coexistence_density_windows (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    ((86 < x ∧ x < 87) ∧ (635 < y ∧ y < 636))
    ∨ ((635 < x ∧ x < 636) ∧ (86 < y ∧ y < 87)) := by
  have hsum := (common_tangent_reflected S0 x y h).1
  have hth := (common_tangent_threshold S0 x y h).1
  have hgt := threshold_displacement_gt x hth
  have hlt := threshold_displacement_lt x hth
  rcases hgt with hgt | hgt
  · right
    constructor <;> constructor <;> grind
  · left
    constructor <;> constructor <;> grind

/-- Squared displacement bounds at threshold:
`75240 < (x - 361)^2 < 75241`. The squared displacement is
pinned between consecutive integers, with the upper integer
feeding the supporting-line intercept. -/
theorem threshold_square_bounds (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    75240 < (x - 361) ^ 2 ∧ (x - 361) ^ 2 < 75241 := by
  have ht : 0 ≤ (x - 361) ^ 2 := sq_nonneg_coex _
  have hsq : ((x - 361) ^ 2) ^ 2 = (x - 361) ^ 4 := by grind
  constructor
  · by_cases hle : (x - 361) ^ 2 ≤ 75240
    · exfalso
      have hmono := sq_mono_coex ht hle
      have hsand := square_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · by_cases hle : 75241 ≤ (x - 361) ^ 2
    · exfalso
      have hmono := sq_mono_coex
        (show (0 : Rat) ≤ 75241 by grind) hle
      have hsand := square_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-- Squared displacement bounds for both members of a
common-tangent pair. -/
theorem coexistence_square_bounds (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    75240 < (x - 361) ^ 2 ∧ (x - 361) ^ 2 < 75241
    ∧ 75240 < (y - 361) ^ 2 ∧ (y - 361) ^ 2 < 75241 := by
  have hth := common_tangent_threshold S0 x y h
  have hx := threshold_square_bounds x hth.1
  have hy := threshold_square_bounds y hth.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- No density at or below `86`, in the closed middle
`87` to `635`, or at or above `636` participates in a
common tangent, on either side of the pair. The windows
are the whole coexistence locus at integer resolution. -/
theorem no_coexistence_outside_windows (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    ¬ (x ≤ 86) ∧ ¬ (87 ≤ x ∧ x ≤ 635) ∧ ¬ (636 ≤ x)
    ∧ ¬ (y ≤ 86) ∧ ¬ (87 ≤ y ∧ y ≤ 635) ∧ ¬ (636 ≤ y) := by
  have hwin := coexistence_density_windows S0 x y h
  rcases hwin with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
