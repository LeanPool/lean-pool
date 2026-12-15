/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.Trig

/-!
# Rational brackets of sin 10° and cos 10°

`sin 30° = 1/2` and the triple-angle formula make `sin 10°` a root of
`8 s³ - 6 s + 1`, which decreases on `[0, 7/40]`: evaluating the cubic at two
rationals brackets `sin 10°` without bounding `π`. Then `cos² 10° = 1 - sin² 10°`.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- The rational lower endpoint for the sine of 10 degrees. -/
def sineLow : ℚ := 173647 / 1000000
/-- The rational upper endpoint for the sine of 10 degrees. -/
def sineHigh : ℚ := 173650 / 1000000
/-- The rational lower endpoint for the cosine of 10 degrees. -/
def cosineLow : ℚ := 984806 / 1000000
/-- The rational upper endpoint for the cosine of 10 degrees. -/
def cosineHigh : ℚ := 984809 / 1000000

theorem sin10_cubic : 8 * sin10 ^ 3 - 6 * sin10 + 1 = 0 := by
  have triple := Real.sin_three_mul (π / 18)
  rw [show 3 * (π / 18) = π / 6 by ring, Real.sin_pi_div_six] at triple
  unfold sin10
  linarith

theorem sineLow_lt : (sineLow : ℝ) < sin10 := by
  have cubic := sin10_cubic
  have upper := sin10_lt
  have positive := sin10_pos
  rw [show (sineLow : ℝ) = 173647 / 1000000 by norm_num [sineLow]]
  by_contra! below
  nlinarith [mul_nonneg (sub_nonneg.mpr below)
    (show 0 ≤ 6 - 8 * (sin10 ^ 2 + sin10 * (173647 / 1000000) + (173647 / 1000000) ^ 2) by
      nlinarith)]

theorem sin10_lt_sineHigh : sin10 < (sineHigh : ℝ) := by
  have cubic := sin10_cubic
  have positive := sin10_pos
  rw [show (sineHigh : ℝ) = 173650 / 1000000 by norm_num [sineHigh]]
  by_contra! above
  nlinarith [mul_nonneg (sub_nonneg.mpr above)
    (show 0 ≤ 6 - 8 * (sin10 ^ 2 + sin10 * (173650 / 1000000) + (173650 / 1000000) ^ 2) by
      nlinarith [sin10_lt])]

theorem cosineLow_lt : (cosineLow : ℝ) < cos10 := by
  have low := sineLow_lt
  have high := sin10_lt_sineHigh
  rw [show (sineLow : ℝ) = 173647 / 1000000 by norm_num [sineLow]] at low
  rw [show (sineHigh : ℝ) = 173650 / 1000000 by norm_num [sineHigh]] at high
  rw [show (cosineLow : ℝ) = 984806 / 1000000 by norm_num [cosineLow]]
  nlinarith [pythagoras, cos10_pos, sin10_pos]

theorem cos10_lt_cosineHigh : cos10 < (cosineHigh : ℝ) := by
  have low := sineLow_lt
  rw [show (sineLow : ℝ) = 173647 / 1000000 by norm_num [sineLow]] at low
  rw [show (cosineHigh : ℝ) = 984809 / 1000000 by norm_num [cosineHigh]]
  nlinarith [pythagoras, cos10_pos, sin10_pos]

end BellmanForest.Chord
