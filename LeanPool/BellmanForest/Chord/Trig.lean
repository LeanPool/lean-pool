/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.BellmanForest.Basic

/-!
# Constants of the chord certificate

`tan 10°`, `tan 20°` and `τ = √3 + tan 10°`, written through `cos 10°` and
`sin 10°` so that every fact below is a polynomial inequality.
-/

@[expose] public section


open Real

noncomputable section

namespace BellmanForest.Chord

/-- tan 10°. -/
def tan10 : ℝ := sin10 / cos10

/-- tan 20°, by the double-angle formulas. -/
def tan20 : ℝ := 2 * sin10 * cos10 / (2 * cos10 ^ 2 - 1)

/-- Weight of the support along the chord: `√3 + tan 10°`. -/
def tau : ℝ := √3 + tan10

theorem sin10_lt : sin10 < 7 / 40 := by
  have below_angle := Real.sin_lt (show 0 < π / 18 by positivity)
  have := Real.pi_lt_d2
  unfold sin10
  linarith

theorem cos10_gt : 49 / 50 < cos10 := by
  nlinarith [pythagoras, sin10_pos, sin10_lt, cos10_pos]

theorem cos10_le_one : cos10 ≤ 1 := by
  nlinarith [pythagoras, sin10_pos, cos10_pos]

theorem sqrt3_lt : √3 < 1733 / 1000 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem sqrt3_gt : 1732 / 1000 < √3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem tan10_nonneg : 0 ≤ tan10 := div_nonneg sin10_pos.le cos10_pos.le

theorem tan10_lt : tan10 < 1 / 5 := by
  unfold tan10
  rw [div_lt_iff₀ cos10_pos]
  linarith [sin10_lt, cos10_gt]

theorem double_cos_pos : 0 < 2 * cos10 ^ 2 - 1 := by nlinarith [cos10_gt]

theorem tan20_nonneg : 0 ≤ tan20 :=
  div_nonneg (by nlinarith [sin10_pos, cos10_pos]) double_cos_pos.le

theorem tan20_lt : tan20 < 2 / 5 := by
  unfold tan20
  rw [div_lt_iff₀ double_cos_pos]
  nlinarith [sin10_pos, sin10_lt, cos10_gt, cos10_le_one]

theorem tau_le_two : tau ≤ 2 := by
  unfold tau
  linarith [sqrt3_lt, tan10_lt]

/-- `(√3 / 2) · tan 20°`, the sideways pull of the supports at 250° and 290°. -/
def halfShift : ℝ := √3 / 2 * tan20

theorem halfShift_nonneg : 0 ≤ halfShift :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) zero_le_two) tan20_nonneg

theorem halfShift_lt : halfShift < 2 / 5 := by
  unfold halfShift
  nlinarith [sqrt3_lt, tan20_lt, tan20_nonneg, Real.sqrt_nonneg 3]

end BellmanForest.Chord
