/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.Circuit

/-!
# Expanding the unit-shape circuit factors in the ratio variable
-/

@[expose] public section

namespace SmoothedOctagon

theorem nlr_T_y (h j y : ℝ) :
    nsfComb 6 0 ((1 - h) / 2) (h + j) 1 (1 + y) 0 0 0 = nlrYT0 h j + nlrYT1 h j * y
      + nlrYT2 h j * y ^ (2 : ℕ) + nlrYT3 h j * y ^ (3 : ℕ) + nlrYT4 h j * y ^ (4 : ℕ)
      + nlrYT5 h j * y ^ (5 : ℕ) := by
  unfold nsfComb nsfTP nsfKt nsfHt nsfE0 nsrN nlrYT0 nlrYT1 nlrYT2 nlrYT3 nlrYT4 nlrYT5
  ring

theorem nlr_U_y (h j y : ℝ) :
    nlrCU ((1 - h) / 2) (h + j) (1 + y) = nlrYU0 h j + nlrYU1 h j * y + nlrYU2 h j * y ^ (2
      : ℕ) + nlrYU3 h j * y ^ (3 : ℕ) + nlrYU4 h j * y ^ (4 : ℕ) := by
  unfold nlrCU nlrYU0 nlrYU1 nlrYU2 nlrYU3 nlrYU4
  ring

theorem nlr_V_y (h j y : ℝ) :
    nlrCV ((1 - h) / 2) (h + j) (1 + y) = nlrYV0 h j + nlrYV1 h j * y + nlrYV2 h j * y ^ (2
      : ℕ) + nlrYV3 h j * y ^ (3 : ℕ) := by
  unfold nlrCV nlrYV0 nlrYV1 nlrYV2 nlrYV3
  ring

end SmoothedOctagon
