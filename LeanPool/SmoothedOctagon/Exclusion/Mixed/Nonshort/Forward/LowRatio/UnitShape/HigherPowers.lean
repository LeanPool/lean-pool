/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.Coefficients
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowRatio.UnitShape.FactorExpansions

/-!
# The four higher coefficients of the unit-shape circuit
-/

@[expose] public section

namespace SmoothedOctagon

/-- The coefficient of `y^4` in the collection identity. -/
theorem nlr_coef4 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT3 h j + 96 * nlrWRx (h + j) * nlrYT4 h j + nlrGtx ((1 - h)
      / 2) (h + j) * nlrSevx (h + j) - 51 * nlrGtx ((1 - h) / 2) (h + j) * nlrJtx ((1 - h)
      / 2) (h + j) + 4 * nlrYU1 h j * nlrYV3 h j + 4 * nlrYU2 h j * nlrYV2 h j + 4
      * nlrYU3 h j * nlrYV1 h j + 4 * nlrYU4 h j * nlrYV0 h j =
      ((1 + h) ^ (3 : ℕ) * nlrB04 h / 2) +
      ((1 + h) ^ (2 : ℕ) * (288 * h ^ (9 : ℕ) + nlrB14 h) / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB24 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP34 h) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP44 h) * j ^ (4 : ℕ) +
      (nlrP54 h) * j ^ (5 : ℕ) +
      (nlrP64 h) * j ^ (6 : ℕ) +
      (nlrP74 h) * j ^ (7 : ℕ) +
      (nlrP84 h) * j ^ (8 : ℕ) +
      ((1 - h) * nlrP94 h) * j ^ (9 : ℕ) +
      (960 * (1 - h)) * j ^ (10 : ℕ) := by
  unfold nlrWRx nlrGtx nlrSevx nlrJtx nlrYT3 nlrYT4 nlrYU1 nlrYU2 nlrYU3 nlrYU4 nlrYV0 nlrYV1
    nlrYV2 nlrYV3 nlrB04 nlrB14 nlrB24 nlrP34 nlrP44 nlrP54 nlrP64 nlrP74 nlrP84 nlrP94
  ring

/-- The coefficient of `y^5` in the collection identity. -/
theorem nlr_coef5 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT4 h j + 96 * nlrWRx (h + j) * nlrYT5 h j - 15 * nlrGtx ((1
      - h) / 2) (h + j) * nlrJtx ((1 - h) / 2) (h + j) + 4 * nlrYU2 h j * nlrYV3 h j + 4
      * nlrYU3 h j * nlrYV2 h j + 4 * nlrYU4 h j * nlrYV1 h j =
      ((1 + h) ^ (3 : ℕ) * nlrB05 h / 2) +
      ((1 + h) ^ (2 : ℕ) * (18 * h ^ (9 : ℕ) + nlrB15 h) / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB25 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP35 h / 2) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP45 h / 2) * j ^ (4 : ℕ) +
      (3 * nlrP55 h / 2) * j ^ (5 : ℕ) +
      (nlrP65 h / 2) * j ^ (6 : ℕ) +
      (nlrP75 h / 2) * j ^ (7 : ℕ) +
      (3 * nlrP85 h / 2) * j ^ (8 : ℕ) +
      (6 * (1 - h) * nlrP95 h) * j ^ (9 : ℕ) +
      (300 * (1 - h)) * j ^ (10 : ℕ) := by
  unfold nlrWRx nlrGtx nlrJtx nlrYT4 nlrYT5 nlrYU2 nlrYU3 nlrYU4 nlrYV1 nlrYV2 nlrYV3 nlrB05
    nlrB15 nlrB25 nlrP35 nlrP45 nlrP55 nlrP65 nlrP75 nlrP85 nlrP95
  ring

/-- The coefficient of `y^6` in the collection identity. -/
theorem nlr_coef6 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT5 h j - nlrGtx ((1 - h) / 2) (h + j) * nlrJtx ((1 - h) / 2) (h
      + j) + 4 * nlrYU3 h j * nlrYV3 h j + 4 * nlrYU4 h j * nlrYV2 h j =
      ((1 + h) ^ (3 : ℕ) * nlrB06 h / 2) +
      ((1 + h) ^ (2 : ℕ) * nlrB16 h / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB26 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP36 h / 2) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP46 h / 2) * j ^ (4 : ℕ) +
      (3 * nlrP56 h / 2) * j ^ (5 : ℕ) +
      (nlrP66 h / 2) * j ^ (6 : ℕ) +
      (nlrP76 h / 2) * j ^ (7 : ℕ) +
      ((1 - h) * nlrP86 h) * j ^ (8 : ℕ) +
      (2 * (1 - h) * nlrP96 h) * j ^ (9 : ℕ) := by
  unfold nlrWRx nlrGtx nlrJtx nlrYT5 nlrYU3 nlrYU4 nlrYV2 nlrYV3 nlrB06 nlrB16 nlrB26 nlrP36
    nlrP46 nlrP56 nlrP66 nlrP76 nlrP86 nlrP96
  ring

/-- The coefficient of `y^7` in the collection identity. -/
theorem nlr_coef7 (h j : ℝ) :
    4 * nlrYU4 h j * nlrYV3 h j =
      ((1 + h) ^ (3 : ℕ) * h * nlrB07 h / 2) +
      ((1 + h) ^ (2 : ℕ) * nlrB17 h / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB27 h / 2) * j ^ (2 : ℕ) +
      (3 * (h + 1) * (1 - h) * nlrP37 h) * j ^ (3 : ℕ) +
      (3 * (h + 1) * (1 - h) * nlrP47 h) * j ^ (4 : ℕ) +
      (3 * (h + 1) * (1 - h) * nlrP57 h) * j ^ (5 : ℕ) +
      (3 * (h + 1) * (1 - h) * nlrP67 h) * j ^ (6 : ℕ) +
      (3 * (h + 1) * (1 - h) * nlrP77 h) * j ^ (7 : ℕ) +
      (30 * (h + 1) * (1 - h)) * j ^ (8 : ℕ) := by
  unfold nlrYU4 nlrYV3 nlrB07 nlrB17 nlrB27 nlrP37 nlrP47 nlrP57 nlrP67 nlrP77
  ring

end SmoothedOctagon
