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
# The four lower coefficients of the unit-shape circuit
-/

@[expose] public section

namespace SmoothedOctagon

/-- The coefficient of `y^0` in the collection identity. -/
theorem nlr_coef0 (h j : ℝ) :
    96 * nlrWRx (h + j) * nlrYT0 h j + 4 * nlrYU0 h j * nlrYV0 h j =
      ((1 + h) ^ (3 : ℕ) * h ^ (3 : ℕ) * nlrB00 h / 2) +
      ((1 + h) ^ (2 : ℕ) * h ^ (2 : ℕ) * nlrB10 h / 2) * j +
      ((1 + h) ^ (2 : ℕ) * h * nlrB20 h / 2) * j ^ (2 : ℕ) +
      (2 * (h + 1) ^ (2 : ℕ) * nlrP30 h) * j ^ (3 : ℕ) +
      ((h + 1) ^ (2 : ℕ) * nlrP40 h) * j ^ (4 : ℕ) +
      (3 * (h + 1) ^ (2 : ℕ) * nlrP50 h) * j ^ (5 : ℕ) +
      (12 * (h + 1) ^ (2 : ℕ) * nlrP60 h) * j ^ (6 : ℕ) +
      (36 * (h + 1) ^ (2 : ℕ) * (1 - h) * nlrP70 h) * j ^ (7 : ℕ) := by
  unfold nlrWRx nlrYT0 nlrYU0 nlrYV0 nlrB00 nlrB10 nlrB20 nlrP30 nlrP40 nlrP50 nlrP60 nlrP70
  ring

/-- The coefficient of `y^1` in the collection identity. -/
theorem nlr_coef1 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT0 h j + 96 * nlrWRx (h + j) * nlrYT1 h j + 12 * nlrGtx ((1
      - h) / 2) (h + j) * nlrSevx (h + j) - 12 * nlrGtx ((1 - h) / 2) (h + j) * nlrJtx ((1
      - h) / 2) (h + j) + 4 * nlrYU0 h j * nlrYV1 h j + 4 * nlrYU1 h j * nlrYV0 h j =
      ((1 + h) ^ (3 : ℕ) * h ^ (2 : ℕ) * nlrB01 h / 2) +
      ((1 + h) ^ (2 : ℕ) * h * nlrB11 h / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB21 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP31 h) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP41 h / 2) * j ^ (4 : ℕ) +
      (3 * (h + 1) * nlrP51 h / 2) * j ^ (5 : ℕ) +
      (6 * (h + 1) * nlrP61 h) * j ^ (6 : ℕ) +
      (3 * (h + 1) * nlrP71 h) * j ^ (7 : ℕ) +
      (24 * (h + 1) * (1 - h) * nlrP81 h) * j ^ (8 : ℕ) +
      (36 * (h + 1) * (1 - h) * nlrP91 h) * j ^ (9 : ℕ) := by
  unfold nlrWRx nlrGtx nlrSevx nlrJtx nlrYT0 nlrYT1 nlrYU0 nlrYU1 nlrYV0 nlrYV1 nlrB01 nlrB11
    nlrB21 nlrP31 nlrP41 nlrP51 nlrP61 nlrP71 nlrP81 nlrP91
  ring

/-- The coefficient of `y^2` in the collection identity. -/
theorem nlr_coef2 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT1 h j + 96 * nlrWRx (h + j) * nlrYT2 h j + 24 * nlrGtx ((1
      - h) / 2) (h + j) * nlrSevx (h + j) - 48 * nlrGtx ((1 - h) / 2) (h + j) * nlrJtx ((1
      - h) / 2) (h + j) + 4 * nlrYU0 h j * nlrYV2 h j + 4 * nlrYU1 h j * nlrYV1 h j + 4
      * nlrYU2 h j * nlrYV0 h j =
      ((1 + h) ^ (3 : ℕ) * h * nlrB02 h / 2) +
      ((1 + h) ^ (2 : ℕ) * (1080 * h ^ (9 : ℕ) + nlrB12 h) / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB22 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP32 h / 2) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP42 h / 2) * j ^ (4 : ℕ) +
      (nlrP52 h / 2) * j ^ (5 : ℕ) +
      (nlrP62 h) * j ^ (6 : ℕ) +
      (nlrP72 h / 2) * j ^ (7 : ℕ) +
      (4 * nlrP82 h) * j ^ (8 : ℕ) +
      (6 * (1 - h) * nlrP92 h) * j ^ (9 : ℕ) +
      (432 * (1 - h)) * j ^ (10 : ℕ) := by
  unfold nlrWRx nlrGtx nlrSevx nlrJtx nlrYT1 nlrYT2 nlrYU0 nlrYU1 nlrYU2 nlrYV0 nlrYV1 nlrYV2
    nlrB02 nlrB12 nlrB22 nlrP32 nlrP42 nlrP52 nlrP62 nlrP72 nlrP82 nlrP92
  ring

/-- The coefficient of `y^3` in the collection identity. -/
theorem nlr_coef3 (h j : ℝ) :
    48 * nlrWRx (h + j) * nlrYT2 h j + 96 * nlrWRx (h + j) * nlrYT3 h j + 13 * nlrGtx ((1
      - h) / 2) (h + j) * nlrSevx (h + j) - 73 * nlrGtx ((1 - h) / 2) (h + j) * nlrJtx ((1
      - h) / 2) (h + j) + 4 * nlrYU0 h j * nlrYV3 h j + 4 * nlrYU1 h j * nlrYV2 h j + 4
      * nlrYU2 h j * nlrYV1 h j + 4 * nlrYU3 h j * nlrYV0 h j =
      ((1 + h) ^ (3 : ℕ) * nlrB03 h / 2) +
      ((1 + h) ^ (2 : ℕ) * (936 * h ^ (9 : ℕ) + nlrB13 h) / 2) * j +
      ((1 + h) ^ (2 : ℕ) * nlrB23 h / 2) * j ^ (2 : ℕ) +
      ((h + 1) * nlrP33 h / 2) * j ^ (3 : ℕ) +
      ((h + 1) * nlrP43 h / 2) * j ^ (4 : ℕ) +
      (nlrP53 h / 2) * j ^ (5 : ℕ) +
      (nlrP63 h / 2) * j ^ (6 : ℕ) +
      (4 * nlrP73 h) * j ^ (7 : ℕ) +
      (2 * nlrP83 h) * j ^ (8 : ℕ) +
      (24 * (1 - h) * nlrP93 h) * j ^ (9 : ℕ) +
      (1080 * (1 - h)) * j ^ (10 : ℕ) := by
  unfold nlrWRx nlrGtx nlrSevx nlrJtx nlrYT2 nlrYT3 nlrYU0 nlrYU1 nlrYU2 nlrYU3 nlrYV0 nlrYV1
    nlrYV2 nlrYV3 nlrB03 nlrB13 nlrB23 nlrP33 nlrP43 nlrP53 nlrP63 nlrP73 nlrP83 nlrP93
  ring

end SmoothedOctagon
