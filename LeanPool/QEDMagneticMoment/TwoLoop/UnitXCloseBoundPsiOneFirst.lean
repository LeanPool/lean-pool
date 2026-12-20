/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.TwoLoop.UnitXCloseBoundCertificates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # One polynomial chunk of the crossed-ladder bound -/

@[expose] public section

namespace QED.TwoLoop.UnitXClose

open QED.TwoLoop.UnitXGraph

/-- Terms 0–29 of `M Ψ₁(M/2)` with their certificates. -/
def domChunkOneFirst : List Term := [
  ((1/2 : ℚ), ![4, 5, 0, 0, 0], ![0, 1, 2, 3, 4]),
  ((5/2 : ℚ), ![4, 4, 1, 0, 0], ![5, 2, 6, 7, 8]),
  ((3/2 : ℚ), ![4, 4, 0, 0, 1], ![9, 4, 8, 10, 11]),
  ((1 : ℚ), ![4, 3, 2, 0, 0], ![12, 6, 13, 14, 15]),
  ((6 : ℚ), ![4, 3, 1, 0, 1], ![16, 8, 15, 17, 18]),
  ((3/2 : ℚ), ![4, 3, 0, 0, 2], ![19, 11, 18, 20, 21]),
  ((-3 : ℚ), ![4, 2, 3, 0, 0], ![22, 13, 23, 24, 25]),
  ((1 : ℚ), ![4, 2, 2, 0, 1], ![26, 15, 25, 27, 28]),
  ((9/2 : ℚ), ![4, 2, 1, 0, 2], ![29, 18, 28, 30, 31]),
  ((1/2 : ℚ), ![4, 2, 0, 0, 3], ![32, 21, 31, 33, 34]),
  ((-2 : ℚ), ![4, 1, 4, 0, 0], ![35, 23, 36, 37, 38]),
  ((-3 : ℚ), ![4, 1, 3, 0, 1], ![39, 25, 38, 40, 41]),
  ((1 : ℚ), ![4, 1, 1, 0, 3], ![42, 31, 43, 44, 45]),
  ((3 : ℚ), ![3, 5, 1, 0, 0], ![2, 46, 47, 48, 49]),
  ((2 : ℚ), ![3, 5, 0, 1, 0], ![3, 50, 48, 51, 52]),
  ((1 : ℚ), ![3, 5, 0, 0, 1], ![4, 53, 49, 52, 54]),
  ((17/2 : ℚ), ![3, 4, 2, 0, 0], ![6, 47, 55, 56, 57]),
  ((8 : ℚ), ![3, 4, 1, 1, 0], ![7, 48, 56, 58, 59]),
  ((12 : ℚ), ![3, 4, 1, 0, 1], ![8, 49, 57, 59, 60]),
  ((6 : ℚ), ![3, 4, 0, 1, 1], ![10, 52, 59, 61, 62]),
  ((3/2 : ℚ), ![3, 4, 0, 0, 2], ![11, 54, 60, 62, 63]),
  ((4 : ℚ), ![3, 3, 3, 0, 0], ![13, 55, 64, 65, 66]),
  ((9 : ℚ), ![3, 3, 2, 1, 0], ![14, 56, 65, 67, 68]),
  ((14 : ℚ), ![3, 3, 2, 0, 1], ![15, 57, 66, 68, 69]),
  ((25 : ℚ), ![3, 3, 1, 1, 1], ![17, 59, 68, 70, 71]),
  ((12 : ℚ), ![3, 3, 1, 0, 2], ![18, 60, 69, 71, 72]),
  ((6 : ℚ), ![3, 3, 0, 1, 2], ![20, 62, 71, 73, 74]),
  ((-3 : ℚ), ![3, 2, 4, 0, 0], ![23, 64, 75, 76, 77]),
  ((25 : ℚ), ![3, 2, 2, 1, 1], ![27, 68, 78, 79, 80]),
  ((9/2 : ℚ), ![3, 2, 2, 0, 2], ![28, 69, 81, 80, 82])
]

theorem evalTerms_domChunk₁_0 (A M c a b : ℝ) :
    evalTerms domChunkOneFirst (gz A M c a b) =
      (1 / 2) * (A ^ 4 * M ^ 5) +
      (5 / 2) * (A ^ 4 * M ^ 4 * c) +
      (3 / 2) * (A ^ 4 * M ^ 4 * b) +
      (1) * (A ^ 4 * M ^ 3 * c ^ 2) +
      (6) * (A ^ 4 * M ^ 3 * c * b) +
      (3 / 2) * (A ^ 4 * M ^ 3 * b ^ 2) +
      (-3) * (A ^ 4 * M ^ 2 * c ^ 3) +
      (1) * (A ^ 4 * M ^ 2 * c ^ 2 * b) +
      (9 / 2) * (A ^ 4 * M ^ 2 * c * b ^ 2) +
      (1 / 2) * (A ^ 4 * M ^ 2 * b ^ 3) +
      (-2) * (A ^ 4 * M * c ^ 4) +
      (-3) * (A ^ 4 * M * c ^ 3 * b) +
      (1) * (A ^ 4 * M * c * b ^ 3) +
      (3) * (A ^ 3 * M ^ 5 * c) +
      (2) * (A ^ 3 * M ^ 5 * a) +
      (1) * (A ^ 3 * M ^ 5 * b) +
      (17 / 2) * (A ^ 3 * M ^ 4 * c ^ 2) +
      (8) * (A ^ 3 * M ^ 4 * c * a) +
      (12) * (A ^ 3 * M ^ 4 * c * b) +
      (6) * (A ^ 3 * M ^ 4 * a * b) +
      (3 / 2) * (A ^ 3 * M ^ 4 * b ^ 2) +
      (4) * (A ^ 3 * M ^ 3 * c ^ 3) +
      (9) * (A ^ 3 * M ^ 3 * c ^ 2 * a) +
      (14) * (A ^ 3 * M ^ 3 * c ^ 2 * b) +
      (25) * (A ^ 3 * M ^ 3 * c * a * b) +
      (12) * (A ^ 3 * M ^ 3 * c * b ^ 2) +
      (6) * (A ^ 3 * M ^ 3 * a * b ^ 2) +
      (-3) * (A ^ 3 * M ^ 2 * c ^ 4) +
      (25) * (A ^ 3 * M ^ 2 * c ^ 2 * a * b) +
      (9 / 2) * (A ^ 3 * M ^ 2 * c ^ 2 * b ^ 2) := by
  simp only [evalTerms, domChunkOneFirst, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₁_0_ok :
    domChunkOneFirst.all (termOK domN domS 2 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
