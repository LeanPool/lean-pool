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

/-- Terms 0–29 of `M Ψ₂(M/2)` with their certificates. -/
def domChunkTwoFirst : List Term := [
  ((-1/2 : ℚ), ![3, 3, 0, 0, 0], ![352, 1, 2, 353, 4]),
  ((1/2 : ℚ), ![3, 2, 1, 0, 0], ![354, 2, 12, 355, 16]),
  ((1/2 : ℚ), ![3, 2, 0, 0, 1], ![356, 4, 16, 357, 19]),
  ((1 : ℚ), ![3, 1, 2, 0, 0], ![358, 12, 35, 359, 39]),
  ((2 : ℚ), ![3, 1, 1, 0, 1], ![360, 16, 39, 361, 41]),
  ((1 : ℚ), ![3, 1, 0, 0, 2], ![362, 19, 41, 363, 42]),
  ((3/2 : ℚ), ![2, 3, 1, 0, 0], ![2, 46, 6, 7, 8]),
  ((-1/2 : ℚ), ![2, 3, 0, 1, 0], ![353, 50, 7, 364, 10]),
  ((-1/2 : ℚ), ![2, 3, 0, 0, 1], ![4, 53, 8, 10, 11]),
  ((-4 : ℚ), ![2, 2, 2, 0, 0], ![12, 6, 23, 14, 25]),
  ((-3/2 : ℚ), ![2, 2, 1, 1, 0], ![355, 7, 14, 365, 17]),
  ((2 : ℚ), ![2, 2, 1, 0, 1], ![16, 8, 25, 17, 28]),
  ((1/2 : ℚ), ![2, 2, 0, 1, 1], ![357, 10, 17, 366, 20]),
  ((1 : ℚ), ![2, 1, 3, 0, 0], ![35, 23, 367, 90, 368]),
  ((-1 : ℚ), ![2, 1, 2, 1, 0], ![359, 14, 90, 369, 92]),
  ((-1 : ℚ), ![2, 1, 2, 0, 1], ![39, 25, 368, 92, 370]),
  ((-3 : ℚ), ![2, 1, 1, 0, 2], ![41, 28, 370, 94, 371]),
  ((1 : ℚ), ![2, 1, 0, 1, 2], ![363, 20, 94, 372, 373]),
  ((-1 : ℚ), ![2, 1, 0, 0, 3], ![42, 31, 371, 373, 374]),
  ((3/2 : ℚ), ![1, 3, 2, 0, 0], ![6, 100, 64, 56, 66]),
  ((2 : ℚ), ![1, 3, 1, 1, 0], ![7, 104, 56, 58, 59]),
  ((2 : ℚ), ![1, 3, 1, 0, 1], ![8, 107, 66, 59, 69]),
  ((1/2 : ℚ), ![1, 3, 0, 2, 0], ![364, 109, 58, 375, 61]),
  ((-2 : ℚ), ![1, 3, 0, 1, 1], ![10, 112, 59, 61, 62]),
  ((1/2 : ℚ), ![1, 3, 0, 0, 2], ![11, 376, 69, 62, 72]),
  ((1/2 : ℚ), ![1, 2, 3, 0, 0], ![23, 64, 377, 147, 378]),
  ((2 : ℚ), ![1, 2, 2, 1, 0], ![14, 56, 147, 67, 149]),
  ((-3/2 : ℚ), ![1, 2, 2, 0, 1], ![25, 66, 378, 149, 379]),
  ((-5/2 : ℚ), ![1, 2, 1, 2, 0], ![365, 58, 67, 380, 70]),
  ((12 : ℚ), ![1, 2, 1, 1, 1], ![17, 59, 149, 70, 153])
]

theorem evalTerms_domChunk₂_0 (A M c a b : ℝ) :
    evalTerms domChunkTwoFirst (gz A M c a b) =
      (-1 / 2) * (A ^ 3 * M ^ 3) +
      (1 / 2) * (A ^ 3 * M ^ 2 * c) +
      (1 / 2) * (A ^ 3 * M ^ 2 * b) +
      (1) * (A ^ 3 * M * c ^ 2) +
      (2) * (A ^ 3 * M * c * b) +
      (1) * (A ^ 3 * M * b ^ 2) +
      (3 / 2) * (A ^ 2 * M ^ 3 * c) +
      (-1 / 2) * (A ^ 2 * M ^ 3 * a) +
      (-1 / 2) * (A ^ 2 * M ^ 3 * b) +
      (-4) * (A ^ 2 * M ^ 2 * c ^ 2) +
      (-3 / 2) * (A ^ 2 * M ^ 2 * c * a) +
      (2) * (A ^ 2 * M ^ 2 * c * b) +
      (1 / 2) * (A ^ 2 * M ^ 2 * a * b) +
      (1) * (A ^ 2 * M * c ^ 3) +
      (-1) * (A ^ 2 * M * c ^ 2 * a) +
      (-1) * (A ^ 2 * M * c ^ 2 * b) +
      (-3) * (A ^ 2 * M * c * b ^ 2) +
      (1) * (A ^ 2 * M * a * b ^ 2) +
      (-1) * (A ^ 2 * M * b ^ 3) +
      (3 / 2) * (A * M ^ 3 * c ^ 2) +
      (2) * (A * M ^ 3 * c * a) +
      (2) * (A * M ^ 3 * c * b) +
      (1 / 2) * (A * M ^ 3 * a ^ 2) +
      (-2) * (A * M ^ 3 * a * b) +
      (1 / 2) * (A * M ^ 3 * b ^ 2) +
      (1 / 2) * (A * M ^ 2 * c ^ 3) +
      (2) * (A * M ^ 2 * c ^ 2 * a) +
      (-3 / 2) * (A * M ^ 2 * c ^ 2 * b) +
      (-5 / 2) * (A * M ^ 2 * c * a ^ 2) +
      (12) * (A * M ^ 2 * c * a * b) := by
  simp only [evalTerms, domChunkTwoFirst, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₂_0_ok :
    domChunkTwoFirst.all (termOK domN domS 1 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
