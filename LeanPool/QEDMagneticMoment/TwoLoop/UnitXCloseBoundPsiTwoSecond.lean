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

/-- Terms 30–59 of `M Ψ₂(M/2)` with their certificates. -/
def domChunkTwoSecond : List Term := [
  ((-5/2 : ℚ), ![1, 2, 1, 0, 2], ![28, 69, 379, 153, 381]),
  ((3/2 : ℚ), ![1, 2, 0, 2, 1], ![366, 61, 70, 382, 73]),
  ((-2 : ℚ), ![1, 2, 0, 1, 2], ![20, 62, 153, 73, 383]),
  ((-1/2 : ℚ), ![1, 2, 0, 0, 3], ![31, 72, 381, 383, 384]),
  ((2 : ℚ), ![1, 1, 3, 1, 0], ![90, 147, 385, 386, 387]),
  ((-3 : ℚ), ![1, 1, 2, 2, 0], ![369, 67, 386, 388, 163]),
  ((-2 : ℚ), ![1, 1, 1, 2, 1], ![389, 70, 163, 390, 165]),
  ((-2 : ℚ), ![1, 1, 1, 1, 2], ![94, 153, 391, 165, 392]),
  ((1 : ℚ), ![1, 1, 0, 2, 2], ![372, 73, 165, 393, 394]),
  ((-1/2 : ℚ), ![0, 3, 3, 0, 0], ![64, 260, 395, 215, 396]),
  ((-1/2 : ℚ), ![0, 3, 2, 1, 0], ![56, 177, 215, 178, 217]),
  ((-1/2 : ℚ), ![0, 3, 2, 0, 1], ![66, 397, 396, 217, 398]),
  ((1/2 : ℚ), ![0, 3, 1, 2, 0], ![58, 182, 178, 183, 184]),
  ((-2 : ℚ), ![0, 3, 1, 1, 1], ![59, 185, 217, 184, 220]),
  ((1/2 : ℚ), ![0, 3, 1, 0, 2], ![69, 399, 398, 220, 400]),
  ((1/2 : ℚ), ![0, 3, 0, 3, 0], ![375, 401, 183, 402, 190]),
  ((-3/2 : ℚ), ![0, 3, 0, 2, 1], ![61, 189, 184, 190, 191]),
  ((-3/2 : ℚ), ![0, 3, 0, 1, 2], ![62, 403, 220, 191, 279]),
  ((1/2 : ℚ), ![0, 3, 0, 0, 3], ![72, 404, 400, 279, 405]),
  ((1/2 : ℚ), ![0, 2, 3, 1, 0], ![147, 215, 406, 232, 407]),
  ((1/2 : ℚ), ![0, 2, 2, 1, 1], ![149, 217, 407, 234, 408]),
  ((-1/2 : ℚ), ![0, 2, 1, 3, 0], ![380, 183, 201, 409, 206]),
  ((-2 : ℚ), ![0, 2, 1, 2, 1], ![70, 184, 234, 206, 237]),
  ((3/2 : ℚ), ![0, 2, 1, 1, 2], ![153, 220, 408, 237, 410]),
  ((3/2 : ℚ), ![0, 2, 0, 3, 1], ![382, 190, 206, 411, 305]),
  ((-8 : ℚ), ![0, 2, 0, 2, 2], ![73, 191, 237, 305, 306]),
  ((3/2 : ℚ), ![0, 2, 0, 1, 3], ![383, 279, 410, 306, 412]),
  ((1 : ℚ), ![0, 1, 3, 2, 0], ![386, 232, 413, 248, 414]),
  ((-1 : ℚ), ![0, 1, 2, 3, 0], ![388, 201, 248, 415, 250]),
  ((1 : ℚ), ![0, 1, 2, 2, 1], ![163, 234, 414, 250, 416])
]

theorem evalTerms_domChunk₂_1 (A M c a b : ℝ) :
    evalTerms domChunkTwoSecond (gz A M c a b) =
      (-5 / 2) * (A * M ^ 2 * c * b ^ 2) +
      (3 / 2) * (A * M ^ 2 * a ^ 2 * b) +
      (-2) * (A * M ^ 2 * a * b ^ 2) +
      (-1 / 2) * (A * M ^ 2 * b ^ 3) +
      (2) * (A * M * c ^ 3 * a) +
      (-3) * (A * M * c ^ 2 * a ^ 2) +
      (-2) * (A * M * c * a ^ 2 * b) +
      (-2) * (A * M * c * a * b ^ 2) +
      (1) * (A * M * a ^ 2 * b ^ 2) +
      (-1 / 2) * (M ^ 3 * c ^ 3) +
      (-1 / 2) * (M ^ 3 * c ^ 2 * a) +
      (-1 / 2) * (M ^ 3 * c ^ 2 * b) +
      (1 / 2) * (M ^ 3 * c * a ^ 2) +
      (-2) * (M ^ 3 * c * a * b) +
      (1 / 2) * (M ^ 3 * c * b ^ 2) +
      (1 / 2) * (M ^ 3 * a ^ 3) +
      (-3 / 2) * (M ^ 3 * a ^ 2 * b) +
      (-3 / 2) * (M ^ 3 * a * b ^ 2) +
      (1 / 2) * (M ^ 3 * b ^ 3) +
      (1 / 2) * (M ^ 2 * c ^ 3 * a) +
      (1 / 2) * (M ^ 2 * c ^ 2 * a * b) +
      (-1 / 2) * (M ^ 2 * c * a ^ 3) +
      (-2) * (M ^ 2 * c * a ^ 2 * b) +
      (3 / 2) * (M ^ 2 * c * a * b ^ 2) +
      (3 / 2) * (M ^ 2 * a ^ 3 * b) +
      (-8) * (M ^ 2 * a ^ 2 * b ^ 2) +
      (3 / 2) * (M ^ 2 * a * b ^ 3) +
      (1) * (M * c ^ 3 * a ^ 2) +
      (-1) * (M * c ^ 2 * a ^ 3) +
      (1) * (M * c ^ 2 * a ^ 2 * b) := by
  simp only [evalTerms, domChunkTwoSecond, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₂_1_ok :
    domChunkTwoSecond.all (termOK domN domS 1 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
