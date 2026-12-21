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

/-- Terms 150–168 of `M Ψ₁(M/2)` with their certificates. -/
def domChunkOneSixth : List Term := [
  ((6 : ℚ), ![0, 3, 3, 2, 1], ![219, 297, 315, 316, 317]),
  ((-3/2 : ℚ), ![0, 3, 2, 4, 0], ![221, 299, 318, 319, 320]),
  ((11/2 : ℚ), ![0, 3, 2, 2, 2], ![223, 301, 317, 321, 322]),
  ((-3 : ℚ), ![0, 3, 1, 4, 1], ![225, 304, 320, 323, 324]),
  ((-4 : ℚ), ![0, 3, 1, 3, 2], ![226, 305, 321, 324, 325]),
  ((-3 : ℚ), ![0, 3, 0, 4, 2], ![326, 309, 324, 327, 328]),
  ((-2 : ℚ), ![0, 3, 0, 3, 3], ![229, 310, 325, 328, 329]),
  ((-3 : ℚ), ![0, 3, 0, 2, 4], ![230, 311, 330, 329, 331]),
  ((1/2 : ℚ), ![0, 2, 4, 3, 0], ![233, 314, 332, 333, 334]),
  ((-1/2 : ℚ), ![0, 2, 3, 4, 0], ![235, 318, 333, 335, 336]),
  ((2 : ℚ), ![0, 2, 3, 3, 1], ![236, 316, 334, 336, 337]),
  ((-3/2 : ℚ), ![0, 2, 2, 4, 1], ![238, 320, 336, 338, 339]),
  ((-3/2 : ℚ), ![0, 2, 2, 3, 2], ![239, 321, 337, 339, 340]),
  ((-5 : ℚ), ![0, 2, 1, 4, 2], ![241, 324, 339, 341, 342]),
  ((-3 : ℚ), ![0, 2, 1, 3, 3], ![242, 325, 340, 342, 343]),
  ((-2 : ℚ), ![0, 2, 0, 4, 3], ![244, 328, 342, 344, 345]),
  ((-2 : ℚ), ![0, 2, 0, 3, 4], ![245, 329, 343, 345, 346]),
  ((-2 : ℚ), ![0, 1, 2, 4, 2], ![253, 339, 347, 348, 349]),
  ((-2 : ℚ), ![0, 1, 1, 4, 3], ![255, 342, 349, 350, 351])
]

theorem evalTerms_domChunk₁_5 (A M c a b : ℝ) :
    evalTerms domChunkOneSixth (gz A M c a b) =
      (6) * (M ^ 3 * c ^ 3 * a ^ 2 * b) +
      (-3 / 2) * (M ^ 3 * c ^ 2 * a ^ 4) +
      (11 / 2) * (M ^ 3 * c ^ 2 * a ^ 2 * b ^ 2) +
      (-3) * (M ^ 3 * c * a ^ 4 * b) +
      (-4) * (M ^ 3 * c * a ^ 3 * b ^ 2) +
      (-3) * (M ^ 3 * a ^ 4 * b ^ 2) +
      (-2) * (M ^ 3 * a ^ 3 * b ^ 3) +
      (-3) * (M ^ 3 * a ^ 2 * b ^ 4) +
      (1 / 2) * (M ^ 2 * c ^ 4 * a ^ 3) +
      (-1 / 2) * (M ^ 2 * c ^ 3 * a ^ 4) +
      (2) * (M ^ 2 * c ^ 3 * a ^ 3 * b) +
      (-3 / 2) * (M ^ 2 * c ^ 2 * a ^ 4 * b) +
      (-3 / 2) * (M ^ 2 * c ^ 2 * a ^ 3 * b ^ 2) +
      (-5) * (M ^ 2 * c * a ^ 4 * b ^ 2) +
      (-3) * (M ^ 2 * c * a ^ 3 * b ^ 3) +
      (-2) * (M ^ 2 * a ^ 4 * b ^ 3) +
      (-2) * (M ^ 2 * a ^ 3 * b ^ 4) +
      (-2) * (M * c ^ 2 * a ^ 4 * b ^ 2) +
      (-2) * (M * c * a ^ 4 * b ^ 3) := by
  simp only [evalTerms, domChunkOneSixth, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₁_5_ok :
    domChunkOneSixth.all (termOK domN domS 2 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
