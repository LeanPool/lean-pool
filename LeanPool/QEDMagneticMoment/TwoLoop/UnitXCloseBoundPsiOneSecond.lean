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

/-- Terms 30–59 of `M Ψ₁(M/2)` with their certificates. -/
def domChunkOneSecond : List Term := [
  ((25 : ℚ), ![3, 2, 1, 1, 2], ![30, 71, 80, 83, 84]),
  ((3 : ℚ), ![3, 2, 1, 0, 3], ![31, 72, 82, 84, 85]),
  ((2 : ℚ), ![3, 2, 0, 1, 3], ![33, 74, 84, 86, 87]),
  ((-1/2 : ℚ), ![3, 2, 0, 0, 4], ![34, 88, 85, 87, 89]),
  ((-3 : ℚ), ![3, 1, 4, 1, 0], ![37, 76, 90, 91, 92]),
  ((4 : ℚ), ![3, 1, 3, 1, 1], ![40, 78, 92, 93, 94]),
  ((15 : ℚ), ![3, 1, 2, 1, 2], ![95, 80, 94, 96, 97]),
  ((8 : ℚ), ![3, 1, 1, 1, 3], ![44, 84, 97, 98, 99]),
  ((5 : ℚ), ![2, 5, 2, 0, 0], ![47, 100, 101, 102, 103]),
  ((7 : ℚ), ![2, 5, 1, 1, 0], ![48, 104, 102, 105, 106]),
  ((6 : ℚ), ![2, 5, 1, 0, 1], ![49, 107, 103, 106, 108]),
  ((2 : ℚ), ![2, 5, 0, 2, 0], ![51, 109, 105, 110, 111]),
  ((3 : ℚ), ![2, 5, 0, 1, 1], ![52, 112, 106, 111, 113]),
  ((17/2 : ℚ), ![2, 4, 3, 0, 0], ![55, 101, 114, 115, 116]),
  ((39/2 : ℚ), ![2, 4, 2, 1, 0], ![56, 102, 115, 117, 118]),
  ((39/2 : ℚ), ![2, 4, 2, 0, 1], ![57, 103, 116, 118, 119]),
  ((8 : ℚ), ![2, 4, 1, 2, 0], ![58, 105, 117, 120, 121]),
  ((28 : ℚ), ![2, 4, 1, 1, 1], ![59, 106, 118, 121, 122]),
  ((21/2 : ℚ), ![2, 4, 1, 0, 2], ![60, 108, 119, 122, 123]),
  ((7 : ℚ), ![2, 4, 0, 2, 1], ![61, 111, 121, 124, 125]),
  ((9/2 : ℚ), ![2, 4, 0, 1, 2], ![62, 113, 122, 125, 126]),
  ((-3/2 : ℚ), ![2, 4, 0, 0, 3], ![63, 127, 123, 126, 128]),
  ((1 : ℚ), ![2, 3, 4, 0, 0], ![64, 114, 129, 130, 131]),
  ((14 : ℚ), ![2, 3, 3, 1, 0], ![65, 115, 130, 132, 133]),
  ((9 : ℚ), ![2, 3, 3, 0, 1], ![66, 116, 131, 133, 134]),
  ((21/2 : ℚ), ![2, 3, 2, 2, 0], ![67, 117, 132, 135, 136]),
  ((50 : ℚ), ![2, 3, 2, 1, 1], ![68, 118, 133, 136, 137]),
  ((21/2 : ℚ), ![2, 3, 2, 0, 2], ![69, 119, 134, 137, 138]),
  ((27 : ℚ), ![2, 3, 1, 2, 1], ![70, 121, 136, 139, 140]),
  ((38 : ℚ), ![2, 3, 1, 1, 2], ![71, 122, 137, 140, 141])
]

theorem evalTerms_domChunk₁_1 (A M c a b : ℝ) :
    evalTerms domChunkOneSecond (gz A M c a b) =
      (25) * (A ^ 3 * M ^ 2 * c * a * b ^ 2) +
      (3) * (A ^ 3 * M ^ 2 * c * b ^ 3) +
      (2) * (A ^ 3 * M ^ 2 * a * b ^ 3) +
      (-1 / 2) * (A ^ 3 * M ^ 2 * b ^ 4) +
      (-3) * (A ^ 3 * M * c ^ 4 * a) +
      (4) * (A ^ 3 * M * c ^ 3 * a * b) +
      (15) * (A ^ 3 * M * c ^ 2 * a * b ^ 2) +
      (8) * (A ^ 3 * M * c * a * b ^ 3) +
      (5) * (A ^ 2 * M ^ 5 * c ^ 2) +
      (7) * (A ^ 2 * M ^ 5 * c * a) +
      (6) * (A ^ 2 * M ^ 5 * c * b) +
      (2) * (A ^ 2 * M ^ 5 * a ^ 2) +
      (3) * (A ^ 2 * M ^ 5 * a * b) +
      (17 / 2) * (A ^ 2 * M ^ 4 * c ^ 3) +
      (39 / 2) * (A ^ 2 * M ^ 4 * c ^ 2 * a) +
      (39 / 2) * (A ^ 2 * M ^ 4 * c ^ 2 * b) +
      (8) * (A ^ 2 * M ^ 4 * c * a ^ 2) +
      (28) * (A ^ 2 * M ^ 4 * c * a * b) +
      (21 / 2) * (A ^ 2 * M ^ 4 * c * b ^ 2) +
      (7) * (A ^ 2 * M ^ 4 * a ^ 2 * b) +
      (9 / 2) * (A ^ 2 * M ^ 4 * a * b ^ 2) +
      (-3 / 2) * (A ^ 2 * M ^ 4 * b ^ 3) +
      (1) * (A ^ 2 * M ^ 3 * c ^ 4) +
      (14) * (A ^ 2 * M ^ 3 * c ^ 3 * a) +
      (9) * (A ^ 2 * M ^ 3 * c ^ 3 * b) +
      (21 / 2) * (A ^ 2 * M ^ 3 * c ^ 2 * a ^ 2) +
      (50) * (A ^ 2 * M ^ 3 * c ^ 2 * a * b) +
      (21 / 2) * (A ^ 2 * M ^ 3 * c ^ 2 * b ^ 2) +
      (27) * (A ^ 2 * M ^ 3 * c * a ^ 2 * b) +
      (38) * (A ^ 2 * M ^ 3 * c * a * b ^ 2) := by
  simp only [evalTerms, domChunkOneSecond, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₁_1_ok :
    domChunkOneSecond.all (termOK domN domS 2 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
