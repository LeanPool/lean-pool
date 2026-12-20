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

/-- Terms 60–62 of `M Ψ₂(M/2)` with their certificates. -/
def domChunkTwoThird : List Term := [
  ((1 : ℚ), ![0, 1, 1, 2, 2], ![165, 237, 416, 252, 417]),
  ((1 : ℚ), ![0, 1, 0, 3, 2], ![393, 305, 252, 418, 325]),
  ((1 : ℚ), ![0, 1, 0, 2, 3], ![394, 306, 417, 325, 419])
]

theorem evalTerms_domChunk₂_2 (A M c a b : ℝ) :
    evalTerms domChunkTwoThird (gz A M c a b) =
      (1) * (M * c * a ^ 2 * b ^ 2) +
      (1) * (M * a ^ 3 * b ^ 2) +
      (1) * (M * a ^ 2 * b ^ 3) := by
  simp only [evalTerms, domChunkTwoThird, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₂_2_ok :
    domChunkTwoThird.all (termOK domN domS 1 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
