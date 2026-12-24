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

/-- Terms 90–119 of `M Ψ₁(M/2)` with their certificates. -/
def domChunkOneFourth : List Term := [
  ((1 : ℚ), ![1, 4, 1, 3, 0], ![120, 183, 201, 205, 206]),
  ((15 : ℚ), ![1, 4, 1, 2, 1], ![121, 184, 202, 206, 207]),
  ((15 : ℚ), ![1, 4, 1, 1, 2], ![122, 186, 203, 207, 208]),
  ((1 : ℚ), ![1, 4, 1, 0, 3], ![123, 188, 204, 208, 209]),
  ((1 : ℚ), ![1, 4, 0, 3, 1], ![124, 190, 206, 210, 211]),
  ((5/2 : ℚ), ![1, 4, 0, 2, 2], ![125, 191, 207, 211, 212]),
  ((-3 : ℚ), ![1, 4, 0, 1, 3], ![126, 193, 208, 212, 213]),
  ((-3/2 : ℚ), ![1, 4, 0, 0, 4], ![128, 194, 209, 213, 214]),
  ((6 : ℚ), ![1, 3, 4, 1, 0], ![130, 196, 215, 216, 217]),
  ((12 : ℚ), ![1, 3, 3, 2, 0], ![132, 198, 216, 218, 219]),
  ((25 : ℚ), ![1, 3, 3, 1, 1], ![133, 199, 217, 219, 220]),
  ((3 : ℚ), ![1, 3, 2, 3, 0], ![135, 201, 218, 221, 222]),
  ((38 : ℚ), ![1, 3, 2, 2, 1], ![136, 202, 219, 222, 223]),
  ((27 : ℚ), ![1, 3, 2, 1, 2], ![137, 203, 220, 223, 224]),
  ((9 : ℚ), ![1, 3, 1, 3, 1], ![139, 206, 222, 225, 226]),
  ((20 : ℚ), ![1, 3, 1, 2, 2], ![140, 207, 223, 226, 227]),
  ((9 : ℚ), ![1, 3, 1, 1, 3], ![141, 208, 224, 227, 228]),
  ((-4 : ℚ), ![1, 3, 0, 2, 3], ![144, 212, 227, 229, 230]),
  ((-3 : ℚ), ![1, 3, 0, 1, 4], ![145, 213, 228, 230, 231]),
  ((9/2 : ℚ), ![1, 2, 4, 2, 0], ![148, 216, 232, 233, 234]),
  ((3 : ℚ), ![1, 2, 3, 3, 0], ![151, 218, 233, 235, 236]),
  ((25 : ℚ), ![1, 2, 3, 2, 1], ![152, 219, 234, 236, 237]),
  ((16 : ℚ), ![1, 2, 2, 3, 1], ![154, 222, 236, 238, 239]),
  ((47/2 : ℚ), ![1, 2, 2, 2, 2], ![155, 223, 237, 239, 240]),
  ((4 : ℚ), ![1, 2, 1, 3, 2], ![157, 226, 239, 241, 242]),
  ((4 : ℚ), ![1, 2, 1, 2, 3], ![158, 227, 240, 242, 243]),
  ((-3 : ℚ), ![1, 2, 0, 3, 3], ![160, 229, 242, 244, 245]),
  ((-5 : ℚ), ![1, 2, 0, 2, 4], ![161, 230, 243, 245, 246]),
  ((1 : ℚ), ![1, 1, 4, 3, 0], ![247, 233, 248, 249, 250]),
  ((8 : ℚ), ![1, 1, 3, 3, 1], ![164, 236, 250, 251, 252])
]

theorem evalTerms_domChunk₁_3 (A M c a b : ℝ) :
    evalTerms domChunkOneFourth (gz A M c a b) =
      (1) * (A * M ^ 4 * c * a ^ 3) +
      (15) * (A * M ^ 4 * c * a ^ 2 * b) +
      (15) * (A * M ^ 4 * c * a * b ^ 2) +
      (1) * (A * M ^ 4 * c * b ^ 3) +
      (1) * (A * M ^ 4 * a ^ 3 * b) +
      (5 / 2) * (A * M ^ 4 * a ^ 2 * b ^ 2) +
      (-3) * (A * M ^ 4 * a * b ^ 3) +
      (-3 / 2) * (A * M ^ 4 * b ^ 4) +
      (6) * (A * M ^ 3 * c ^ 4 * a) +
      (12) * (A * M ^ 3 * c ^ 3 * a ^ 2) +
      (25) * (A * M ^ 3 * c ^ 3 * a * b) +
      (3) * (A * M ^ 3 * c ^ 2 * a ^ 3) +
      (38) * (A * M ^ 3 * c ^ 2 * a ^ 2 * b) +
      (27) * (A * M ^ 3 * c ^ 2 * a * b ^ 2) +
      (9) * (A * M ^ 3 * c * a ^ 3 * b) +
      (20) * (A * M ^ 3 * c * a ^ 2 * b ^ 2) +
      (9) * (A * M ^ 3 * c * a * b ^ 3) +
      (-4) * (A * M ^ 3 * a ^ 2 * b ^ 3) +
      (-3) * (A * M ^ 3 * a * b ^ 4) +
      (9 / 2) * (A * M ^ 2 * c ^ 4 * a ^ 2) +
      (3) * (A * M ^ 2 * c ^ 3 * a ^ 3) +
      (25) * (A * M ^ 2 * c ^ 3 * a ^ 2 * b) +
      (16) * (A * M ^ 2 * c ^ 2 * a ^ 3 * b) +
      (47 / 2) * (A * M ^ 2 * c ^ 2 * a ^ 2 * b ^ 2) +
      (4) * (A * M ^ 2 * c * a ^ 3 * b ^ 2) +
      (4) * (A * M ^ 2 * c * a ^ 2 * b ^ 3) +
      (-3) * (A * M ^ 2 * a ^ 3 * b ^ 3) +
      (-5) * (A * M ^ 2 * a ^ 2 * b ^ 4) +
      (1) * (A * M * c ^ 4 * a ^ 3) +
      (8) * (A * M * c ^ 3 * a ^ 3 * b) := by
  simp only [evalTerms, domChunkOneFourth, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₁_3_ok :
    domChunkOneFourth.all (termOK domN domS 2 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
