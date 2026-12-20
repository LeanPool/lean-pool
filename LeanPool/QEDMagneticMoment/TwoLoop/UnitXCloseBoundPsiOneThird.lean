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

/-- Terms 60–89 of `M Ψ₁(M/2)` with their certificates. -/
def domChunkOneThird : List Term := [
  ((3 : ℚ), ![2, 3, 1, 0, 3], ![72, 123, 138, 141, 142]),
  ((11/2 : ℚ), ![2, 3, 0, 2, 2], ![73, 125, 140, 143, 144]),
  ((-3/2 : ℚ), ![2, 3, 0, 0, 4], ![88, 128, 142, 145, 146]),
  ((1 : ℚ), ![2, 2, 4, 1, 0], ![76, 130, 147, 148, 149]),
  ((9/2 : ℚ), ![2, 2, 3, 2, 0], ![150, 132, 148, 151, 152]),
  ((25 : ℚ), ![2, 2, 3, 1, 1], ![78, 133, 149, 152, 153]),
  ((71/2 : ℚ), ![2, 2, 2, 2, 1], ![79, 136, 152, 154, 155]),
  ((71/2 : ℚ), ![2, 2, 2, 1, 2], ![80, 137, 153, 155, 156]),
  ((47/2 : ℚ), ![2, 2, 1, 2, 2], ![83, 140, 155, 157, 158]),
  ((16 : ℚ), ![2, 2, 1, 1, 3], ![84, 141, 156, 158, 159]),
  ((-3/2 : ℚ), ![2, 2, 0, 2, 3], ![86, 144, 158, 160, 161]),
  ((-3/2 : ℚ), ![2, 2, 0, 1, 4], ![87, 145, 159, 161, 162]),
  ((15 : ℚ), ![2, 1, 3, 2, 1], ![93, 152, 163, 164, 165]),
  ((22 : ℚ), ![2, 1, 2, 2, 2], ![96, 155, 165, 166, 167]),
  ((5 : ℚ), ![2, 1, 1, 2, 3], ![98, 158, 167, 168, 169]),
  ((-2 : ℚ), ![2, 1, 0, 2, 4], ![170, 161, 169, 171, 172]),
  ((3 : ℚ), ![1, 5, 3, 0, 0], ![101, 173, 174, 175, 176]),
  ((6 : ℚ), ![1, 5, 2, 1, 0], ![102, 177, 175, 178, 179]),
  ((7 : ℚ), ![1, 5, 2, 0, 1], ![103, 180, 176, 179, 181]),
  ((3 : ℚ), ![1, 5, 1, 2, 0], ![105, 182, 178, 183, 184]),
  ((8 : ℚ), ![1, 5, 1, 1, 1], ![106, 185, 179, 184, 186]),
  ((3 : ℚ), ![1, 5, 1, 0, 2], ![108, 187, 181, 186, 188]),
  ((1 : ℚ), ![1, 5, 0, 2, 1], ![111, 189, 184, 190, 191]),
  ((-1 : ℚ), ![1, 5, 0, 0, 3], ![127, 192, 188, 193, 194]),
  ((5/2 : ℚ), ![1, 4, 4, 0, 0], ![114, 174, 195, 196, 197]),
  ((12 : ℚ), ![1, 4, 3, 1, 0], ![115, 175, 196, 198, 199]),
  ((8 : ℚ), ![1, 4, 3, 0, 1], ![116, 176, 197, 199, 200]),
  ((21/2 : ℚ), ![1, 4, 2, 2, 0], ![117, 178, 198, 201, 202]),
  ((28 : ℚ), ![1, 4, 2, 1, 1], ![118, 179, 199, 202, 203]),
  ((8 : ℚ), ![1, 4, 2, 0, 2], ![119, 181, 200, 203, 204])
]

theorem evalTerms_domChunk₁_2 (A M c a b : ℝ) :
    evalTerms domChunkOneThird (gz A M c a b) =
      (3) * (A ^ 2 * M ^ 3 * c * b ^ 3) +
      (11 / 2) * (A ^ 2 * M ^ 3 * a ^ 2 * b ^ 2) +
      (-3 / 2) * (A ^ 2 * M ^ 3 * b ^ 4) +
      (1) * (A ^ 2 * M ^ 2 * c ^ 4 * a) +
      (9 / 2) * (A ^ 2 * M ^ 2 * c ^ 3 * a ^ 2) +
      (25) * (A ^ 2 * M ^ 2 * c ^ 3 * a * b) +
      (71 / 2) * (A ^ 2 * M ^ 2 * c ^ 2 * a ^ 2 * b) +
      (71 / 2) * (A ^ 2 * M ^ 2 * c ^ 2 * a * b ^ 2) +
      (47 / 2) * (A ^ 2 * M ^ 2 * c * a ^ 2 * b ^ 2) +
      (16) * (A ^ 2 * M ^ 2 * c * a * b ^ 3) +
      (-3 / 2) * (A ^ 2 * M ^ 2 * a ^ 2 * b ^ 3) +
      (-3 / 2) * (A ^ 2 * M ^ 2 * a * b ^ 4) +
      (15) * (A ^ 2 * M * c ^ 3 * a ^ 2 * b) +
      (22) * (A ^ 2 * M * c ^ 2 * a ^ 2 * b ^ 2) +
      (5) * (A ^ 2 * M * c * a ^ 2 * b ^ 3) +
      (-2) * (A ^ 2 * M * a ^ 2 * b ^ 4) +
      (3) * (A * M ^ 5 * c ^ 3) +
      (6) * (A * M ^ 5 * c ^ 2 * a) +
      (7) * (A * M ^ 5 * c ^ 2 * b) +
      (3) * (A * M ^ 5 * c * a ^ 2) +
      (8) * (A * M ^ 5 * c * a * b) +
      (3) * (A * M ^ 5 * c * b ^ 2) +
      (1) * (A * M ^ 5 * a ^ 2 * b) +
      (-1) * (A * M ^ 5 * b ^ 3) +
      (5 / 2) * (A * M ^ 4 * c ^ 4) +
      (12) * (A * M ^ 4 * c ^ 3 * a) +
      (8) * (A * M ^ 4 * c ^ 3 * b) +
      (21 / 2) * (A * M ^ 4 * c ^ 2 * a ^ 2) +
      (28) * (A * M ^ 4 * c ^ 2 * a * b) +
      (8) * (A * M ^ 4 * c ^ 2 * b ^ 2) := by
  simp only [evalTerms, domChunkOneThird, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_five, gz, Matrix.cons_val]
  push_cast
  ring

theorem domChunk₁_2_ok :
    domChunkOneThird.all (termOK domN domS 2 domCerts) = true := by decide +kernel

end QED.TwoLoop.UnitXClose

end
