/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational274Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 274 piece 00 selectors 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 03 table.
-/
def candidate26Aux14Rational274Piece00Selector6A03 (b c : Fin 11) : Fin 33 :=
  (#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 13, 0, 0, 21, 5, 0, 0, 12, 0, 0, 19, 0, 0, 0,
          0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 5, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0,
          3, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 13, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0,
          0, 0, 0, 12, 0, 0, 3, 0, 0, 13, 9, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 3
        candidate26Aux14Rational274Piece00Selector6A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 04 table.
-/
def candidate26Aux14Rational274Piece00Selector6A04 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 5, 16, 0, 0, 6, 0, 0, 0, 1, 0, 0, 26, 17, 0, 0, 4, 0, 0, 0, 0, 5,
          0, 0, 0, 0, 8, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 8, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 4
        candidate26Aux14Rational274Piece00Selector6A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 05 table.
-/
def candidate26Aux14Rational274Piece00Selector6A05 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 10, 0, 0, 0, 0, 0, 15, 0, 0,
          12, 13, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 10, 7, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 14,
          21, 0, 0, 18, 0, 0, 0, 0, 0, 2, 0, 0, 22, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 5
        candidate26Aux14Rational274Piece00Selector6A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 06 table.
-/
def candidate26Aux14Rational274Piece00Selector6A06 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 12,
          13, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 23, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 11,
          0, 0, 3, 0, 0, 0, 0, 0, 24, 0, 0, 17, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 6
        candidate26Aux14Rational274Piece00Selector6A06 =
      true :=
  by decide +kernel

end Freely290
