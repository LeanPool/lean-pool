/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational274Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 274 piece 00 selectors 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 07 table.
-/
def candidate26Aux14Rational274Piece00Selector6A07 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0,
          0, 0, 0, 26, 0, 0, 4, 1, 0, 0, 17, 0, 0, 0, 5, 0, 0, 2, 28, 0, 0, 15, 0, 0, 0,
          0, 21, 0, 0, 0, 0, 8, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 8, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 7
        candidate26Aux14Rational274Piece00Selector6A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 08 table.
-/
def candidate26Aux14Rational274Piece00Selector6A08 (b c : Fin 11) : Fin 33 :=
  (#[5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 6, 0, 0, 10, 23, 0, 0, 7, 0, 0, 14, 0, 0, 0,
          0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 15, 0, 0, 5, 0,
          7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 8, 0, 0, 0, 0,
          6, 0, 5, 0, 0, 12, 0, 7, 0, 0, 0, 0, 0, 2, 0, 0, 15, 0, 0, 0, 0, 13, 0, 0, 0, 0,
          0, 0, 0, 0, 12, 0, 0, 6, 0, 0, 3, 0, 0, 0, 7, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 8
        candidate26Aux14Rational274Piece00Selector6A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 09 table.
-/
def candidate26Aux14Rational274Piece00Selector6A09 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 5, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 16, 14, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 9, 18, 0, 0, 0, 0, 0, 0, 16, 0, 0, 1, 0, 0, 0, 15, 0, 9, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A09_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 9
        candidate26Aux14Rational274Piece00Selector6A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 6 a 10 table.
-/
def candidate26Aux14Rational274Piece00Selector6A10 (b c : Fin 11) : Fin 33 :=
  (#[9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 20, 0, 0, 0, 0, 22, 10, 0, 0, 0,
          0, 0, 0, 0, 0, 14, 0, 0, 10, 0, 2, 0, 0, 7, 0, 9, 0, 0, 0, 5, 0, 0, 2, 22, 0, 0,
          11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0,
          3, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 9, 0, 4, 0, 0, 1, 0, 2, 0, 14, 13, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 11, 12, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector6A10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 6) 6 10
        candidate26Aux14Rational274Piece00Selector6A10 =
      true :=
  by decide +kernel

end Freely290
