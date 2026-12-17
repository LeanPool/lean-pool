/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational274Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 274 piece 00 selectors 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 09 table.
-/
def candidate26Aux14Rational274Piece00Selector2A09 (b c : Fin 11) : Fin 33 :=
  (#[0, 1, 10, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 9, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 0, 7, 0,
          0, 6, 0, 0, 0, 0, 0, 21, 18, 0, 0, 0, 0, 9, 14, 0, 0, 0, 0, 0, 5, 15, 10, 6, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 2, 22, 0, 0, 0, 0, 0, 0, 13, 16, 0, 0, 0, 0, 15, 12, 0, 10, 0, 0, 0, 7, 0,
          0, 2, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 5, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A09_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 9
        candidate26Aux14Rational274Piece00Selector2A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 10 table.
-/
def candidate26Aux14Rational274Piece00Selector2A10 (b c : Fin 11) : Fin 33 :=
  (#[5, 0, 0, 0, 9, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 12, 1, 0, 2, 0, 0, 0, 0, 18, 0, 0, 0,
          25, 21, 0, 0, 0, 8, 0, 0, 0, 0, 13, 0, 0, 12, 0, 0, 0, 0, 0, 23, 7, 0, 0, 0, 0,
          6, 10, 0, 2, 0, 0, 7, 0, 15, 5, 0, 6, 0, 0, 9, 0, 0, 7, 0, 5, 12, 0, 6, 0, 0, 0,
          0, 0, 7, 0, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 14, 0, 0, 25, 0, 0, 0, 0, 4, 0, 0, 0,
          12, 13, 0, 0, 0, 1, 0, 0, 0, 0, 10, 2, 15, 19, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 10
        candidate26Aux14Rational274Piece00Selector2A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 4 a 00 table.
-/
def candidate26Aux14Rational274Piece00Selector4A00 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0,
          0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector4A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 4) 4 0
        candidate26Aux14Rational274Piece00Selector4A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 4 a 01 table.
-/
def candidate26Aux14Rational274Piece00Selector4A01 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5, 15, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 26, 17, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 8, 0, 5, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector4A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 4) 4 1
        candidate26Aux14Rational274Piece00Selector4A01 =
      true :=
  by decide +kernel

end Freely290
