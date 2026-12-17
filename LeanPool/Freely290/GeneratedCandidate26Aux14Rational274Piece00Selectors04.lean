/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational274Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 274 piece 00 selectors 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 05 table.
-/
def candidate26Aux14Rational274Piece00Selector2A05 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 1, 3, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 4, 0, 0,
          0, 0, 1, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 7, 0,
          4, 0, 3, 0, 0, 0, 9, 10, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 4, 0, 0, 0, 8, 0, 14, 0,
          6, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 6, 0, 0, 0,
          0, 2, 5, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 5
        candidate26Aux14Rational274Piece00Selector2A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 06 table.
-/
def candidate26Aux14Rational274Piece00Selector2A06 (b c : Fin 11) : Fin 33 :=
  (#[0, 0, 0, 0, 6, 4, 1, 2, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 15, 0,
          0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 1, 0, 0, 0, 0, 4,
          0, 8, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 8, 0, 21, 0, 0, 0, 13, 12, 0, 0, 0, 8, 0,
          19, 0, 2, 0, 0, 0, 0, 21, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 17, 0,
          0, 0, 0, 26, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 6
        candidate26Aux14Rational274Piece00Selector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 07 table.
-/
def candidate26Aux14Rational274Piece00Selector2A07 (b c : Fin 11) : Fin 33 :=
  (#[9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 9, 0, 2, 7, 0, 10, 0, 0, 0, 1, 0, 14, 0,
          0, 0, 0, 30, 0, 4, 14, 0, 0, 0, 13, 0, 0, 2, 0, 0, 0, 0, 9, 20, 0, 0, 0, 0, 0,
          0, 5, 8, 0, 0, 22, 11, 0, 0, 0, 0, 5, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 1, 0, 0,
          18, 12, 0, 0, 0, 0, 0, 0, 11, 8, 22, 0, 0, 0, 10, 0, 0, 14, 0, 0, 0, 0, 0, 0,
          22, 0, 0, 0, 0, 29, 0, 3, 15, 0, 0, 2, 0, 4, 1, 0, 9, 0, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 7
        candidate26Aux14Rational274Piece00Selector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 274 piece 00
selector 2 a 08 table.
-/
def candidate26Aux14Rational274Piece00Selector2A08 (b c : Fin 11) : Fin 33 :=
  (#[0, 2, 0, 0, 0, 5, 6, 0, 0, 0, 1, 0, 0, 2, 18, 0, 0, 0, 0, 9, 15, 0, 0, 0, 14, 0, 0,
          0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0,
          0, 0, 0, 13, 4, 0, 0, 0, 0, 0, 0, 1, 8, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0,
          0, 0, 9, 0, 0, 18, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0,
          0, 0, 0, 29, 0, 0, 0, 9, 4, 0, 0, 0, 0, 1, 10, 0] :
        Array (Fin 33)).getD
    (11 * b.val + c.val) 0

theorem candidate26Aux14Rational274Piece00Selector2A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 78
        candidate26Aux14Rational274Piece00Changes
        (candidate26Aux14Rational274Piece00Good 2) 2 8
        candidate26Aux14Rational274Piece00Selector2A08 =
      true :=
  by decide +kernel

end Freely290
