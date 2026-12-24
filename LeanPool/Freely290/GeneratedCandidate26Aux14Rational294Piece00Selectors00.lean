/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational294Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 294 piece 00 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 0 a 00 table.
-/
def candidate26Aux14Rational294Piece00Selector0A00 (b c : Fin 5) : Fin 6 :=
  (#[0, 0, 0, 0, 0, 2, 5, 0, 0, 3, 2, 0, 5, 3, 0, 2, 0, 3, 5, 0, 2, 3, 0, 0, 5] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 0) 0 0
        candidate26Aux14Rational294Piece00Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 0 a 01 table.
-/
def candidate26Aux14Rational294Piece00Selector0A01 (b c : Fin 5) : Fin 6 :=
  (#[3, 4, 0, 0, 2, 1, 1, 1, 1, 1, 0, 4, 5, 3, 2, 0, 4, 3, 5, 2, 0, 0, 0, 0, 0] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 0) 0 1
        candidate26Aux14Rational294Piece00Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 0 a 02 table.
-/
def candidate26Aux14Rational294Piece00Selector0A02 (b c : Fin 5) : Fin 6 :=
  (#[3, 0, 4, 2, 0, 0, 5, 4, 2, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 3, 4, 2, 5] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector0A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 0) 0 2
        candidate26Aux14Rational294Piece00Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 0 a 03 table.
-/
def candidate26Aux14Rational294Piece00Selector0A03 (b c : Fin 5) : Fin 6 :=
  (#[3, 0, 2, 4, 0, 0, 5, 2, 4, 3, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 3, 2, 4, 5] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector0A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 0) 0 3
        candidate26Aux14Rational294Piece00Selector0A03 =
      true :=
  by decide +kernel

end Freely290
