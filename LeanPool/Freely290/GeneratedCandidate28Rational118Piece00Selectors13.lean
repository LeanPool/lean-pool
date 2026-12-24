/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 rational 118 piece 00 selectors 13

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 4 a 08 table.
-/
def candidate28Rational118Piece00Selector4A08 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 0, 29, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 0, 0, 0, 6, 0, 21, 0,
          0, 0, 0, 0, 0, 7, 2, 0, 20, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 3, 4,
          0, 0, 0, 0, 0, 0, 11, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 0, 0, 0,
          0, 11, 3, 0, 0, 5, 9, 0, 0, 2, 0, 27, 0, 0, 7, 4, 0, 0, 1, 0, 0, 5, 0, 23, 0, 0,
          0, 0, 24, 0, 8, 0, 0, 0, 0, 0, 4, 16, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector4A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 4) 4 8
        candidate28Rational118Piece00Selector4A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 4 a 09 table.
-/
def candidate28Rational118Piece00Selector4A09 (b c : Fin 11) : Fin 35 :=
  (#[0, 30, 6, 0, 0, 0, 0, 25, 0, 14, 17, 12, 17, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 6, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, 0, 0, 34, 9, 0,
          0, 0, 0, 3, 0, 26, 0, 0, 0, 18, 0, 0, 15, 0, 10, 0, 20, 0, 0, 16, 14, 0, 0, 7,
          0, 0, 0, 0, 0, 0, 20, 4, 0, 0, 0, 0, 0, 6, 0, 13, 0, 0, 0, 0, 2, 0, 0, 20, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 5, 25, 0, 0, 0, 0, 0, 0, 0, 0, 1] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector4A09_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 4) 4 9
        candidate28Rational118Piece00Selector4A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 4 a 10 table.
-/
def candidate28Rational118Piece00Selector4A10 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 26, 0, 4, 0, 0, 0, 0, 11, 0, 7, 7, 10, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 2, 13, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0,
          5, 0, 0, 4, 19, 0, 10, 0, 0, 22, 0, 6, 18, 0, 9, 1, 0, 3, 0, 0, 17, 0, 26, 8, 0,
          0, 15, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 28, 0, 9, 0, 0, 0, 0, 1, 0, 15] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector4A10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 4) 4 10
        candidate28Rational118Piece00Selector4A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 5 a 00 table.
-/
def candidate28Rational118Piece00Selector5A00 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector5A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 5) 5 0
        candidate28Rational118Piece00Selector5A00 =
      true :=
  by decide +kernel

end Freely290
