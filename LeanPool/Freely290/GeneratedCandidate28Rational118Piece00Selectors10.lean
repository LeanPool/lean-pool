/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 rational 118 piece 00 selectors 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 3 a 07 table.
-/
def candidate28Rational118Piece00Selector3A07 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 18, 0, 1, 0, 0, 4, 0, 23, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 8, 0, 0, 0,
          0, 0, 0, 0, 0, 15, 0, 21, 0, 0, 0, 14, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 9, 12, 1, 8, 0, 20, 0, 0, 0, 1, 0, 4, 5, 15, 7, 0, 8, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 1, 11, 0, 0, 0, 5, 11, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 7, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 17] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector3A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 3) 3 7
        candidate28Rational118Piece00Selector3A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 3 a 08 table.
-/
def candidate28Rational118Piece00Selector3A08 (b c : Fin 11) : Fin 35 :=
  (#[8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0,
          0, 6, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 9, 0, 0, 0, 25, 0, 0, 0, 2, 3, 0, 0, 0,
          4, 20, 0, 0, 11, 0, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0,
          0, 0, 2, 10, 0, 0, 0, 9, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 17, 0, 0,
          8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector3A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 3) 3 8
        candidate28Rational118Piece00Selector3A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 3 a 09 table.
-/
def candidate28Rational118Piece00Selector3A09 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 8, 0, 0, 0, 0, 6, 0, 0, 0, 0, 2, 0, 14, 0, 0, 1, 0, 13, 0, 0, 0, 2, 0, 7, 4,
          10, 8, 0, 13, 0, 0, 0, 0, 0, 18, 0, 0, 5, 0, 0, 0, 3, 17, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 7, 0, 0, 10, 14,
          0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 22, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 15, 9,
          3, 4, 0, 13, 0, 0, 0, 2, 0, 1, 0, 0, 11, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector3A09_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 3) 3 9
        candidate28Rational118Piece00Selector3A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 3 a 10 table.
-/
def candidate28Rational118Piece00Selector3A10 (b c : Fin 11) : Fin 35 :=
  (#[4, 0, 0, 18, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 5, 0, 0, 11, 0, 0, 0, 0, 0, 12, 0, 17,
          0, 0, 3, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 14, 6,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 30, 0,
          0, 10, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 7, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector3A10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 3) 3 10
        candidate28Rational118Piece00Selector3A10 =
      true :=
  by decide +kernel

end Freely290
