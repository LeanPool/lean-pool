/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 rational 118 piece 00 selectors 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 1 a 05 table.
-/
def candidate28Rational118Piece00Selector1A05 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 30, 3, 14, 6, 1, 17, 0, 25, 0, 16, 2, 1, 34, 0, 0, 9, 15, 8, 0, 4, 0, 2, 6,
          0, 11, 10, 0, 0, 13, 0, 12, 0, 0, 17, 5, 0, 0, 6, 9, 0, 0, 3, 0, 1, 0, 0, 15,
          26, 18, 0, 13, 0, 20, 26, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 28, 2, 0, 0, 0, 0, 0, 0,
          3, 10, 10, 0, 2, 0, 16, 7, 20, 14, 0, 0, 0, 5, 0, 0, 25, 12, 0, 0, 0, 1, 0, 0,
          9, 0, 2, 8, 0, 0, 3, 0, 5, 6, 0, 0, 11, 2, 0, 20, 0, 0, 4, 7, 13, 12] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector1A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 1) 1 5
        candidate28Rational118Piece00Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 1 a 06 table.
-/
def candidate28Rational118Piece00Selector1A06 (b c : Fin 11) : Fin 35 :=
  (#[0, 13, 0, 23, 0, 1, 4, 11, 18, 0, 2, 0, 1, 0, 15, 21, 0, 0, 12, 3, 14, 2, 0, 0, 15,
          8, 0, 4, 7, 0, 1, 5, 0, 11, 0, 0, 16, 1, 0, 0, 7, 14, 0, 0, 1, 0, 10, 0, 4, 3,
          23, 0, 0, 6, 0, 5, 13, 6, 0, 0, 0, 0, 0, 0, 4, 2, 8, 13, 23, 0, 0, 0, 0, 0, 0,
          9, 2, 7, 0, 3, 0, 9, 5, 14, 17, 0, 11, 0, 14, 0, 0, 6, 8, 0, 0, 15, 24, 0, 0, 3,
          0, 1, 20, 0, 9, 8, 0, 0, 12, 0, 0, 4, 11, 7, 29, 0, 0, 5, 8, 1, 2] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector1A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 1) 1 6
        candidate28Rational118Piece00Selector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 1 a 07 table.
-/
def candidate28Rational118Piece00Selector1A07 (b c : Fin 11) : Fin 35 :=
  (#[4, 18, 6, 0, 13, 0, 0, 0, 0, 27, 7, 7, 24, 3, 0, 0, 0, 0, 0, 0, 12, 1, 5, 3, 0, 0, 0,
          10, 1, 0, 0, 0, 4, 0, 0, 0, 6, 4, 30, 10, 2, 5, 0, 28, 0, 0, 0, 0, 0, 5, 11, 0,
          0, 0, 0, 6, 0, 5, 0, 7, 1, 14, 2, 0, 3, 0, 14, 0, 12, 0, 6, 7, 0, 2, 0, 10, 0,
          0, 0, 0, 0, 0, 8, 7, 0, 0, 0, 0, 0, 6, 0, 24, 1, 17, 3, 2, 12, 0, 14, 0, 4, 0,
          0, 0, 3, 33, 0, 0, 0, 9, 8, 23, 10, 0, 0, 0, 0, 0, 0, 0, 19] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector1A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 1) 1 7
        candidate28Rational118Piece00Selector1A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 1 a 08 table.
-/
def candidate28Rational118Piece00Selector1A08 (b c : Fin 11) : Fin 35 :=
  (#[6, 1, 0, 0, 0, 4, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 14, 0, 12, 1,
          0, 0, 7, 6, 0, 10, 1, 0, 11, 26, 0, 3, 12, 0, 7, 4, 0, 0, 10, 0, 4, 2, 6, 19, 1,
          18, 0, 22, 0, 0, 0, 1, 2, 0, 0, 13, 4, 0, 0, 7, 0, 0, 10, 2, 0, 0, 13, 9, 0, 0,
          0, 3, 0, 9, 2, 26, 1, 0, 8, 0, 17, 3, 0, 1, 28, 0, 0, 5, 0, 15, 9, 0, 0, 8, 0,
          0, 2, 0, 0, 13, 16, 0, 3, 0, 0, 0, 0, 0, 1, 15, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector1A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 1) 1 8
        candidate28Rational118Piece00Selector1A08 =
      true :=
  by decide +kernel

end Freely290
