/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 rational 118 piece 00 selectors 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 2 a 02 table.
-/
def candidate28Rational118Piece00Selector2A02 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 7, 0, 13, 2, 0, 1, 0, 0, 0, 0, 0, 8, 1, 13, 2, 5, 21, 0, 0, 0, 0, 21, 6, 0,
          0, 0, 0, 17, 23, 0, 14, 0, 9, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 11, 0, 4, 0, 0, 7,
          3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
          0, 1, 25, 8, 0, 0, 15, 0, 12, 0, 7, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 18, 3,
          0, 0, 0, 0, 8, 6, 0, 0, 0, 0, 24, 15, 13, 2, 12, 27, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 2) 2 2
        candidate28Rational118Piece00Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 2 a 03 table.
-/
def candidate28Rational118Piece00Selector2A03 (b c : Fin 11) : Fin 35 :=
  (#[4, 0, 18, 0, 6, 0, 0, 27, 13, 7, 0, 14, 0, 0, 2, 12, 0, 0, 10, 6, 0, 7, 7, 0, 24, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 8, 5, 0, 3, 0, 0, 0, 0, 0, 0,
          4, 0, 0, 3, 6, 0, 0, 12, 24, 0, 0, 14, 17, 0, 10, 0, 0, 0, 5, 6, 0, 0, 28, 30,
          0, 0, 4, 0, 0, 0, 0, 0, 0, 9, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 0, 23, 0,
          0, 0, 0, 0, 0, 19, 0, 6, 14, 0, 2, 5, 0, 0, 3, 7, 0, 1] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector2A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 2) 2 3
        candidate28Rational118Piece00Selector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 2 a 04 table.
-/
def candidate28Rational118Piece00Selector2A04 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 5, 1, 4, 0, 8, 29, 0, 0, 0, 10, 0, 0, 0, 7, 6, 21, 0, 0, 3, 2, 0, 0, 26, 4,
          0, 0, 1, 5, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 4, 0, 2, 27, 0, 4, 8, 0, 0, 3, 7,
          0, 1, 0, 0, 9, 16, 0, 0, 0, 0, 4, 7, 0, 0, 0, 1, 11, 0, 0, 0, 0, 8, 15, 0, 2,
          20, 0, 0, 3, 0, 0, 4, 6, 0, 8, 2, 0, 11, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 8, 9,
          0, 0, 11, 12, 5, 0, 0, 3, 0, 0, 24, 8, 5, 23, 0, 0, 9] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector2A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 2) 2 4
        candidate28Rational118Piece00Selector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 2 a 05 table.
-/
def candidate28Rational118Piece00Selector2A05 (b c : Fin 11) : Fin 35 :=
  (#[6, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 13, 0, 9, 10, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0,
          0, 0, 0, 0, 5, 0, 1, 3, 0, 0, 8, 9, 0, 0, 17, 26, 0, 0, 14, 7, 0, 0, 0, 0, 1,
          10, 0, 0, 5, 0, 0, 1, 15, 28, 9, 0, 0, 0, 0, 12, 0, 0, 11, 7, 26, 4, 0, 0, 3, 0,
          0, 8, 13, 0, 0, 0, 0, 2, 3, 0, 0, 19, 10, 0, 0, 18, 4, 0, 0, 22, 6, 0, 15, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 13, 0, 4, 1, 0, 2, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector2A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 2) 2 5
        candidate28Rational118Piece00Selector2A05 =
      true :=
  by decide +kernel

end Freely290
