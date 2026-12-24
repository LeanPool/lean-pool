/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 rational 118 piece 00 selectors 16

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 5 a 09 table.
-/
def candidate28Rational118Piece00Selector5A09 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector5A09_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 5) 5 9
        candidate28Rational118Piece00Selector5A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 5 a 10 table.
-/
def candidate28Rational118Piece00Selector5A10 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector5A10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 5) 5 10
        candidate28Rational118Piece00Selector5A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 6 a 00 table.
-/
def candidate28Rational118Piece00Selector6A00 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0, 0, 6,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 0, 0, 0, 1, 0, 0, 0, 0, 16, 14,
          0, 0, 0, 0, 0, 11, 27, 0, 0, 0, 0, 0, 0, 31, 5] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector6A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 6) 6 0
        candidate28Rational118Piece00Selector6A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 rational 118 piece 00
selector 6 a 01 table.
-/
def candidate28Rational118Piece00Selector6A01 (b c : Fin 11) : Fin 35 :=
  (#[0, 1, 29, 0, 0, 0, 0, 0, 0, 5, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 3, 0, 21, 0, 0, 0, 0, 0, 7, 9, 0, 0, 0,
          0, 2, 0, 0, 0, 0, 5, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 15, 1, 0, 0, 0, 0, 0, 24, 0, 3, 0, 0, 0, 0, 9, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate28Rational118Piece00Selector6A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 11 455
        candidate28Rational118Piece00Changes (candidate28Rational118Piece00Good 6) 6 1
        candidate28Rational118Piece00Selector6A01 =
      true :=
  by decide +kernel

end Freely290
