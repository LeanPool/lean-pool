/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Rational053Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 rational 053 piece 00 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 rational 053 piece 00
selector 1 a 01 table.
-/
def candidate26Rational053Piece00Selector1A01 (b c : Fin 7) : Fin 18 :=
  (#[1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 5, 8, 0, 3, 1, 7, 0, 0, 0, 0, 2, 0, 6, 7, 2, 3, 12, 14,
          0, 4, 11, 0, 9, 6, 15, 1, 11, 0, 0, 0, 0, 0, 1, 2, 0, 5, 4, 0, 6] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate26Rational053Piece00Selector1A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 7 7
        candidate26Rational053Piece00Changes (candidate26Rational053Piece00Good 1) 1 1
        candidate26Rational053Piece00Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 rational 053 piece 00
selector 1 a 02 table.
-/
def candidate26Rational053Piece00Selector1A02 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 1, 0, 0, 13, 0, 4, 5, 0, 0, 0, 0, 6, 2, 0, 1, 0, 0, 0, 0, 6, 0, 0, 4, 2, 0, 10,
          3, 2, 0, 8, 0, 0, 7, 0, 0, 1, 0, 0, 2, 0, 8, 5, 0, 0, 0, 0, 10] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate26Rational053Piece00Selector1A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 7 7
        candidate26Rational053Piece00Changes (candidate26Rational053Piece00Good 1) 1 2
        candidate26Rational053Piece00Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 rational 053 piece 00
selector 1 a 03 table.
-/
def candidate26Rational053Piece00Selector1A03 (b c : Fin 7) : Fin 18 :=
  (#[0, 3, 0, 13, 1, 0, 5, 0, 10, 9, 0, 1, 6, 5, 7, 2, 0, 9, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 3, 1, 0, 2, 0, 10, 3, 2, 0, 12, 5] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate26Rational053Piece00Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 7 7
        candidate26Rational053Piece00Changes (candidate26Rational053Piece00Good 1) 1 3
        candidate26Rational053Piece00Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 rational 053 piece 00
selector 1 a 04 table.
-/
def candidate26Rational053Piece00Selector1A04 (b c : Fin 7) : Fin 18 :=
  (#[6, 0, 0, 10, 5, 0, 1, 0, 13, 7, 10, 0, 2, 1, 0, 6, 0, 3, 5, 0, 1, 0, 0, 3, 0, 0, 6,
          0, 0, 0, 6, 0, 0, 7, 0, 2, 12, 0, 9, 5, 0, 1, 0, 13, 11, 6, 2, 0, 1] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate26Rational053Piece00Selector1A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 7 7
        candidate26Rational053Piece00Changes (candidate26Rational053Piece00Good 1) 1 4
        candidate26Rational053Piece00Selector1A04 =
      true :=
  by decide +kernel

end Freely290
