/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Fullalt192Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 fullalt 192 piece 00 selectors 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 fullalt 192 piece 00
selector 4 a 04 table.
-/
def candidate26Fullalt192Piece00Selector4A04 (b c : Fin 11) : Fin 35 :=
  (#[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 2, 0, 0, 1, 0, 0,
          0, 0, 0, 0, 0, 14, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0,
          0, 8, 0, 0, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 3, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate26Fullalt192Piece00Selector4A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 182
        candidate26Fullalt192Piece00Changes (candidate26Fullalt192Piece00Good 4) 4 4
        candidate26Fullalt192Piece00Selector4A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 192 piece 00
selector 4 a 05 table.
-/
def candidate26Fullalt192Piece00Selector4A05 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 3, 15, 0, 0, 0, 0, 23, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0,
          0, 7, 0, 0, 0, 0, 0, 0, 15, 0, 6, 12, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 3, 0, 8, 0, 0, 0, 0, 0, 0, 9, 0, 0, 11,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate26Fullalt192Piece00Selector4A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 182
        candidate26Fullalt192Piece00Changes (candidate26Fullalt192Piece00Good 4) 4 5
        candidate26Fullalt192Piece00Selector4A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 192 piece 00
selector 4 a 06 table.
-/
def candidate26Fullalt192Piece00Selector4A06 (b c : Fin 11) : Fin 35 :=
  (#[0, 0, 4, 9, 0, 0, 0, 0, 32, 22, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 7, 0,
          0, 1, 0, 0, 0, 0, 0, 0, 9, 0, 8, 4, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 10, 0, 6, 0, 0, 0, 0, 0, 0, 11, 0, 0, 23,
          0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 2] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate26Fullalt192Piece00Selector4A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 182
        candidate26Fullalt192Piece00Changes (candidate26Fullalt192Piece00Good 4) 4 6
        candidate26Fullalt192Piece00Selector4A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 192 piece 00
selector 4 a 07 table.
-/
def candidate26Fullalt192Piece00Selector4A07 (b c : Fin 11) : Fin 35 :=
  (#[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 9, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 14, 0, 0, 2, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 12, 0, 0, 0, 12, 0, 0,
          0, 6, 0, 0, 3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0] :
        Array (Fin 35)).getD
    (11 * b.val + c.val) 0

theorem candidate26Fullalt192Piece00Selector4A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoThree) 11 182
        candidate26Fullalt192Piece00Changes (candidate26Fullalt192Piece00Good 4) 4 7
        candidate26Fullalt192Piece00Selector4A07 =
      true :=
  by decide +kernel

end Freely290
