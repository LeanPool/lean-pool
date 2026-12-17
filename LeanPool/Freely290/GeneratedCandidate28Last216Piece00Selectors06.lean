/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 last 216 piece 00 selectors 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 06 table.
-/
def candidate28Last216Piece00Selector2A06 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 6
        candidate28Last216Piece00Selector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 07 table.
-/
def candidate28Last216Piece00Selector2A07 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 12, 0, 15, 16, 0, 14, 6, 10, 0, 0, 20, 0, 0, 12, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 5, 0, 0, 0, 2, 3, 0, 0, 9, 0,
          4, 1] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A07_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 7
        candidate28Last216Piece00Selector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 08 table.
-/
def candidate28Last216Piece00Selector2A08 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 5, 10, 0, 13, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 2, 0, 0, 18, 0, 0, 1, 0, 0, 2, 0, 0, 14, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 11, 0, 4, 9, 0, 0, 0, 0, 0, 0, 0,
          0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 8
        candidate28Last216Piece00Selector2A08 =
      true :=
  by decide +kernel

end Freely290
