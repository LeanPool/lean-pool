/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 last 216 piece 00 selectors 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 02 table.
-/
def candidate28Last216Piece00Selector2A02 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 9, 0, 4, 5, 0, 0, 1, 1, 0, 0, 24, 0, 0, 22, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 15, 0, 0, 18, 0, 0, 0, 9, 3, 0, 5, 12, 0,
          15, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 2
        candidate28Last216Piece00Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 03 table.
-/
def candidate28Last216Piece00Selector2A03 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 3
        candidate28Last216Piece00Selector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 04 table.
-/
def candidate28Last216Piece00Selector2A04 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 0, 2, 10, 0, 13, 6, 0, 4, 1, 0, 2, 3, 0, 0, 5,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 14, 0, 0, 12, 0,
          0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 4
        candidate28Last216Piece00Selector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 2
a 05 table.
-/
def candidate28Last216Piece00Selector2A05 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 15, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 0, 0, 1, 0, 21, 5, 0, 9, 10, 0, 5, 3, 0, 17,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0, 0, 2,
          0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector2A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 2) 2 5
        candidate28Last216Piece00Selector2A05 =
      true :=
  by decide +kernel

end Freely290
