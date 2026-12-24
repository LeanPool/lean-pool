/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 last 216 piece 00 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 0
a 08 table.
-/
def candidate28Last216Piece00Selector0A08 (b c : Fin 9) : Fin 26 :=
  (#[3, 9, 4, 8, 5, 1, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
          5, 0, 8, 6, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
          6, 1, 3, 9, 0, 8, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector0A08_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 0) 0 8
        candidate28Last216Piece00Selector0A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 00 table.
-/
def candidate28Last216Piece00Selector1A00 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 0
        candidate28Last216Piece00Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 01 table.
-/
def candidate28Last216Piece00Selector1A01 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 13, 22, 3, 5, 24, 16, 9, 2, 0, 0, 13, 0, 0, 3, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 9, 0, 12, 15, 0, 9, 4, 0, 1, 10, 0, 5,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 1, 0, 0, 2, 11, 0, 18, 5, 4, 15,
          1, 10] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 1
        candidate28Last216Piece00Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 02 table.
-/
def candidate28Last216Piece00Selector1A02 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 23, 0, 0, 10, 0, 0, 0, 16, 2, 0, 6, 1, 0, 10,
          13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 3, 2, 12, 9, 0, 14, 1, 6, 0, 6, 2, 3, 16, 17,
          19, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 5, 4, 0, 3, 0, 3, 0, 0, 0, 0,
          0, 9, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 2
        candidate28Last216Piece00Selector1A02 =
      true :=
  by decide +kernel

end Freely290
