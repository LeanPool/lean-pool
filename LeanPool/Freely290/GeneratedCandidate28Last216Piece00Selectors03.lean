/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 last 216 piece 00 selectors 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 03 table.
-/
def candidate28Last216Piece00Selector1A03 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 3
        candidate28Last216Piece00Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 04 table.
-/
def candidate28Last216Piece00Selector1A04 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 0, 0, 9, 0, 10, 13, 13, 9, 4, 18, 1, 12, 2, 5,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 6, 0, 0, 1, 0, 0, 15, 0, 0, 3, 0, 0, 2,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 17, 14, 10, 5, 2, 3, 9, 0, 1, 6, 0, 9, 0,
          0, 11, 4] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 4
        candidate28Last216Piece00Selector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 05 table.
-/
def candidate28Last216Piece00Selector1A05 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 4, 0, 3, 0, 0, 1, 2, 0, 6, 14, 5, 10, 13, 3, 16, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 23, 0, 0, 10, 0, 0, 5, 0, 0, 0, 0, 0, 9, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 5, 0, 12, 1, 18, 20, 3, 2, 0, 10, 13, 0, 6, 1,
          0, 12, 2] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 5
        candidate28Last216Piece00Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 last 216 piece 00 selector 1
a 06 table.
-/
def candidate28Last216Piece00Selector1A06 (b c : Fin 9) : Fin 26 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 26)).getD
    (9 * b.val + c.val) 0

theorem candidate28Last216Piece00Selector1A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 9 105
        candidate28Last216Piece00Changes (candidate28Last216Piece00Good 1) 1 6
        candidate28Last216Piece00Selector1A06 =
      true :=
  by decide +kernel

end Freely290
