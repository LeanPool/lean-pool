/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt134CyclicUnitNormalizationCore
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 28 fullalt 134 cyclic unit selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 00 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A00 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 0
        candidate28Fullalt134CyclicUnitSelector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 01 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A01 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 1, 3, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 1
        candidate28Fullalt134CyclicUnitSelector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 02 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A02 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 2
        candidate28Fullalt134CyclicUnitSelector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 03 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A03 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 3
        candidate28Fullalt134CyclicUnitSelector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 04 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A04 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 4
        candidate28Fullalt134CyclicUnitSelector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 05 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A05 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0,
          0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A05_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 5
        candidate28Fullalt134CyclicUnitSelector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 0 a 06 table.
-/
def candidate28Fullalt134CyclicUnitSelector0A06 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0,
          0, 0, 0, 3, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector0A06_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood0 0 6
        candidate28Fullalt134CyclicUnitSelector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 1 a 00 table.
-/
def candidate28Fullalt134CyclicUnitSelector1A00 (b c : Fin 7) : Fin 17 :=
  (#[0, 0, 8, 1, 0, 9, 0, 5, 3, 0, 0, 0, 0, 0, 1, 0, 0, 7, 5, 0, 3, 0, 5, 1, 0, 3, 2, 7,
          0, 4, 3, 2, 1, 0, 6, 0, 2, 0, 6, 4, 0, 1, 4, 1, 0, 0, 0, 0, 2] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector1A00_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood1 1 0
        candidate28Fullalt134CyclicUnitSelector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 1 a 01 table.
-/
def candidate28Fullalt134CyclicUnitSelector1A01 (b c : Fin 7) : Fin 17 :=
  (#[0, 2, 0, 0, 0, 0, 3, 0, 4, 0, 6, 3, 5, 2, 0, 0, 3, 0, 0, 10, 0, 3, 0, 2, 0, 0, 10, 0,
          2, 0, 13, 0, 0, 3, 0, 0, 0, 16, 0, 0, 2, 0, 0, 3, 4, 2, 5, 0, 7] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector1A01_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood1 1 1
        candidate28Fullalt134CyclicUnitSelector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 134 cyclic unit
selector 1 a 02 table.
-/
def candidate28Fullalt134CyclicUnitSelector1A02 (b c : Fin 7) : Fin 17 :=
  (#[4, 6, 0, 0, 1, 0, 5, 0, 0, 12, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 9, 10, 0, 1, 5, 0, 2,
          8, 3, 0, 6, 0, 0, 13, 1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 14, 0] :
        Array (Fin 17)).getD
    (7 * b.val + c.val) 0

theorem candidate28Fullalt134CyclicUnitSelector1A02_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneTwo) 7 1530
        candidate28Fullalt134Piece00Changes candidate28Fullalt134CyclicUnitGood1 1 2
        candidate28Fullalt134CyclicUnitSelector1A02 =
      true :=
  by decide +kernel

end Freely290
