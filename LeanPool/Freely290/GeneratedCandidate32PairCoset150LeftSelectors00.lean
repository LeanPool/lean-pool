/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32PairCoset150Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 pair coset 150 left selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 00 table.
-/
def candidate32PairCoset150LeftSelector0A00 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 0
        candidate32PairCoset150LeftSelector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 01 table.
-/
def candidate32PairCoset150LeftSelector0A01 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A01_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 1
        candidate32PairCoset150LeftSelector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 02 table.
-/
def candidate32PairCoset150LeftSelector0A02 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 2, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 2
        candidate32PairCoset150LeftSelector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 03 table.
-/
def candidate32PairCoset150LeftSelector0A03 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A03_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 3
        candidate32PairCoset150LeftSelector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 04 table.
-/
def candidate32PairCoset150LeftSelector0A04 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A04_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 4
        candidate32PairCoset150LeftSelector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 05 table.
-/
def candidate32PairCoset150LeftSelector0A05 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A05_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 5
        candidate32PairCoset150LeftSelector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 06 table.
-/
def candidate32PairCoset150LeftSelector0A06 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 0, 1, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A06_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 6
        candidate32PairCoset150LeftSelector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
0 a 07 table.
-/
def candidate32PairCoset150LeftSelector0A07 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector0A07_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 0) 0 7
        candidate32PairCoset150LeftSelector0A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 00 table.
-/
def candidate32PairCoset150LeftSelector1A00 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A00_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 0
        candidate32PairCoset150LeftSelector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 01 table.
-/
def candidate32PairCoset150LeftSelector1A01 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0,
          2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 5, 0, 4, 0, 1, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A01_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 1
        candidate32PairCoset150LeftSelector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 02 table.
-/
def candidate32PairCoset150LeftSelector1A02 (b c : Fin 8) : Fin 11 :=
  (#[0, 9, 2, 7, 0, 8, 1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 7, 2, 8, 0, 10, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 1, 7, 0, 8, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 9, 0, 7, 1, 8,
          0, 10, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 2
        candidate32PairCoset150LeftSelector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 03 table.
-/
def candidate32PairCoset150LeftSelector1A03 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0,
          5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 5, 0, 2, 0, 1, 0, 4, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A03_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 3
        candidate32PairCoset150LeftSelector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 04 table.
-/
def candidate32PairCoset150LeftSelector1A04 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A04_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 4
        candidate32PairCoset150LeftSelector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 05 table.
-/
def candidate32PairCoset150LeftSelector1A05 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0,
          4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 4, 0, 1, 0, 2, 0, 5, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A05_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 5
        candidate32PairCoset150LeftSelector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 06 table.
-/
def candidate32PairCoset150LeftSelector1A06 (b c : Fin 8) : Fin 11 :=
  (#[0, 9, 1, 7, 0, 8, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 2, 9, 0, 7, 1, 8, 0, 10, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 2, 7, 0, 8, 1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 7, 2, 8,
          0, 10, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A06_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 6
        candidate32PairCoset150LeftSelector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 pair coset 150 left selector
1 a 07 table.
-/
def candidate32PairCoset150LeftSelector1A07 (b c : Fin 8) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 2, 0,
          1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 4, 0, 5, 0, 2, 0] :
        Array (Fin 11)).getD
    (8 * b.val + c.val) 0

theorem candidate32PairCoset150LeftSelector1A07_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 8 6
        candidate32PairCoset150LeftChanges (candidate32PairCoset150LeftGood 1) 1 7
        candidate32PairCoset150LeftSelector1A07 =
      true :=
  by decide +kernel

end Freely290
