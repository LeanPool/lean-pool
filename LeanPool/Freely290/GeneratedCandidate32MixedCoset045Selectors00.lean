/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32MixedCoset045Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 mixed coset 045 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 0 a
00 table.
-/
def candidate32MixedCoset045Selector0A00 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 0) 0 0
        candidate32MixedCoset045Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 0 a
01 table.
-/
def candidate32MixedCoset045Selector0A01 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 0) 0 1
        candidate32MixedCoset045Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 0 a
02 table.
-/
def candidate32MixedCoset045Selector0A02 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector0A02_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 0) 0 2
        candidate32MixedCoset045Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 0 a
03 table.
-/
def candidate32MixedCoset045Selector0A03 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector0A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 0) 0 3
        candidate32MixedCoset045Selector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 1 a
00 table.
-/
def candidate32MixedCoset045Selector1A00 (b c : Fin 4) : Fin 5 :=
  (#[0, 4, 0, 3, 0, 2, 0, 2, 0, 3, 0, 4, 0, 1, 0, 1] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 1) 1 0
        candidate32MixedCoset045Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 1 a
01 table.
-/
def candidate32MixedCoset045Selector1A01 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 4] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector1A01_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 1) 1 1
        candidate32MixedCoset045Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 1 a
02 table.
-/
def candidate32MixedCoset045Selector1A02 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector1A02_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 1) 1 2
        candidate32MixedCoset045Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 1 a
03 table.
-/
def candidate32MixedCoset045Selector1A03 (b c : Fin 4) : Fin 5 :=
  (#[0, 1, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 1) 1 3
        candidate32MixedCoset045Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 2 a
00 table.
-/
def candidate32MixedCoset045Selector2A00 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector2A00_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 2) 2 0
        candidate32MixedCoset045Selector2A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 2 a
01 table.
-/
def candidate32MixedCoset045Selector2A01 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector2A01_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 2) 2 1
        candidate32MixedCoset045Selector2A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 2 a
02 table.
-/
def candidate32MixedCoset045Selector2A02 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 2) 2 2
        candidate32MixedCoset045Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 045 selector 2 a
03 table.
-/
def candidate32MixedCoset045Selector2A03 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32MixedCoset045Selector2A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneTwoNeighborThreeMatrix) 4 42
        candidate32MixedCoset045Changes (candidate32MixedCoset045Good 2) 2 3
        candidate32MixedCoset045Selector2A03 =
      true :=
  by decide +kernel

end Freely290
