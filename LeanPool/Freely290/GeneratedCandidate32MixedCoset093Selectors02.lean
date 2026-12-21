/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32MixedCoset093Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 mixed coset 093 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 4 a
04 table.
-/
def candidate32MixedCoset093Selector4A04 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector4A04_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 4) 4 4
        candidate32MixedCoset093Selector4A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 4 a
05 table.
-/
def candidate32MixedCoset093Selector4A05 (b c : Fin 7) : Fin 18 :=
  (#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0,
          0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector4A05_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 4) 4 5
        candidate32MixedCoset093Selector4A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 4 a
06 table.
-/
def candidate32MixedCoset093Selector4A06 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 1, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 7, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 5, 6, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector4A06_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 4) 4 6
        candidate32MixedCoset093Selector4A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
00 table.
-/
def candidate32MixedCoset093Selector5A00 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A00_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 0
        candidate32MixedCoset093Selector5A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
01 table.
-/
def candidate32MixedCoset093Selector5A01 (b c : Fin 7) : Fin 18 :=
  (#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A01_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 1
        candidate32MixedCoset093Selector5A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
02 table.
-/
def candidate32MixedCoset093Selector5A02 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 2
        candidate32MixedCoset093Selector5A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
03 table.
-/
def candidate32MixedCoset093Selector5A03 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 6, 0, 0, 0, 3, 0, 0, 0,
          1, 0, 0, 0, 6, 0, 0, 0, 10, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A03_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 3
        candidate32MixedCoset093Selector5A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
04 table.
-/
def candidate32MixedCoset093Selector5A04 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A04_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 4
        candidate32MixedCoset093Selector5A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
05 table.
-/
def candidate32MixedCoset093Selector5A05 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A05_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 5
        candidate32MixedCoset093Selector5A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 5 a
06 table.
-/
def candidate32MixedCoset093Selector5A06 (b c : Fin 7) : Fin 18 :=
  (#[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector5A06_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 5) 5 6
        candidate32MixedCoset093Selector5A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
00 table.
-/
def candidate32MixedCoset093Selector6A00 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A00_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 0
        candidate32MixedCoset093Selector6A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
01 table.
-/
def candidate32MixedCoset093Selector6A01 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A01_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 1
        candidate32MixedCoset093Selector6A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
02 table.
-/
def candidate32MixedCoset093Selector6A02 (b c : Fin 7) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2,
          0, 8, 0, 8, 0, 0, 0, 3, 0, 0, 0, 0, 7, 0, 0, 0, 6, 0, 5, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 2
        candidate32MixedCoset093Selector6A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
03 table.
-/
def candidate32MixedCoset093Selector6A03 (b c : Fin 7) : Fin 18 :=
  (#[5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A03_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 3
        candidate32MixedCoset093Selector6A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
04 table.
-/
def candidate32MixedCoset093Selector6A04 (b c : Fin 7) : Fin 18 :=
  (#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 4, 0, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A04_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 4
        candidate32MixedCoset093Selector6A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 mixed coset 093 selector 6 a
05 table.
-/
def candidate32MixedCoset093Selector6A05 (b c : Fin 7) : Fin 18 :=
  (#[0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2,
          0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 10, 0, 0] :
        Array (Fin 18)).getD
    (7 * b.val + c.val) 0

theorem candidate32MixedCoset093Selector6A05_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 7 6
        candidate32MixedCoset093Changes (candidate32MixedCoset093Good 6) 6 5
        candidate32MixedCoset093Selector6A05 =
      true :=
  by decide +kernel

end Freely290
