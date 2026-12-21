/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32NaturalMixedCoset106Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 natural mixed coset 106 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 00 table.
-/
def candidate32NaturalMixedCoset106Selector0A00 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 0
        candidate32NaturalMixedCoset106Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 01 table.
-/
def candidate32NaturalMixedCoset106Selector0A01 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 1
        candidate32NaturalMixedCoset106Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 02 table.
-/
def candidate32NaturalMixedCoset106Selector0A02 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A02_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 2
        candidate32NaturalMixedCoset106Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 03 table.
-/
def candidate32NaturalMixedCoset106Selector0A03 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A03_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 3
        candidate32NaturalMixedCoset106Selector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 04 table.
-/
def candidate32NaturalMixedCoset106Selector0A04 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A04_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 4
        candidate32NaturalMixedCoset106Selector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 05 table.
-/
def candidate32NaturalMixedCoset106Selector0A05 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A05_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 5
        candidate32NaturalMixedCoset106Selector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 06 table.
-/
def candidate32NaturalMixedCoset106Selector0A06 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A06_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 6
        candidate32NaturalMixedCoset106Selector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 0 a 07 table.
-/
def candidate32NaturalMixedCoset106Selector0A07 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector0A07_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 0) 0 7
        candidate32NaturalMixedCoset106Selector0A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 00 table.
-/
def candidate32NaturalMixedCoset106Selector1A00 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 0
        candidate32NaturalMixedCoset106Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 01 table.
-/
def candidate32NaturalMixedCoset106Selector1A01 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A01_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 1
        candidate32NaturalMixedCoset106Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 02 table.
-/
def candidate32NaturalMixedCoset106Selector1A02 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A02_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 2
        candidate32NaturalMixedCoset106Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 03 table.
-/
def candidate32NaturalMixedCoset106Selector1A03 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 3
        candidate32NaturalMixedCoset106Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 04 table.
-/
def candidate32NaturalMixedCoset106Selector1A04 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A04_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 4
        candidate32NaturalMixedCoset106Selector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 05 table.
-/
def candidate32NaturalMixedCoset106Selector1A05 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A05_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 5
        candidate32NaturalMixedCoset106Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 06 table.
-/
def candidate32NaturalMixedCoset106Selector1A06 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A06_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 6
        candidate32NaturalMixedCoset106Selector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 1 a 07 table.
-/
def candidate32NaturalMixedCoset106Selector1A07 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector1A07_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 1) 1 7
        candidate32NaturalMixedCoset106Selector1A07 =
      true :=
  by decide +kernel

end Freely290
