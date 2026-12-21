/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32NaturalMixedCoset106Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 natural mixed coset 106 selectors 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 00 table.
-/
def candidate32NaturalMixedCoset106Selector2A00 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A00_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 0
        candidate32NaturalMixedCoset106Selector2A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 01 table.
-/
def candidate32NaturalMixedCoset106Selector2A01 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A01_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 1
        candidate32NaturalMixedCoset106Selector2A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 02 table.
-/
def candidate32NaturalMixedCoset106Selector2A02 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 2
        candidate32NaturalMixedCoset106Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 03 table.
-/
def candidate32NaturalMixedCoset106Selector2A03 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A03_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 3
        candidate32NaturalMixedCoset106Selector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 04 table.
-/
def candidate32NaturalMixedCoset106Selector2A04 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A04_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 4
        candidate32NaturalMixedCoset106Selector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 05 table.
-/
def candidate32NaturalMixedCoset106Selector2A05 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A05_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 5
        candidate32NaturalMixedCoset106Selector2A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 06 table.
-/
def candidate32NaturalMixedCoset106Selector2A06 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A06_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 6
        candidate32NaturalMixedCoset106Selector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 2 a 07 table.
-/
def candidate32NaturalMixedCoset106Selector2A07 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector2A07_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 2) 2 7
        candidate32NaturalMixedCoset106Selector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 00 table.
-/
def candidate32NaturalMixedCoset106Selector3A00 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A00_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 0
        candidate32NaturalMixedCoset106Selector3A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 01 table.
-/
def candidate32NaturalMixedCoset106Selector3A01 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A01_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 1
        candidate32NaturalMixedCoset106Selector3A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 02 table.
-/
def candidate32NaturalMixedCoset106Selector3A02 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A02_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 2
        candidate32NaturalMixedCoset106Selector3A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 03 table.
-/
def candidate32NaturalMixedCoset106Selector3A03 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A03_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 3
        candidate32NaturalMixedCoset106Selector3A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 04 table.
-/
def candidate32NaturalMixedCoset106Selector3A04 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A04_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 4
        candidate32NaturalMixedCoset106Selector3A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 05 table.
-/
def candidate32NaturalMixedCoset106Selector3A05 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A05_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 5
        candidate32NaturalMixedCoset106Selector3A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 06 table.
-/
def candidate32NaturalMixedCoset106Selector3A06 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A06_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 6
        candidate32NaturalMixedCoset106Selector3A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 natural mixed coset 106
selector 3 a 07 table.
-/
def candidate32NaturalMixedCoset106Selector3A07 (b c : Fin 8) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 2, 0] :
        Array (Fin 3)).getD
    (8 * b.val + c.val) 0

theorem candidate32NaturalMixedCoset106Selector3A07_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneOneTwoCrossMatrix))) 8 78
        candidate32NaturalMixedCoset106Changes (candidate32NaturalMixedCoset106Good 3) 3 7
        candidate32NaturalMixedCoset106Selector3A07 =
      true :=
  by decide +kernel

end Freely290
