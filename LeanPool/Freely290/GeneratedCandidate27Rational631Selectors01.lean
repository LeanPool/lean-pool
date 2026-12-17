/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Rational631Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 27 rational 631 selectors 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 0 a 04
table.
-/
def candidate27Rational631Selector0A04 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 9, 6, 0, 0, 0, 0, 0, 6, 9, 0, 0, 0, 0, 1, 0, 0, 9,
          1, 0, 2, 0, 0, 0, 0, 2, 0, 10, 10, 1, 10, 10, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector0A04_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 0) 0 4
        candidate27Rational631Selector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 0 a 05
table.
-/
def candidate27Rational631Selector0A05 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 2, 0, 6, 0, 0, 2, 10, 10, 0, 10, 1, 10, 0, 0, 1, 0, 9, 0, 0, 0, 6, 0, 0, 0, 9,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 9, 0, 0, 0, 6, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector0A05_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 0) 0 5
        candidate27Rational631Selector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 0 a 06
table.
-/
def candidate27Rational631Selector0A06 (b c : Fin 7) : Fin 15 :=
  (#[0, 2, 6, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 6,
          2, 10, 10, 10, 10, 0, 1, 0, 0, 0, 0, 6, 0, 9, 1, 0, 0, 2, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector0A06_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 0) 0 6
        candidate27Rational631Selector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 1 a 00
table.
-/
def candidate27Rational631Selector1A00 (b c : Fin 7) : Fin 15 :=
  (#[6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 5, 11, 0, 1, 0, 0, 3, 3, 0, 0, 0, 4, 0, 0, 0, 0, 11,
          0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 5, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 1) 1 0
        candidate27Rational631Selector1A00 =
      true :=
  by decide +kernel

end Freely290
