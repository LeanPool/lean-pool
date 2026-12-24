/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Rational631Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 27 rational 631 selectors 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 6 a 01
table.
-/
def candidate27Rational631Selector6A01 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 1, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector6A01_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 6) 6 1
        candidate27Rational631Selector6A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 6 a 02
table.
-/
def candidate27Rational631Selector6A02 (b c : Fin 7) : Fin 15 :=
  (#[1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector6A02_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 6) 6 2
        candidate27Rational631Selector6A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 6 a 03
table.
-/
def candidate27Rational631Selector6A03 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 0, 0, 0, 0, 12, 0, 0, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector6A03_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 6) 6 3
        candidate27Rational631Selector6A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 6 a 04
table.
-/
def candidate27Rational631Selector6A04 (b c : Fin 7) : Fin 15 :=
  (#[0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector6A04_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 6) 6 4
        candidate27Rational631Selector6A04 =
      true :=
  by decide +kernel

end Freely290
