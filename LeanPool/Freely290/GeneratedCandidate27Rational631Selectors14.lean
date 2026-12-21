/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27Rational631Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 27 rational 631 selectors 14

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 12 a
00 table.
-/
def candidate27Rational631Selector12A00 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector12A00_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 12) 12 0
        candidate27Rational631Selector12A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 12 a
01 table.
-/
def candidate27Rational631Selector12A01 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 14, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector12A01_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 12) 12 1
        candidate27Rational631Selector12A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 12 a
02 table.
-/
def candidate27Rational631Selector12A02 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0,
          0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector12A02_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 12) 12 2
        candidate27Rational631Selector12A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 27 rational 631 selector 12 a
03 table.
-/
def candidate27Rational631Selector12A03 (b c : Fin 7) : Fin 15 :=
  (#[2, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate27Rational631Selector12A03_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 7 105
        candidate27Rational631Changes (candidate27Rational631Good 12) 12 3
        candidate27Rational631Selector12A03 =
      true :=
  by decide +kernel

end Freely290
