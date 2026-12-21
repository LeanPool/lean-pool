/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational268Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 268 piece 02 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 268 piece 02
selector 6 a 00 table.
-/
def candidate26Aux14Rational268Piece02Selector6A00 (b c : Fin 9) : Fin 12 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 12)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational268Piece02Selector6A00_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 9 301
        candidate26Aux14Rational268Piece02Changes
        (candidate26Aux14Rational268Piece02Good 6) 6 0
        candidate26Aux14Rational268Piece02Selector6A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 268 piece 02
selector 6 a 01 table.
-/
def candidate26Aux14Rational268Piece02Selector6A01 (b c : Fin 9) : Fin 12 :=
  (#[0, 4, 0, 0, 7, 0, 0, 5, 0, 0, 0, 10, 0, 0, 10, 0, 0, 10, 0, 3, 0, 0, 8, 0, 0, 2, 0,
          0, 7, 0, 0, 5, 0, 0, 4, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 8, 0,
          0, 5, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 2, 0, 0, 3,
          0] :
        Array (Fin 12)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational268Piece02Selector6A01_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 9 301
        candidate26Aux14Rational268Piece02Changes
        (candidate26Aux14Rational268Piece02Good 6) 6 1
        candidate26Aux14Rational268Piece02Selector6A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 268 piece 02
selector 6 a 02 table.
-/
def candidate26Aux14Rational268Piece02Selector6A02 (b c : Fin 9) : Fin 12 :=
  (#[0, 0, 5, 0, 0, 4, 0, 0, 6, 0, 0, 3, 0, 0, 9, 0, 0, 2, 0, 11, 0, 0, 11, 0, 0, 11, 0,
          0, 0, 4, 0, 0, 6, 0, 0, 5, 0, 0, 2, 0, 0, 3, 0, 0, 9, 0, 1, 0, 0, 1, 0, 0, 1, 0,
          0, 0, 6, 0, 0, 5, 0, 0, 4, 0, 0, 9, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 12)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational268Piece02Selector6A02_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 9 301
        candidate26Aux14Rational268Piece02Changes
        (candidate26Aux14Rational268Piece02Good 6) 6 2
        candidate26Aux14Rational268Piece02Selector6A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 268 piece 02
selector 6 a 03 table.
-/
def candidate26Aux14Rational268Piece02Selector6A03 (b c : Fin 9) : Fin 12 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 12)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational268Piece02Selector6A03_checked :
    rationalPeriodicResidueBlockCheck (twoTwoThreeMatrix) 9 301
        candidate26Aux14Rational268Piece02Changes
        (candidate26Aux14Rational268Piece02Good 6) 6 3
        candidate26Aux14Rational268Piece02Selector6A03 =
      true :=
  by decide +kernel

end Freely290
