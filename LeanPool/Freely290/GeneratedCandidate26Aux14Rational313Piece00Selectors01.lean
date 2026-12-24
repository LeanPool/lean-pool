/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational313Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 313 piece 00 selectors 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 313 piece 00
selector 0 a 04 table.
-/
def candidate26Aux14Rational313Piece00Selector0A04 (b c : Fin 10) : Fin 10 :=
  (#[4, 0, 0, 0, 1, 4, 0, 0, 0, 1, 0, 3, 0, 0, 2, 0, 3, 0, 0, 2, 0, 0, 2, 3, 0, 0, 0, 2,
          3, 0, 2, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 1,
          4, 0, 0, 0, 1, 0, 3, 0, 0, 2, 0, 3, 0, 0, 2, 0, 0, 2, 3, 0, 0, 0, 2, 3, 0, 2, 0,
          0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] :
        Array (Fin 10)).getD
    (10 * b.val + c.val) 0

theorem candidate26Aux14Rational313Piece00Selector0A04_checked :
    rationalPeriodicResidueBlockCheck (oneTwoEightMatrix) 10 18
        candidate26Aux14Rational313Piece00Changes
        (candidate26Aux14Rational313Piece00Good 0) 0 4
        candidate26Aux14Rational313Piece00Selector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 313 piece 00
selector 0 a 05 table.
-/
def candidate26Aux14Rational313Piece00Selector0A05 (b c : Fin 10) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (10 * b.val + c.val) 0

theorem candidate26Aux14Rational313Piece00Selector0A05_checked :
    rationalPeriodicResidueBlockCheck (oneTwoEightMatrix) 10 18
        candidate26Aux14Rational313Piece00Changes
        (candidate26Aux14Rational313Piece00Good 0) 0 5
        candidate26Aux14Rational313Piece00Selector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 313 piece 00
selector 0 a 06 table.
-/
def candidate26Aux14Rational313Piece00Selector0A06 (b c : Fin 10) : Fin 10 :=
  (#[4, 1, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 2, 0, 1,
          0, 0, 0, 0, 3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 0, 3, 0, 2, 0, 0, 3, 4, 1, 0, 0, 0,
          4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0,
          3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 0, 3, 0, 2, 0, 0, 3] :
        Array (Fin 10)).getD
    (10 * b.val + c.val) 0

theorem candidate26Aux14Rational313Piece00Selector0A06_checked :
    rationalPeriodicResidueBlockCheck (oneTwoEightMatrix) 10 18
        candidate26Aux14Rational313Piece00Changes
        (candidate26Aux14Rational313Piece00Good 0) 0 6
        candidate26Aux14Rational313Piece00Selector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 313 piece 00
selector 0 a 07 table.
-/
def candidate26Aux14Rational313Piece00Selector0A07 (b c : Fin 10) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (10 * b.val + c.val) 0

theorem candidate26Aux14Rational313Piece00Selector0A07_checked :
    rationalPeriodicResidueBlockCheck (oneTwoEightMatrix) 10 18
        candidate26Aux14Rational313Piece00Changes
        (candidate26Aux14Rational313Piece00Good 0) 0 7
        candidate26Aux14Rational313Piece00Selector0A07 =
      true :=
  by decide +kernel

end Freely290
