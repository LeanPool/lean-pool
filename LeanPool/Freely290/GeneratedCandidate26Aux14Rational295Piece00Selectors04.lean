/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational295Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 295 piece 00 selectors 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 4 a 07 table.
-/
def candidate26Aux14Rational295Piece00Selector4A07 (b c : Fin 9) : Fin 30 :=
  (#[2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
          0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
          0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector4A07_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 4) 4 7
        candidate26Aux14Rational295Piece00Selector4A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 4 a 08 table.
-/
def candidate26Aux14Rational295Piece00Selector4A08 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
          0, 0, 4, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector4A08_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 4) 4 8
        candidate26Aux14Rational295Piece00Selector4A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 00 table.
-/
def candidate26Aux14Rational295Piece00Selector8A00 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A00_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 0
        candidate26Aux14Rational295Piece00Selector8A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 01 table.
-/
def candidate26Aux14Rational295Piece00Selector8A01 (b c : Fin 9) : Fin 30 :=
  (#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A01_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 1
        candidate26Aux14Rational295Piece00Selector8A01 =
      true :=
  by decide +kernel

end Freely290
