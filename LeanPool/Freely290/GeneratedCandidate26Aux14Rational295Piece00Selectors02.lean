/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational295Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 295 piece 00 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 0 a 08 table.
-/
def candidate26Aux14Rational295Piece00Selector0A08 (b c : Fin 9) : Fin 30 :=
  (#[0, 5, 19, 0, 1, 0, 0, 0, 3, 14, 3, 22, 5, 4, 1, 0, 15, 6, 4, 0, 20, 3, 0, 0, 1, 0, 0,
          0, 6, 0, 0, 0, 3, 0, 1, 11, 5, 4, 6, 0, 7, 7, 7, 3, 1, 1, 0, 0, 6, 0, 0, 4, 0,
          17, 0, 0, 3, 0, 5, 8, 0, 16, 0, 0, 2, 1, 2, 2, 2, 2, 2, 2, 13, 0, 0, 1, 0, 8, 3,
          0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector0A08_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 0) 0 8
        candidate26Aux14Rational295Piece00Selector0A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 4 a 00 table.
-/
def candidate26Aux14Rational295Piece00Selector4A00 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector4A00_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 4) 4 0
        candidate26Aux14Rational295Piece00Selector4A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 4 a 01 table.
-/
def candidate26Aux14Rational295Piece00Selector4A01 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 5, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 3, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector4A01_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 4) 4 1
        candidate26Aux14Rational295Piece00Selector4A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 4 a 02 table.
-/
def candidate26Aux14Rational295Piece00Selector4A02 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 7,
          0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector4A02_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 4) 4 2
        candidate26Aux14Rational295Piece00Selector4A02 =
      true :=
  by decide +kernel

end Freely290
