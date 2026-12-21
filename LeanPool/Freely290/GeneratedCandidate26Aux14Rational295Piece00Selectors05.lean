/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational295Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 295 piece 00 selectors 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 02 table.
-/
def candidate26Aux14Rational295Piece00Selector8A02 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0,
          0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A02_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 2
        candidate26Aux14Rational295Piece00Selector8A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 03 table.
-/
def candidate26Aux14Rational295Piece00Selector8A03 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 3
        candidate26Aux14Rational295Piece00Selector8A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 04 table.
-/
def candidate26Aux14Rational295Piece00Selector8A04 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A04_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 4
        candidate26Aux14Rational295Piece00Selector8A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 295 piece 00
selector 8 a 05 table.
-/
def candidate26Aux14Rational295Piece00Selector8A05 (b c : Fin 9) : Fin 30 :=
  (#[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0,
          0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
          0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0] :
        Array (Fin 30)).getD
    (9 * b.val + c.val) 0

theorem candidate26Aux14Rational295Piece00Selector8A05_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate26Aux14Rational295Piece00Changes
        (candidate26Aux14Rational295Piece00Good 8) 8 5
        candidate26Aux14Rational295Piece00Selector8A05 =
      true :=
  by decide +kernel

end Freely290
