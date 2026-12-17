/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational326Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 326 piece 00 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 1 a 00 table.
-/
def candidate26Aux14Rational326Piece00Selector1A00 (b c : Fin 3) : Fin 12 :=
  (#[0, 0, 0, 0, 2, 10, 0, 11, 9] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector1A00_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 1) 1 0
        candidate26Aux14Rational326Piece00Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 1 a 01 table.
-/
def candidate26Aux14Rational326Piece00Selector1A01 (b c : Fin 3) : Fin 12 :=
  (#[0, 0, 4, 1, 0, 0, 7, 0, 0] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector1A01_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 1) 1 1
        candidate26Aux14Rational326Piece00Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 1 a 02 table.
-/
def candidate26Aux14Rational326Piece00Selector1A02 (b c : Fin 3) : Fin 12 :=
  (#[0, 5, 3, 8, 0, 0, 6, 0, 0] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector1A02_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 1) 1 2
        candidate26Aux14Rational326Piece00Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 3 a 00 table.
-/
def candidate26Aux14Rational326Piece00Selector3A00 (b c : Fin 3) : Fin 12 :=
  (#[0, 1, 1, 0, 0, 0, 0, 0, 0] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector3A00_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 3) 3 0
        candidate26Aux14Rational326Piece00Selector3A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 3 a 01 table.
-/
def candidate26Aux14Rational326Piece00Selector3A01 (b c : Fin 3) : Fin 12 :=
  (#[2, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector3A01_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 3) 3 1
        candidate26Aux14Rational326Piece00Selector3A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 326 piece 00
selector 3 a 02 table.
-/
def candidate26Aux14Rational326Piece00Selector3A02 (b c : Fin 3) : Fin 12 :=
  (#[2, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 12)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational326Piece00Selector3A02_checked :
    rationalPeriodicResidueBlockCheck ((2 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        26 candidate26Aux14Rational326Piece00Changes
        (candidate26Aux14Rational326Piece00Good 3) 3 2
        candidate26Aux14Rational326Piece00Selector3A02 =
      true :=
  by decide +kernel

end Freely290
