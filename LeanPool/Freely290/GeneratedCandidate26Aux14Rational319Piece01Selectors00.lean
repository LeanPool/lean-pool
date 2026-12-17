/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational319Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 319 piece 01 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 01
selector 0 a 00 table.
-/
def candidate26Aux14Rational319Piece01Selector0A00 (b c : Fin 3) : Fin 6 :=
  (#[0, 0, 0, 2, 3, 5, 2, 5, 3] : Array (Fin 6)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece01Selector0A00_checked :
    rationalPeriodicResidueBlockCheck ((3 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        17 candidate26Aux14Rational319Piece01Changes
        (candidate26Aux14Rational319Piece01Good 0) 0 0
        candidate26Aux14Rational319Piece01Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 01
selector 0 a 01 table.
-/
def candidate26Aux14Rational319Piece01Selector0A01 (b c : Fin 3) : Fin 6 :=
  (#[3, 2, 4, 0, 0, 0, 1, 1, 1] : Array (Fin 6)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece01Selector0A01_checked :
    rationalPeriodicResidueBlockCheck ((3 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        17 candidate26Aux14Rational319Piece01Changes
        (candidate26Aux14Rational319Piece01Good 0) 0 1
        candidate26Aux14Rational319Piece01Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 01
selector 0 a 02 table.
-/
def candidate26Aux14Rational319Piece01Selector0A02 (b c : Fin 3) : Fin 6 :=
  (#[3, 4, 2, 1, 1, 1, 0, 0, 0] : Array (Fin 6)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece01Selector0A02_checked :
    rationalPeriodicResidueBlockCheck ((3 : ℤ) • (regularDiagonalMatrix .threeSquares)) 3
        17 candidate26Aux14Rational319Piece01Changes
        (candidate26Aux14Rational319Piece01Good 0) 0 2
        candidate26Aux14Rational319Piece01Selector0A02 =
      true :=
  by decide +kernel

end Freely290
