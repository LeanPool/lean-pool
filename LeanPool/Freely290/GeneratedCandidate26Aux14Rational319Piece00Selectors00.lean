/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational319Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 319 piece 00 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 0 a 00 table.
-/
def candidate26Aux14Rational319Piece00Selector0A00 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 2, 0, 1, 2, 1, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 0) 0 0
        candidate26Aux14Rational319Piece00Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 0 a 01 table.
-/
def candidate26Aux14Rational319Piece00Selector0A01 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 0) 0 1
        candidate26Aux14Rational319Piece00Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 0 a 02 table.
-/
def candidate26Aux14Rational319Piece00Selector0A02 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector0A02_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 0) 0 2
        candidate26Aux14Rational319Piece00Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 2 a 00 table.
-/
def candidate26Aux14Rational319Piece00Selector2A00 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 2, 0, 1, 2, 1, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector2A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 2) 2 0
        candidate26Aux14Rational319Piece00Selector2A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 2 a 01 table.
-/
def candidate26Aux14Rational319Piece00Selector2A01 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector2A01_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 2) 2 1
        candidate26Aux14Rational319Piece00Selector2A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 319 piece 00
selector 2 a 02 table.
-/
def candidate26Aux14Rational319Piece00Selector2A02 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Aux14Rational319Piece00Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 3 17
        candidate26Aux14Rational319Piece00Changes
        (candidate26Aux14Rational319Piece00Good 2) 2 2
        candidate26Aux14Rational319Piece00Selector2A02 =
      true :=
  by decide +kernel

end Freely290
