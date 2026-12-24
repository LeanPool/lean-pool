/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational294Core
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 26 aux 14 rational 294 piece 00 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 1 a 03 table.
-/
def candidate26Aux14Rational294Piece00Selector1A03 (b c : Fin 5) : Fin 6 :=
  (#[0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector1A03_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 1) 1 3
        candidate26Aux14Rational294Piece00Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 294 piece 00
selector 1 a 04 table.
-/
def candidate26Aux14Rational294Piece00Selector1A04 (b c : Fin 5) : Fin 6 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :
        Array (Fin 6)).getD
    (5 * b.val + c.val) 0

theorem candidate26Aux14Rational294Piece00Selector1A04_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .threeSquares) 5 17
        candidate26Aux14Rational294Piece00Changes
        (candidate26Aux14Rational294Piece00Good 1) 1 4
        candidate26Aux14Rational294Piece00Selector1A04 =
      true :=
  by decide +kernel

end Freely290
