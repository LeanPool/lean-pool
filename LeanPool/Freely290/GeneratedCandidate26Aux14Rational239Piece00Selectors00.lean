/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational239Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 aux 14 rational 239 piece 00 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 239 piece 00
selector 0 a 00 table.
-/
def candidate26Aux14Rational239Piece00Selector0A00 (b c : Fin 2) : Fin 1 :=
  (#[0, 0, 0, 0] : Array (Fin 1)).getD (2 * b.val + c.val) 0

theorem candidate26Aux14Rational239Piece00Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoThreeNeighborElevenMatrix) 2 1881
        candidate26Aux14Rational239Piece00Changes
        (candidate26Aux14Rational239Piece00Good 0) 0 0
        candidate26Aux14Rational239Piece00Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 aux 14 rational 239 piece 00
selector 0 a 01 table.
-/
def candidate26Aux14Rational239Piece00Selector0A01 (b c : Fin 2) : Fin 1 :=
  (#[0, 0, 0, 0] : Array (Fin 1)).getD (2 * b.val + c.val) 0

theorem candidate26Aux14Rational239Piece00Selector0A01_checked :
    rationalPeriodicResidueBlockCheck (oneTwoThreeNeighborElevenMatrix) 2 1881
        candidate26Aux14Rational239Piece00Changes
        (candidate26Aux14Rational239Piece00Good 0) 0 1
        candidate26Aux14Rational239Piece00Selector0A01 =
      true :=
  by decide +kernel

end Freely290
