/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Fullalt121Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 26 fullalt 121 piece 00 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 26 fullalt 121 piece 00
selector 2 a 02 table.
-/
def candidate26Fullalt121Piece00Selector2A02 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Fullalt121Piece00Selector2A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 3 22
        candidate26Fullalt121Piece00Changes (candidate26Fullalt121Piece00Good 2) 2 2
        candidate26Fullalt121Piece00Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 121 piece 00
selector 3 a 00 table.
-/
def candidate26Fullalt121Piece00Selector3A00 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Fullalt121Piece00Selector3A00_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 3 22
        candidate26Fullalt121Piece00Changes (candidate26Fullalt121Piece00Good 3) 3 0
        candidate26Fullalt121Piece00Selector3A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 121 piece 00
selector 3 a 01 table.
-/
def candidate26Fullalt121Piece00Selector3A01 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 1, 0, 1, 2, 2, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Fullalt121Piece00Selector3A01_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 3 22
        candidate26Fullalt121Piece00Changes (candidate26Fullalt121Piece00Good 3) 3 1
        candidate26Fullalt121Piece00Selector3A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 26 fullalt 121 piece 00
selector 3 a 02 table.
-/
def candidate26Fullalt121Piece00Selector3A02 (b c : Fin 3) : Fin 3 :=
  (#[0, 0, 0, 2, 0, 2, 1, 1, 0] : Array (Fin 3)).getD (3 * b.val + c.val) 0

theorem candidate26Fullalt121Piece00Selector3A02_checked :
    rationalPeriodicResidueBlockCheck (oneThreeFiveCrossMatrix) 3 22
        candidate26Fullalt121Piece00Changes (candidate26Fullalt121Piece00Good 3) 3 2
        candidate26Fullalt121Piece00Selector3A02 =
      true :=
  by decide +kernel

end Freely290
