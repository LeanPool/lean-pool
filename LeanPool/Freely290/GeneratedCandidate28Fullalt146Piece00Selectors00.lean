/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt146Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 28 fullalt 146 piece 00 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 28 fullalt 146 piece 00
selector 0 a 00 table.
-/
def candidate28Fullalt146Piece00Selector0A00 (b c : Fin 1) : Fin 1 :=
  (#[0] : Array (Fin 1)).getD (1 * b.val + c.val) 0

theorem candidate28Fullalt146Piece00Selector0A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 1 70 candidate28Fullalt146Piece00Changes
      (candidate28Fullalt146Piece00Good 0) 0 0 candidate28Fullalt146Piece00Selector0A00 = true := by
  decide +kernel

/-- The finite choice of a certified representation in the candidate 28 fullalt 146 piece 00
selector 1 a 00 table.
-/
def candidate28Fullalt146Piece00Selector1A00 (b c : Fin 1) : Fin 1 :=
  (#[0] : Array (Fin 1)).getD (1 * b.val + c.val) 0

theorem candidate28Fullalt146Piece00Selector1A00_checked :
    rationalPeriodicResidueBlockCheck (oneTwoSixMatrix) 1 70 candidate28Fullalt146Piece00Changes
      (candidate28Fullalt146Piece00Good 1) 1 0 candidate28Fullalt146Piece00Selector1A00 = true := by
  decide +kernel

end Freely290
