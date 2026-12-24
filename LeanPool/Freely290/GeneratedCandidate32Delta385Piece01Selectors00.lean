/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 delta 385 piece 01 selectors 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 01 selector
0 a 00 table.
-/
def candidate32Delta385Piece01Selector0A00 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32Delta385Piece01Selector0A00_checked :
    rationalPeriodicResidueBlockCheck oneTwoFiveNeighborEighteenMatrix 4 165
        candidate32Delta385Piece01Changes (candidate32Delta385Piece01Good 0) 0 0
        candidate32Delta385Piece01Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 01 selector
0 a 01 table.
-/
def candidate32Delta385Piece01Selector0A01 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32Delta385Piece01Selector0A01_checked :
    rationalPeriodicResidueBlockCheck oneTwoFiveNeighborEighteenMatrix 4 165
        candidate32Delta385Piece01Changes (candidate32Delta385Piece01Good 0) 0 1
        candidate32Delta385Piece01Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 01 selector
0 a 02 table.
-/
def candidate32Delta385Piece01Selector0A02 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32Delta385Piece01Selector0A02_checked :
    rationalPeriodicResidueBlockCheck oneTwoFiveNeighborEighteenMatrix 4 165
        candidate32Delta385Piece01Changes (candidate32Delta385Piece01Good 0) 0 2
        candidate32Delta385Piece01Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 01 selector
0 a 03 table.
-/
def candidate32Delta385Piece01Selector0A03 (b c : Fin 4) : Fin 5 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 5)).getD
    (4 * b.val + c.val) 0

theorem candidate32Delta385Piece01Selector0A03_checked :
    rationalPeriodicResidueBlockCheck oneTwoFiveNeighborEighteenMatrix 4 165
        candidate32Delta385Piece01Changes (candidate32Delta385Piece01Good 0) 0 3
        candidate32Delta385Piece01Selector0A03 =
      true :=
  by decide +kernel

end Freely290
