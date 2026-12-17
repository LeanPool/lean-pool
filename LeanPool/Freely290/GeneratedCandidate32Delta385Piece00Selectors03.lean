/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 delta 385 piece 00 selectors 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 00 selector
1 a 04 table.
-/
def candidate32Delta385Piece00Selector1A04 (b c : Fin 8) : Fin 13 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0,
          0, 0, 4, 0, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 10, 5, 0] :
        Array (Fin 13)).getD
    (8 * b.val + c.val) 0

theorem candidate32Delta385Piece00Selector1A04_checked :
    rationalPeriodicResidueBlockCheck oneOneThreeCrossMatrix 8 35
        candidate32Delta385Piece00Changes (candidate32Delta385Piece00Good 1) 1 4
        candidate32Delta385Piece00Selector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 00 selector
1 a 05 table.
-/
def candidate32Delta385Piece00Selector1A05 (b c : Fin 8) : Fin 13 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 9, 0, 0, 0, 6, 0, 3, 0, 6, 0, 3, 0, 0, 0, 2,
          0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 3, 0, 7, 0, 3, 0,
          7, 0, 0, 0, 8, 0, 0, 0, 2] :
        Array (Fin 13)).getD
    (8 * b.val + c.val) 0

theorem candidate32Delta385Piece00Selector1A05_checked :
    rationalPeriodicResidueBlockCheck oneOneThreeCrossMatrix 8 35
        candidate32Delta385Piece00Changes (candidate32Delta385Piece00Good 1) 1 5
        candidate32Delta385Piece00Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 00 selector
1 a 06 table.
-/
def candidate32Delta385Piece00Selector1A06 (b c : Fin 8) : Fin 13 :=
  (#[0, 0, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0] :
        Array (Fin 13)).getD
    (8 * b.val + c.val) 0

theorem candidate32Delta385Piece00Selector1A06_checked :
    rationalPeriodicResidueBlockCheck oneOneThreeCrossMatrix 8 35
        candidate32Delta385Piece00Changes (candidate32Delta385Piece00Good 1) 1 6
        candidate32Delta385Piece00Selector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 delta 385 piece 00 selector
1 a 07 table.
-/
def candidate32Delta385Piece00Selector1A07 (b c : Fin 8) : Fin 13 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 1, 4, 0, 0, 0, 5, 0, 6, 0, 5, 0, 6, 1, 0, 0, 9,
          1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 1, 8, 0, 0, 0, 7, 0, 5, 0, 7, 0,
          5, 1, 0, 0, 4, 1, 0, 0, 9] :
        Array (Fin 13)).getD
    (8 * b.val + c.val) 0

theorem candidate32Delta385Piece00Selector1A07_checked :
    rationalPeriodicResidueBlockCheck oneOneThreeCrossMatrix 8 35
        candidate32Delta385Piece00Changes (candidate32Delta385Piece00Good 1) 1 7
        candidate32Delta385Piece00Selector1A07 =
      true :=
  by decide +kernel

end Freely290
