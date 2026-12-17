/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Multiplier413Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 multiplier 413 selectors 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 03 table.
-/
def candidate32Multiplier413SubSelector18A03 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 3
        candidate32Multiplier413SubSelector18A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 04 table.
-/
def candidate32Multiplier413SubSelector18A04 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A04_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 4
        candidate32Multiplier413SubSelector18A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 05 table.
-/
def candidate32Multiplier413SubSelector18A05 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A05_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 5
        candidate32Multiplier413SubSelector18A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 06 table.
-/
def candidate32Multiplier413SubSelector18A06 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
          1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A06_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 6
        candidate32Multiplier413SubSelector18A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 07 table.
-/
def candidate32Multiplier413SubSelector18A07 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A07_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 7
        candidate32Multiplier413SubSelector18A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
18 a 08 table.
-/
def candidate32Multiplier413SubSelector18A08 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector18A08_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 18) 18 8
        candidate32Multiplier413SubSelector18A08 =
      true :=
  by decide +kernel

end Freely290
