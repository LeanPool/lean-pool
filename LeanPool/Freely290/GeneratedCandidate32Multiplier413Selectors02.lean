/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Multiplier413Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 multiplier 413 selectors 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 03 table.
-/
def candidate32Multiplier413SubSelector2A03 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0,
          0, 26, 6, 0, 33, 14, 0, 7, 32, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0,
          0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A03_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 3
        candidate32Multiplier413SubSelector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 04 table.
-/
def candidate32Multiplier413SubSelector2A04 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A04_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 4
        candidate32Multiplier413SubSelector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 05 table.
-/
def candidate32Multiplier413SubSelector2A05 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0,
          0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A05_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 5
        candidate32Multiplier413SubSelector2A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 06 table.
-/
def candidate32Multiplier413SubSelector2A06 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0,
          33, 6, 0, 15, 32, 0, 7, 27, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0,
          0, 0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A06_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 6
        candidate32Multiplier413SubSelector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 07 table.
-/
def candidate32Multiplier413SubSelector2A07 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 16, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A07_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 7
        candidate32Multiplier413SubSelector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 32 multiplier 413 sub selector
2 a 08 table.
-/
def candidate32Multiplier413SubSelector2A08 (b c : Fin 9) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0,
          0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0,
          0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          13] :
        Array (Fin 36)).getD
    (9 * b.val + c.val) 0

theorem candidate32Multiplier413SubSelector2A08_checked :
    rationalPeriodicResidueBlockCheck (oneOneFiveNeighborMatrix) 9 210
        candidate32Multiplier413SubChanges (candidate32Multiplier413SubGood 2) 2 8
        candidate32Multiplier413SubSelector2A08 =
      true :=
  by decide +kernel

end Freely290
