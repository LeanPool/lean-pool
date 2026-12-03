/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12RemainingNeighbor09Core

/-! # Generated candidate 12 remaining neighbor 09 row blocks 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate12RemainingNeighbor09RowBlock064_checked :
    rationalPeriodicTailRowBlockCheck (oneTwoFiveNeighborEighteenPeriodic) 17 425
        candidate12RemainingNeighbor09Rows candidate12RemainingNeighbor09Good 64 =
      true :=
  by decide +kernel

theorem candidate12RemainingNeighbor09RowBlock065_checked :
    rationalPeriodicTailRowBlockCheck (oneTwoFiveNeighborEighteenPeriodic) 17 425
        candidate12RemainingNeighbor09Rows candidate12RemainingNeighbor09Good 65 =
      true :=
  by decide +kernel

theorem candidate12RemainingNeighbor09RowBlock066_checked :
    rationalPeriodicTailRowBlockCheck (oneTwoFiveNeighborEighteenPeriodic) 17 425
        candidate12RemainingNeighbor09Rows candidate12RemainingNeighbor09Good 66 =
      true :=
  by decide +kernel

theorem candidate12RemainingNeighbor09RowBlock067_checked :
    rationalPeriodicTailRowBlockCheck (oneTwoFiveNeighborEighteenPeriodic) 17 425
        candidate12RemainingNeighbor09Rows candidate12RemainingNeighbor09Good 67 =
      true :=
  by decide +kernel

theorem candidate12RemainingNeighbor09RowChunk02_checked (b : Fin 4) :
    rationalPeriodicTailRowBlockCheck (oneTwoFiveNeighborEighteenPeriodic) 17 425
        candidate12RemainingNeighbor09Rows candidate12RemainingNeighbor09Good
        (64 + b.val) =
      true :=
  by
  fin_cases b
  · exact candidate12RemainingNeighbor09RowBlock064_checked
  · exact candidate12RemainingNeighbor09RowBlock065_checked
  · exact candidate12RemainingNeighbor09RowBlock066_checked
  · exact candidate12RemainingNeighbor09RowBlock067_checked

end Freely290
