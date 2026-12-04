/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodic
public import LeanPool.Freely290.Candidate28OrdinaryD33

/-! # Candidate 28 ordinary d33 periodic

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 ordinary d 33 periodic data used in the quadratic-form certificates. -/
def candidate28OrdinaryD33Periodic :
    PeriodicTernaryRepresentation candidate28FullSeedMatrix :=
  splitPrimePeriodic 19 33 528 (by decide) (by decide) (by decide)
    [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
    candidate28OrdinaryD33_represents

end Freely290
