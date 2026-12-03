/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodic
public import LeanPool.Freely290.Candidate26OrdinaryD7

/-! # Candidate 26 ordinary d7 periodic

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 ordinary d 7 periodic data used in the quadratic-form certificates. -/
def candidate26OrdinaryD7Periodic :
    PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  splitPrimePeriodic 17 7 112 (by decide) (by decide) (by decide) [0, 3, 5, 6]
    candidate26OrdinaryD7_represents

end Freely290
