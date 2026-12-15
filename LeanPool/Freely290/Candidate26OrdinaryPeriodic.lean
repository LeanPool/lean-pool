/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD3Periodic
public import LeanPool.Freely290.Candidate26OrdinaryD7Periodic

/-! # Candidate 26 ordinary periodic

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 ordinary periodic data used in the quadratic-form certificates. -/
def candidate26OrdinaryPeriodic :
    PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  (splitPrimePeriodicUnion candidate26OrdinaryD3Periodic candidate26OrdinaryD7Periodic 336
    (by decide) (by decide) (by decide))

end Freely290
