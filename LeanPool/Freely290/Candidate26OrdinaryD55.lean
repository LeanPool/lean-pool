/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD55SmallOrbits

/-! # Candidate 26 ordinary d55

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD55_represents {n : ℕ}
    (hg :
      (((17 * n : ℕ) : ℤ) % 55) ∈
        ([3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53] : List ℤ))
    (hn : Represents oneOneTwo (17 * n)) : Represents candidate26FullSeed n :=
  candidate26OrdinaryD55SmallOrbits_represents hg hn

end Freely290
