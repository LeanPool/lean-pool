/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD9SmallOrbits

/-! # Candidate 28 ordinary d9

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinaryD9_represents {n : ℕ}
    (hg : (((19 * n : ℕ) : ℤ) % 9) ∈ ([0, 1, 4, 7] : List ℤ))
    (hn : Represents oneOneTwo (19 * n)) : Represents candidate28FullSeed n :=
  candidate28OrdinaryD9SmallOrbits_represents hg hn

end Freely290
