/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD33SmallOrbitsLine0
public import LeanPool.Freely290.Candidate28OrdinaryD33SmallOrbitsLine1
public import LeanPool.Freely290.Candidate28OrdinaryD33SmallOrbitsLine2

/-! # Candidate 28 ordinary d33 small orbits

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinaryD33SmallOrbits_represents {n : ℕ}
    (hg : (((19 * n : ℕ) : ℤ) % 33) ∈ candidate28OrdinaryD33SmallOrbitsGood)
    (hn : Represents oneOneTwo (19 * n)) : Represents candidate28FullSeed n :=
  by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply
    splitPrimeOrdinary_orbit_transfer (p := 19) (d := 33) candidate28FullSeedMatrix
      candidate28OrdinaryD33SmallOrbitsGood candidate28OrdinaryD33SmallOrbitsSize
      candidate28OrdinaryD33SmallOrbitsFrames (fun r ↦ (candidate28OrdinaryD221Orbit r).1)
      (fun r ↦ candidate28OrdinaryD221Signs (candidate28OrdinaryD221Orbit r).2)
      (by decide) (by decide) candidate28OrdinaryD33SmallOrbitsGram
      (fun _ ↦ candidate28OrdinaryD221Isometry _)
      candidate28OrdinaryD33SmallOrbitsIsotropic _ hg hn
  intro l m x hx hg'
  fin_cases l
  · exact candidate28OrdinaryD33SmallOrbitsLine0Div x hx hg'
  · exact candidate28OrdinaryD33SmallOrbitsLine1Div x hx hg'
  · exact candidate28OrdinaryD33SmallOrbitsLine2Div x hx hg'

end Freely290
