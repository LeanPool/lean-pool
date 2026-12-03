/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28OrdinaryD221Orbit0
public import LeanPool.Freely290.Candidate28OrdinaryD221Orbit1
public import LeanPool.Freely290.Candidate28OrdinaryD221ProjectiveOrbit2

/-! # Candidate 28 ordinary d221 projective

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28OrdinaryD221Projective_represents {n : ℕ}
    (hg : (((19 * n : ℕ) : ℤ) % 221) ∈ candidate28OrdinaryD221Good)
    (hn : Represents oneOneTwo (19 * n)) : Represents candidate28FullSeed n :=
  by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply
    splitPrimeOrdinary_orbit_transfer (p := 19) (d := 221) candidate28FullSeedMatrix
      candidate28OrdinaryD221Good candidate28OrdinaryD221Size
      candidate28OrdinaryD221Frames (fun r ↦ (candidate28OrdinaryD221Orbit r).1)
      (fun r ↦ candidate28OrdinaryD221Signs (candidate28OrdinaryD221Orbit r).2)
      (by decide) (by decide) candidate28OrdinaryD221Gram
      (fun r ↦ candidate28OrdinaryD221Isometry _) candidate28OrdinaryD221Isotropic _ hg hn
  intro l m x hx hg'
  fin_cases l
  · exact candidate28OrdinaryD221Orbit0Div x hx hg'
  · exact candidate28OrdinaryD221Orbit1Div x hx hg'
  · exact candidate28OrdinaryD221ProjectiveOrbit2Div x hx hg'

end Freely290
