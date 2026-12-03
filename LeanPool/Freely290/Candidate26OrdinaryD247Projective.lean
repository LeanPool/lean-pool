/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26OrdinaryD247Orbit0
public import LeanPool.Freely290.Candidate26OrdinaryD247ProjectiveOrbit1
public import LeanPool.Freely290.Candidate26OrdinaryD247ProjectiveOrbit2
public import LeanPool.Freely290.Candidate26OrdinaryD247Orbit3

/-! # Candidate 26 ordinary d247 projective

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26OrdinaryD247Projective_represents {n : ℕ}
    (hg : (((17 * n : ℕ) : ℤ) % 247) ∈ candidate26OrdinaryD247Good)
    (hn : Represents oneOneTwo (17 * n)) : Represents candidate26FullSeed n :=
  by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply
    splitPrimeOrdinary_orbit_transfer (p := 17) (d := 247) candidate26FullSeedMatrix
      candidate26OrdinaryD247Good candidate26OrdinaryD247Size
      candidate26OrdinaryD247Frames (fun r ↦ (candidate26OrdinaryD247Orbit r).1)
      (fun r ↦ candidate26OrdinaryD247Signs (candidate26OrdinaryD247Orbit r).2)
      (by decide) (by decide) candidate26OrdinaryD247Gram
      (fun r ↦ candidate26OrdinaryD247Isometry _) candidate26OrdinaryD247Isotropic _ hg hn
  intro l m x hx hg'
  fin_cases l
  · exact candidate26OrdinaryD247Orbit0Div x hx hg'
  · exact candidate26OrdinaryD247ProjectiveOrbit1Div x hx hg'
  · exact candidate26OrdinaryD247ProjectiveOrbit2Div x hx hg'
  · exact candidate26OrdinaryD247Orbit3Div x hx hg'

end Freely290
