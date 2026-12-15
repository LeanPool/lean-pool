/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32ClosedSeedInclusions02
public import LeanPool.Freely290.Candidate32DirectSeedInclusions90
public import LeanPool.Freely290.Candidate32DirectSeedInclusions03
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group00
public import LeanPool.Freely290.Candidate32DirectSeedInclusions04
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group00
public import LeanPool.Freely290.Candidate32ClosedSeedInclusions03
public import LeanPool.Freely290.Candidate32DirectSeedInclusions92

/-! # Candidate 32 full upgrade dispatch block 06

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock06 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 96 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨96 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32ClosedSeedQuadTarget096_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget097_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget098_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget099_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget100_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget101_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget102_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget103_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget104_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget105_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget106_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget107_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget108_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget109_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget110_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget111_universal_of_comp hQ hchecks

end Freely290
