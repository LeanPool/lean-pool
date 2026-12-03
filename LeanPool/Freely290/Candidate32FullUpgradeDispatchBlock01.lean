/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32ClosedSeedInclusions00
public import LeanPool.Freely290.Candidate32DirectSeedInclusions00
public import LeanPool.Freely290.Candidate32ClosedSeedInclusions01

/-! # Candidate 32 full upgrade dispatch block 01

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock01 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 16 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨16 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32ClosedSeedQuadTarget016_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget017_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget018_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget019_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget020_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget021_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget022_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget023_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget024_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget025_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget026_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget027_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget028_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget029_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget030_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget031_universal_of_comp hQ hchecks

end Freely290
