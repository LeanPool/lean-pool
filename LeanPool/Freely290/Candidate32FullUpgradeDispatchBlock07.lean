/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32DirectSeedInclusions04
public import LeanPool.Freely290.Candidate32CyclicThreeR8Group00
public import LeanPool.Freely290.Candidate32CyclicAuxR128Group00
public import LeanPool.Freely290.Candidate32ClosedSeedInclusions03
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group00
public import LeanPool.Freely290.Candidate32DirectSeedInclusions91
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group00
public import LeanPool.Freely290.Candidate32DirectSeedInclusions92

/-! # Candidate 32 full upgrade dispatch block 07

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock07 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 112 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨112 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32ClosedSeedQuadTarget112_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget113_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget114_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget115_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget116_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget117_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget118_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget119_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget120_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget121_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget122_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget123_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget124_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget125_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget126_universal_of_comp hQ hchecks
  · exact candidate32ClosedSeedQuadTarget127_universal_of_comp hQ hchecks

end Freely290
