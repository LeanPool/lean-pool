/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group03
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group04
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group71
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group71
public import LeanPool.Freely290.Candidate32CyclicNaturalSevenR64Group70
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof391
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group04
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group71
public import LeanPool.Freely290.Candidate32CyclicAuxR128Group70
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group06

/-! # Candidate 32 full upgrade dispatch block 24

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock24 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 384 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨384 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32CyclicQuadTarget384_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget385_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget386_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget387_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget388_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget389_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget390_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget391_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget392_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget393_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget394_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget395_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget396_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget397_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget398_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget399_universal_of_comp hQ hchecks

end Freely290
