/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof352
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof353
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup02
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group02
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup01
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group05
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group03
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group04
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup11
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group06
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group03

/-! # Candidate 32 full upgrade dispatch block 22

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock22 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 352 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨352 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32FullUpgradeQuadTarget352_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget353_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget354_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget355_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget356_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget357_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget358_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget359_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget360_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget361_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget362_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget363_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget364_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget365_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget366_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget367_universal_of_comp hQ hchecks

end Freely290
