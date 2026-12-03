/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32CyclicAuxR1024Group00
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof273
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group01
public import LeanPool.Freely290.Candidate32CyclicAuxR256Group00
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group70
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group02
public import LeanPool.Freely290.Candidate32CyclicThreeR8Group00
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group70
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group03
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof282
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group03
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group02
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group01

/-! # Candidate 32 full upgrade dispatch block 17

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock17 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 272 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨272 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32CyclicQuadTarget272_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget273_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget274_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget275_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget276_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget277_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget278_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget279_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget280_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget281_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget282_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget283_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget284_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget285_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget286_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget287_universal_of_comp hQ hchecks

end Freely290
