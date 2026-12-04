/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32CyclicSevenR16Group02
public import LeanPool.Freely290.Candidate32CyclicAuxR128Group00
public import LeanPool.Freely290.Candidate32CyclicSevenR64Group01
public import LeanPool.Freely290.Candidate32CyclicAuxR1024Group00
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group01
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group01
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group70
public import LeanPool.Freely290.Candidate32CyclicNaturalSevenR32Group00

/-! # Candidate 32 full upgrade dispatch block 13

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock13 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 208 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨208 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32CyclicQuadTarget208_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget209_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget210_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget211_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget212_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget213_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget214_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget215_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget216_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget217_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget218_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget219_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget220_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget221_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget222_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget223_universal_of_comp hQ hchecks

end Freely290
