/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group02
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof433
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup11
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup13
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group07
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group72
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group05
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group71
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group03

/-! # Candidate 32 full upgrade dispatch block 27

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock27 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 432 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨432 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32CyclicQuadTarget432_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget433_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget434_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget435_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget436_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget437_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget438_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget439_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget440_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget441_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget442_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget443_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget444_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget445_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget446_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget447_universal_of_comp hQ hchecks

end Freely290
