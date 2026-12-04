/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group07
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group05
public import LeanPool.Freely290.Candidate32CyclicNaturalAuxR256Group70
public import LeanPool.Freely290.Candidate32CyclicNaturalSevenR128Group70
public import LeanPool.Freely290.Candidate32DeepAuxShortGroup13
public import LeanPool.Freely290.Candidate32CyclicSevenR8Group03
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group04
public import LeanPool.Freely290.Candidate32CyclicThreeR256Group72
public import LeanPool.Freely290.Candidate32CyclicThreeR512Group08
public import LeanPool.Freely290.Candidate32CyclicThreeR8Group01
public import LeanPool.Freely290.Candidate32CyclicSevenR32Group72
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof462

/-! # Candidate 32 full upgrade dispatch block 28

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock28 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 448 + j.val < 481) :
    Candidate32TargetConclusion Q ⟨448 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32CyclicQuadTarget448_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget449_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget450_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget451_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget452_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget453_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget454_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget455_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget456_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget457_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget458_universal_of_comp hQ hchecks
  · exact candidate32DeepQuadTarget459_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget460_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget461_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget462_universal_of_comp hQ hchecks
  · exact candidate32CyclicQuadTarget463_universal_of_comp hQ hchecks

end Freely290
