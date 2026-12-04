/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate32GroupedTargetProofs00Part0
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof004
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof006
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof009
public import LeanPool.Freely290.Candidate32GroupedTargetProofs00Part1
public import LeanPool.Freely290.Candidate32FullUpgradeTargetProof013

/-! # Candidate 32 full upgrade dispatch block 00

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeDispatchBlock00 {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x)
    (hchecks : Checks Q critical)
    (_ :
      ∀ i : Fin 481,
        candidate32FullUpgradeRemainingTarget i = true → Candidate32TargetConclusion Q i)
    (j : Fin 16) (hj : 0 + j.val < 481) : Candidate32TargetConclusion Q ⟨0 + j.val, hj⟩ :=
  by
  fin_cases j
  · exact candidate32GroupedQuadTarget000_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget001_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget002_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget003_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget004_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget005_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget006_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget007_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget008_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget009_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget010_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget011_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget012_universal_of_comp hQ hchecks
  · exact candidate32FullUpgradeQuadTarget013_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget014_universal_of_comp hQ hchecks
  · exact candidate32GroupedQuadTarget015_universal_of_comp hQ hchecks

end Freely290
