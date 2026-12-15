/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow049
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow058

/-! # Candidate 26 full upgrade dispatch block 04

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FullUpgradeDispatchBlock04 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate26FullUpgradeRemainingTargets, Candidate26TargetConclusion Q i)
    (j : Fin 12) (hj : 48 + j.val < 236) :
    Candidate26TargetConclusion Q ⟨48 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 48) 20 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact candidate26OrdinarySharedWindow049_universal_of_comp hchecks f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 50) 20 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 51) 30 (by decide)
        (by decide) ![![1, 0, 3], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 52) 18 (by decide)
        (by decide) ![![1, 0, -4], ![0, 1, -1], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 53) 17 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 54) 21 (by decide)
        (by decide) ![![1, 0, 2], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 55) 17 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 56) 19 (by decide)
        (by decide) ![![1, 0, 0], ![0, 1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 57) 18 (by decide)
        (by decide) ![![1, 0, -4], ![0, 1, -1], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact candidate26OrdinarySharedWindow058_universal_of_comp hchecks f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 59) 21 (by decide)
        (by decide) ![![1, 0, -3], ![0, 1, -2], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf

end Freely290
