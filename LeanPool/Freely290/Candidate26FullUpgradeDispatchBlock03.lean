/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeRemainingTargets

/-! # Candidate 26 full upgrade dispatch block 03

Finite checks and representation data for escalation candidate 26.
-/



@[expose] public section
namespace Freely290

theorem candidate26FullUpgradeDispatchBlock03 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (_ : Checks Q critical)
    (_ : ∀ i ∈ candidate26FullUpgradeRemainingTargets, Candidate26TargetConclusion Q i)
    (j : Fin 12) (hj : 36 + j.val < 236) :
    Candidate26TargetConclusion Q ⟨36 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 36) 27 (by decide)
        (by decide) ![![1, 2, 0], ![0, 1, 1], ![0, 0, 1], ![0, 1, 0]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 37) 29 (by decide)
        (by decide) ![![1, 0, -3], ![0, 1, -2], ![0, 0, -1], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 38) 17 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 39) 9 (by decide)
        (by decide) ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 40) 31 (by decide)
        (by decide) ![![1, 0, 3], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 41) 9 (by decide)
        (by decide) ![![1, -2, -1], ![0, -1, 1], ![0, -1, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 42) 18 (by decide)
        (by decide) ![![1, 0, -4], ![0, 1, -1], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 43) 10 (by decide)
        (by decide) ![![1, -2, -1], ![0, -1, 1], ![0, 0, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 44) 29 (by decide)
        (by decide) ![![1, 0, -2], ![0, 1, -3], ![0, 0, -1], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 45) 20 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 46) 29 (by decide)
        (by decide) ![![1, 0, 2], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 47) 17 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf

end Freely290
