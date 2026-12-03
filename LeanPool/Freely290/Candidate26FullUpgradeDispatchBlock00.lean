/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeRemainingTargets

/-! # Candidate 26 full upgrade dispatch block 00

Finite checks and representation data for escalation candidate 26.
-/



@[expose] public section
namespace Freely290

theorem candidate26FullUpgradeDispatchBlock00 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (_ : Checks Q critical)
    (_ : ∀ i ∈ candidate26FullUpgradeRemainingTargets, Candidate26TargetConclusion Q i)
    (j : Fin 12) (hj : 0 + j.val < 236) : Candidate26TargetConclusion Q ⟨0 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 0) 0 (by decide) (by decide)
        ![![1, 7, -4], ![0, 5, -2], ![0, 2, -1], ![0, 3, -1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 1) 0 (by decide) (by decide)
        ![![1, 13, -8], ![0, 1, 0], ![0, 2, -1], ![0, 4, -2]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 2) 0 (by decide) (by decide)
        ![![1, 8, -4], ![0, 4, -1], ![0, 1, 0], ![0, 3, -1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 3) 0 (by decide) (by decide)
        ![![1, 5, -4], ![0, 1, 0], ![0, 2, -1], ![0, 2, -1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 4) 4 (by decide) (by decide)
        ![![1, 3, 3], ![0, 0, 0], ![0, 0, 1], ![0, 1, 1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 5) 0 (by decide) (by decide)
        ![![1, 5, -4], ![0, 3, -1], ![0, 2, -1], ![0, 2, -1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 6) 1 (by decide) (by decide)
        ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 7) 7 (by decide) (by decide)
        ![![1, -2, 1], ![0, -2, 1], ![0, 0, 0], ![0, -1, 1]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 8) 1 (by decide) (by decide)
        ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 9) 3 (by decide) (by decide)
        ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 10) 1 (by decide)
        (by decide) ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate26FullUpgradeQuadTarget 11) 4 (by decide)
        (by decide) ![![1, 3, 3], ![0, 0, 1], ![0, 0, 1], ![0, 1, 1]] (by decide +kernel)
        f hf

end Freely290
