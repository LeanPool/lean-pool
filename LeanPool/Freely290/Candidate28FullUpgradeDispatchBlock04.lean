/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets

/-! # Candidate 28 full upgrade dispatch block 04

Finite checks and representation data for escalation candidate 28.
-/



@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock04 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (_ : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 48 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨48 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 48) 10 (by decide)
        (by decide) ![![1, -2, -1], ![0, -1, 1], ![0, 0, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 49) 20 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 50) 29 (by decide)
        (by decide) ![![1, 0, 2], ![0, 1, -1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 51) 29 (by decide)
        (by decide) ![![1, 0, -2], ![0, 1, -2], ![0, 0, -1], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 52) 17 (by decide)
        (by decide) ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 53) 20 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 54) 18 (by decide)
        (by decide) ![![1, 0, -4], ![0, 1, -1], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 55) 20 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 56) 21 (by decide)
        (by decide) ![![1, 0, -4], ![0, 1, -1], ![0, 0, -1], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 57) 19 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 58) 17 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 59) 30 (by decide)
        (by decide) ![![1, 0, 3], ![0, 1, -1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf

end Freely290
