/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group00

/-! # Candidate 28 full upgrade dispatch block 02

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock02 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 24 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨24 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 24) 2 (by decide)
        (by decide) ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 25) 8 (by decide)
        (by decide) ![![1, -1, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 26) 3 (by decide)
        (by decide) ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 27) 15 (by decide)
        (by decide) ![![1, -2, 2], ![0, -1, 1], ![0, -1, 0], ![0, -1, 1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 28) 3 (by decide)
        (by decide) ![![1, 3, -1], ![0, 0, 1], ![0, 0, 0], ![0, 1, 0]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 29) 25 (by decide)
        (by decide) ![![1, 3, -1], ![0, 0, 0], ![0, 1, -1], ![0, 1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 30) 19 (by decide)
        (by decide) ![![1, 3, 1], ![0, 1, 1], ![0, 1, 0], ![0, 1, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 31) 15 (by decide)
        (by decide) ![![1, -2, 3], ![0, -1, 1], ![0, 0, 1], ![0, -1, 1]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 32) 8 (by decide)
        (by decide) ![![1, -1, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 33) 19 (by decide)
        (by decide) ![![1, 0, -1], ![0, 1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 34) 8 (by decide)
        (by decide) ![![1, -2, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]
        (by decide +kernel) f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group00At035 hchecks f hf

end Freely290
