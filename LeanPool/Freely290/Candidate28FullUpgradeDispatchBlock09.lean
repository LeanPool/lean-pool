/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group00
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group00

/-! # Candidate 28 full upgrade dispatch block 09

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock09 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (other : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 108 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨108 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group00At108 hchecks f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 109) 33 (by decide)
        (by decide) ![![1, 0, 2], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group00At110 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group00At111 hchecks f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 112) 31 (by decide)
        (by decide) ![![1, 0, 2], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 113) 27 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 114) 32 (by decide)
        (by decide) ![![1, 0, -2], ![0, 1, -1], ![0, 0, 0], ![0, 0, -1]]
        (by decide +kernel) f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group00At115 hchecks f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 116) 31 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 117) 31 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact
      other.of_subform (A := candidate28FullUpgradeQuadTarget 118) 27 (by decide)
        (by decide) ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel)
        f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group00At119 hchecks f hf

end Freely290
