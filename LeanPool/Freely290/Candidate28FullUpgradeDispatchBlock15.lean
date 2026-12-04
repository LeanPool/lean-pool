/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow180
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group02
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group02
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR16Group00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow187
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group01
public import LeanPool.Freely290.Candidate28Fullalt191Window

/-! # Candidate 28 full upgrade dispatch block 15

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock15 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 180 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨180 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact candidate28OrdinarySharedWindow180_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At181 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At182 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At183 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR16Group00At184 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At185 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At186 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow187_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At188 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At189 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group01At190 hchecks f hf
  · intro f hf
    exact
      candidate28Fullalt191Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 191) (B :=
            candidate28Fullalt191Matrix) (by decide +kernel)))

end Freely290
