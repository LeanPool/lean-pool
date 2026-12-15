/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.Candidate28Fullalt193Window
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR512Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group02
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow199
public import LeanPool.Freely290.SplitPrime28Depth16D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group02
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow202

/-! # Candidate 28 full upgrade dispatch block 16

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock16 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 192 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨192 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At192 hchecks f hf
  · intro f hf
    exact
      candidate28Fullalt193Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 193) (B :=
            candidate28Fullalt193Matrix) (by decide +kernel)))
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group00At194 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At195 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At196 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At197 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group01At198 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow199_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D33AllMaskWindowR1024Group00At200 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At201 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow202_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group00At203 hchecks f hf

end Freely290
