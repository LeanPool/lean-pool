/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR32Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.Candidate28Fullalt146Window
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow147
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group01
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow150
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow155

/-! # Candidate 28 full upgrade dispatch block 12

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock12 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 144 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨144 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR32Group00At144 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D33AllMaskWindowR1024Group00At145 hchecks f hf
  · intro f hf
    exact
      candidate28Fullalt146Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 146) (B :=
            candidate28Fullalt146Matrix) (by decide +kernel)))
  · intro f hf
    exact candidate28OrdinarySharedWindow147_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At148 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At149 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow150_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At151 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At152 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At153 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At154 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow155_universal_of_comp hchecks f hf

end Freely290
