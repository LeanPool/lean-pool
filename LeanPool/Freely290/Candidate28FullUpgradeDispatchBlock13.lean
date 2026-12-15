/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR64Group00
public import LeanPool.Freely290.Candidate28Fullalt157Window
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group01
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR16Group00
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group01
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow165

/-! # Candidate 28 full upgrade dispatch block 13

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock13 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 156 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨156 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR64Group00At156 hchecks f hf
  · intro f hf
    exact
      candidate28Fullalt157Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 157) (B :=
            candidate28Fullalt157Matrix) (by decide +kernel)))
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At158 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At159 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR16Group00At160 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At161 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At162 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group00At163 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At164 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow165_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At166 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At167 hchecks f hf

end Freely290
