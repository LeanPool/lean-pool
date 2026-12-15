/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group01
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group01
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group02
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group02
public import LeanPool.Freely290.Candidate28Fullalt174Window
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group00

/-! # Candidate 28 full upgrade dispatch block 14

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock14 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 168 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨168 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group01At168 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group01At169 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group00At170 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At171 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At172 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At173 hchecks f hf
  · intro f hf
    exact
      candidate28Fullalt174Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 174) (B :=
            candidate28Fullalt174Matrix) (by decide +kernel)))
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group00At175 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At176 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At177 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group02At178 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group02At179 hchecks f hf

end Freely290
