/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate28Last216Window
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow218
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group01
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR64Group00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow221
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow222
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow224
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow227

/-! # Candidate 28 full upgrade dispatch block 18

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock18 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 216 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨216 + j.val, hj⟩ :=
  by
  fin_cases j
  · intro f hf
    exact
      candidate28Last216Window_universal_of_comp hchecks f
        (hf.trans
          (matrixQuadraticEqCheck_sound (A := candidate28FullUpgradeQuadTarget 216) (B :=
            candidate28Last216Matrix) (by decide +kernel)))
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At217 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow218_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group01At219 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR64Group00At220 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow221_universal_of_comp hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow222_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At223 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow224_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At225 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group01At226 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow227_universal_of_comp hchecks f hf

end Freely290
