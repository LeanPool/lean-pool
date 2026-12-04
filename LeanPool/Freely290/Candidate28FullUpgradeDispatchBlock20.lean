/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR1024Group03
public import LeanPool.Freely290.SplitPrime28Depth64D5D33AllMaskWindowR1024Group01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow243
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR512Group00
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR32Group00
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow248
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR256Group03

/-! # Candidate 28 full upgrade dispatch block 20

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock20 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 240 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨240 + j.val,hj⟩ := by
  fin_cases j
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group03At240 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At241 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group03At242 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow243_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At244 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group00At245 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR1024Group03At246 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR32Group00At247 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow248_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group00At249 hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D33AllMaskWindowR1024Group01At250 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR256Group03At251 hchecks f hf

end Freely290
