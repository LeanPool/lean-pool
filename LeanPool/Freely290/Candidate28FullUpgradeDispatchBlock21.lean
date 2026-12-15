/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeRemainingTargets
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow252
public import LeanPool.Freely290.SplitPrime28Depth64D5D9AllMaskWindowR512Group01
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMaskWindowR512Group01
public import LeanPool.Freely290.Candidate28OrdinarySharedWindow255
public import LeanPool.Freely290.SplitPrime28Depth16D5AllMaskWindowR64Group00
public import LeanPool.Freely290.SplitPrime28Depth16D33AllMaskWindowR256Group00

/-! # Candidate 28 full upgrade dispatch block 21

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

theorem candidate28FullUpgradeDispatchBlock21 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate28FullUpgradeRemainingTargets, Candidate28TargetConclusion Q i)
    (j : Fin 12) (hj : 252 + j.val < 259) :
    Candidate28TargetConclusion Q ⟨252 + j.val,hj⟩ := by
  fin_cases j
  · intro f hf
    exact candidate28OrdinarySharedWindow252_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth64D5D9AllMaskWindowR512Group01At253 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group01At254 hchecks f hf
  · intro f hf
    exact candidate28OrdinarySharedWindow255_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5AllMaskWindowR64Group00At256 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D5D9AllMaskWindowR512Group01At257 hchecks f hf
  · intro f hf
    exact splitPrime28Depth16D33AllMaskWindowR256Group00At258 hchecks f hf
  · exact False.elim ((by decide : ¬ 259 < 259) hj)
  · exact False.elim ((by decide : ¬ 260 < 259) hj)
  · exact False.elim ((by decide : ¬ 261 < 259) hj)
  · exact False.elim ((by decide : ¬ 262 < 259) hj)
  · exact False.elim ((by decide : ¬ 263 < 259) hj)

end Freely290
