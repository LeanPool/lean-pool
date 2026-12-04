/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime26Depth16D7AllMaskWindowR32Group00
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR128Group01
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR512Group02
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR1024Group00
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow154
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR512Group00

/-! # Candidate 26 full upgrade dispatch block 12

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

theorem candidate26FullUpgradeDispatchBlock12 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate26FullUpgradeRemainingTargets, Candidate26TargetConclusion Q i)
    (j : Fin 12) (hj : 144 + j.val < 236) :
    Candidate26TargetConclusion Q ⟨144 + j.val,hj⟩ := by
  fin_cases j
  · intro f hf
    exact splitPrime26Depth16D7AllMaskWindowR32Group00At144 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR128Group01At145 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR512Group02At146 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR128Group01At147 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR512Group02At148 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR128Group01At149 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR512Group02At150 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group00At151 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group00At152 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR512Group02At153 hchecks f hf
  · intro f hf
    exact candidate26OrdinarySharedWindow154_universal_of_comp hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR512Group00At155 hchecks f hf

end Freely290
