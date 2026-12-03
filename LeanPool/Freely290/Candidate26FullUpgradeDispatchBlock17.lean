/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeRemainingTargets
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR1024Group03
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR64Group00
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR256Group01
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR256Group02
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR512Group03
public import LeanPool.Freely290.SplitPrime26Depth16D7AllMaskWindowR32Group00

/-! # Candidate 26 full upgrade dispatch block 17

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

theorem candidate26FullUpgradeDispatchBlock17 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical)
    (_ : ∀ i ∈ candidate26FullUpgradeRemainingTargets, Candidate26TargetConclusion Q i)
    (j : Fin 12) (hj : 204 + j.val < 236) :
    Candidate26TargetConclusion Q ⟨204 + j.val,hj⟩ := by
  fin_cases j
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group03At204 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR64Group00At205 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group03At206 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group03At207 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR256Group01At208 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group03At209 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR256Group01At210 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR256Group02At211 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR512Group03At212 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D7AllMaskWindowR32Group00At213 hchecks f hf
  · intro f hf
    exact splitPrime26Depth64D3D7AllMaskWindowR1024Group03At214 hchecks f hf
  · intro f hf
    exact splitPrime26Depth16D3D7AllMaskWindowR256Group02At215 hchecks f hf

end Freely290
