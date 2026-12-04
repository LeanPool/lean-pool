/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.SplitPrime26Depth16D3D7FourteenMaskWindowR1024Group02
public import LeanPool.Freely290.Candidate26Aux14Rational311Rows
public import LeanPool.Freely290.Candidate26Aux14Rational313Rows
public import LeanPool.Freely290.SplitPrime26Depth64D3D7FourteenMaskWindowR1024Group01
public import LeanPool.Freely290.SplitPrime26Depth16D3D7FourteenMaskWindowR512Group00
public import LeanPool.Freely290.Candidate26Aux14SharedWindow318
public import LeanPool.Freely290.Candidate26Aux14Rational319Rows
public import LeanPool.Freely290.Candidate26FourteenAuxTarget

/-! # Candidate 26 fourteen aux block 31

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FourteenAuxBlock31 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (_ : Checks Q critical) (k : Fin 10)
    (hk : 310 + k.val < 330) : Candidate26FourteenAuxTarget Q ⟨310 + k.val, hk⟩ :=
  by
  fin_cases k
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth16D3D7FourteenMaskWindowR1024Group02At310 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14Rational311_represents hs hz
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth16D3D7FourteenMaskWindowR1024Group02At312 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14Rational313_represents hs hz
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth64D3D7FourteenMaskWindowR1024Group01At314 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth64D3D7FourteenMaskWindowR1024Group01At315 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth16D3D7FourteenMaskWindowR1024Group02At316 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth16D3D7FourteenMaskWindowR512Group00At317 hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14SharedWindow318_represents hs hz hc
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14Rational319_represents hs hz

end Freely290
