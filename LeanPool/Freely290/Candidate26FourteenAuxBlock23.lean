/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.SplitPrime26Depth16D3D7FourteenMaskWindowR1024Group00
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR1024Group04
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR512Group03
public import LeanPool.Freely290.Candidate26Aux14TwiceSix
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR256Group02
public import LeanPool.Freely290.Candidate26Aux14SharedWindow237
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow235
public import LeanPool.Freely290.Candidate26Aux14Rational239Rows
public import LeanPool.Freely290.Candidate26FourteenAuxTarget

/-! # Candidate 26 fourteen aux block 23

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FourteenAuxBlock23 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical) (k : Fin 10)
    (hk : 230 + k.val < 330) : Candidate26FourteenAuxTarget Q ⟨230 + k.val, hk⟩ :=
  by
  fin_cases k
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact splitPrime26Depth16D3D7FourteenMaskWindowR1024Group00At230 hs hz hc
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 231) (B :=
        candidate26FullUpgradeQuadTarget 230)
        ![![1, 0, -1, -2], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group04At230 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 232) (B :=
        candidate26FullUpgradeQuadTarget 231)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group04At231 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 233) (B :=
        candidate26FullUpgradeQuadTarget 232)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth64D3D7AllMaskWindowR512Group03At232 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 234) (B :=
        candidate26FullUpgradeQuadTarget 233)
        ![![1, 0, -1, -2], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group04At233 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14TwiceSix235_represents hz
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 236) (B :=
        candidate26FullUpgradeQuadTarget 234)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR256Group02At234 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14SharedWindow237_represents hs hz hc
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 238) (B :=
        candidate26FullUpgradeQuadTarget 235)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (candidate26OrdinarySharedWindow235_universal_of_comp hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14Rational239_represents hs hz

end Freely290
