/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow140
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR128Group00
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR128Group01
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR512Group02
public import LeanPool.Freely290.SplitPrime26Depth16D7AllMaskWindowR32Group00
public import LeanPool.Freely290.Candidate26FourteenAuxTarget

/-! # Candidate 26 fourteen aux block 14

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FourteenAuxBlock14 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical) (k : Fin 10)
    (hk : 140 + k.val < 330) : Candidate26FourteenAuxTarget Q ⟨140 + k.val, hk⟩ :=
  by
  fin_cases k
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 140) (B :=
        candidate26FullUpgradeQuadTarget 140)
        ![![1, 0, -1, -4], ![0, -1, 0, -1], ![0, 0, -1, -1], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (candidate26OrdinarySharedWindow140_universal_of_comp hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 141) (B :=
        candidate26FullUpgradeQuadTarget 141)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR128Group00At141 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 142) (B :=
        candidate26FullUpgradeQuadTarget 142)
        ![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR128Group01At142 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 143) (B :=
        candidate26FullUpgradeQuadTarget 143)
        ![![1, 0, -1, -4], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth64D3D7AllMaskWindowR512Group02At143 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 144) (B :=
        candidate26FullUpgradeQuadTarget 144)
        ![![1, 0, 0, -2], ![0, 1, 0, 2], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth16D7AllMaskWindowR32Group00At144 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 145) (B :=
        candidate26FullUpgradeQuadTarget 145)
        ![![1, 0, -1, -4], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR128Group01At145 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 146) (B :=
        candidate26FullUpgradeQuadTarget 146)
        ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth64D3D7AllMaskWindowR512Group02At146 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 147) (B :=
        candidate26FullUpgradeQuadTarget 147)
        ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -2], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR128Group01At147 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 148) (B :=
        candidate26FullUpgradeQuadTarget 148)
        ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth64D3D7AllMaskWindowR512Group02At148 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 149) (B :=
        candidate26FullUpgradeQuadTarget 149)
        ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR128Group01At149 hchecks _ hh) n (by omega)

end Freely290
