/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR1024Group02
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR256Group01
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMaskWindowR1024Group03
public import LeanPool.Freely290.SplitPrime26Depth16D3D7AllMaskWindowR64Group00
public import LeanPool.Freely290.Candidate26Aux14Rational206Rows
public import LeanPool.Freely290.Candidate26FourteenAuxTarget

/-! # Candidate 26 fourteen aux block 20

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FourteenAuxBlock20 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical) (k : Fin 10)
    (hk : 200 + k.val < 330) : Candidate26FourteenAuxTarget Q ⟨200 + k.val, hk⟩ :=
  by
  fin_cases k
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 200) (B :=
        candidate26FullUpgradeQuadTarget 201)
        ![![1, 0, 0, 1], ![0, -1, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group02At201 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 201) (B :=
        candidate26FullUpgradeQuadTarget 202)
        ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR256Group01At202 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 202) (B :=
        candidate26FullUpgradeQuadTarget 203)
        ![![1, 0, -1, 2], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]
        (by decide +kernel) f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03At203 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 203) (B :=
        candidate26FullUpgradeQuadTarget 204)
        ![![1, 0, 0, 1], ![0, -1, 1, 2], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03At204 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 204) (B :=
        candidate26FullUpgradeQuadTarget 205)
        ![![1, 0, -1, 1], ![0, -1, 0, 2], ![0, 0, -1, 0], ![0, 0, 0, 1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR64Group00At205 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 205) (B :=
        candidate26FullUpgradeQuadTarget 206)
        ![![1, 0, -1, 2], ![0, -1, 0, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]
        (by decide +kernel) f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03At206 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    apply represents_of_comp f
    rw [hf]
    exact candidate26Aux14Rational206_represents hs hz
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 207) (B :=
        candidate26FullUpgradeQuadTarget 207)
        ![![1, 0, -1, -3], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03At207 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 208) (B :=
        candidate26FullUpgradeQuadTarget 208)
        ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]
        (by decide +kernel) f hf
    exact (splitPrime26Depth16D3D7AllMaskWindowR256Group01At208 hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 209) (B :=
        candidate26FullUpgradeQuadTarget 209)
        ![![1, 0, 0, 1], ![0, -1, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03At209 hchecks _ hh) n (by omega)

end Freely290
