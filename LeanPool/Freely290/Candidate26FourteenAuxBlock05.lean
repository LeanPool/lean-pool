/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.Candidate26OrdinarySharedWindow058
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.Candidate26FourteenAuxTarget

/-! # Candidate 26 fourteen aux block 05

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

theorem candidate26FourteenAuxBlock05 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (other : SplitPrimeOtherSeeds Q) (hchecks : Checks Q critical) (k : Fin 10)
    (hk : 50 + k.val < 330) : Candidate26FourteenAuxTarget Q ⟨50 + k.val, hk⟩ :=
  by
  fin_cases k
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 50) 17 (by decide) (by decide)
        ![![1, 0, 2], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 51) 21 (by decide) (by decide)
        ![![1, 0, 1], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 52) 17 (by decide) (by decide)
        ![![1, 0, -1], ![0, 1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 53) 19 (by decide) (by decide)
        ![![1, 0, 2], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 54) 18 (by decide) (by decide)
        ![![1, 0, -5], ![0, 1, -1], ![0, 0, -1], ![0, 0, -1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hh :=
      splitPrime_subform_lift (A := candidate26FourteenTarget 55) (B :=
        candidate26FullUpgradeQuadTarget 58)
        ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] (by decide +kernel)
        f hf
    exact (candidate26OrdinarySharedWindow058_universal_of_comp hchecks _ hh) n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 56) 30 (by decide) (by decide)
        ![![1, 0, 3], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 57) 21 (by decide) (by decide)
        ![![1, 0, 2], ![0, 1, 1], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 58) 24 (by decide) (by decide)
        ![![1, 0, 2], ![0, 1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)
  · intro f hf n hs hz hc
    have hu :=
      other.of_subform (A := candidate26FourteenTarget 59) 22 (by decide) (by decide)
        ![![1, 0, 1], ![0, 1, 2], ![0, 0, 1], ![0, 0, 1]] (by decide +kernel) f hf
    exact hu n (by omega)

end Freely290
