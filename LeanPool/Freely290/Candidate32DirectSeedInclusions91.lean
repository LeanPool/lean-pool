/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CyclicSevenR64Group03
public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform

/-! # Candidate 32 direct seed inclusions 91

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32ClosedSeedQuadTarget121_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 121).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 4) ℤ :=
    ![![1, 0, 0, -3], ![0, 1, 0, -3], ![0, 0, 1, -2], ![0, 0, 0, -2]]
  exact
    candidate32CyclicQuadTarget479_universal_of_comp hQ hc (f.comp T.toLin')
      (splitPrime_subform_lift T (by decide +kernel) f hf)

end Freely290
