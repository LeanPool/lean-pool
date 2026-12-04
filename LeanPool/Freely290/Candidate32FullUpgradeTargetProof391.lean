/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32SevenMixedOrbit391Packed

/-! # Candidate 32 full upgrade target proof 391

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeQuadTarget391_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 391).toQuadraticForm') :
    Universal Q :=
  by
  apply candidate32SevenMixedOrbit391Packed_universal_of_comp hchecks f
  exact
    hf.trans
      (matrixQuadraticEqCheck_sound (B := candidate32SevenMixedOrbit391Matrix)
        (by decide +kernel))

end Freely290
