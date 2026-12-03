/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32Unit53Representative462

/-! # Candidate 32 full upgrade target proof 462

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeQuadTarget462_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 462).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = candidate32Affine462Matrix.toQuadraticForm' :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 462) (B :=
        candidate32Affine462Matrix) (by decide +kernel))
  exact candidate32Unit53Packed_universal_of_comp hchecks f hh

end Freely290
