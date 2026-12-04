/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32GlobalShift433Packed

/-! # Candidate 32 full upgrade target proof 433

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32FullUpgradeQuadTarget433_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 433).toQuadraticForm') :
    Universal Q :=
  by
  apply candidate32GlobalShift433Packed_universal_of_comp hc f
  exact
    hf.trans
      (matrixQuadraticEqCheck_sound (B := candidate32GlobalShift433Matrix)
        (by decide +kernel))

end Freely290
