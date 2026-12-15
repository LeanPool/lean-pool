/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32RegularSubformCoverCore

/-! # Candidate 32 full upgrade target proof 053

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeQuadTarget053_universal_of_comp {Q : QuadraticForm ℤ M}
    (hQ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 53).toQuadraticForm') : Universal Q := by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (3, 5, 8) := hf.trans
    (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 53)
      (B := oneTwoFiveNeighborThirtyTwoUpgradeMatrix (3, 5, 8)) (by decide +kernel))
  exact universal_of_candidate32KnownSeed_matrix_subform hQ hchecks (3, 5, 8) 0
    (T := ![![1, -2, 0], ![0, -2, 0], ![0, -1, -1], ![0, -1, 0]]) (by decide +kernel) f hh

end Freely290
