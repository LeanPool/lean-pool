/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32RegularSubformCoverCore

/-! # Candidate 32 full upgrade target proof 006

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeQuadTarget006_universal_of_comp {Q : QuadraticForm ℤ M}
    (hQ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 6).toQuadraticForm') : Universal Q := by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (0, 9, 19) := hf.trans
    (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 6)
      (B := oneTwoFiveNeighborThirtyTwoUpgradeMatrix (0, 9, 19)) (by decide +kernel))
  exact universal_of_candidate32KnownSeed_matrix_subform hQ hchecks (0, 9, 19) 2
    (T := ![![1, -7, -7], ![0, 0, 0], ![0, 1, 0], ![0, -2, -2]]) (by decide +kernel) f hh

end Freely290
