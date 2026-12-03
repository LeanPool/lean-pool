/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32Delta385SubformCover

/-! # Candidate 32 full upgrade target proof 088

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32FullUpgradeQuadTarget088_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 88).toQuadraticForm') : Universal Q := by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (2, 5, 22) := hf.trans
    (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 88)
      (B := oneTwoFiveNeighborThirtyTwoUpgradeMatrix (2, 5, 22)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact universal_of_mem_candidate32Delta385CoveredCodes (c := (2, 5, 22)) (by decide +kernel)

end Freely290
