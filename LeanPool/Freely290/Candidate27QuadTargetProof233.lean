/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.Candidate27Delta1369Universal

/-! # Candidate 27 quad target proof 233

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveNeighborTwentySevenUpgradeQuadTarget233_universal_of_comp
    {Q : QuadraticForm ℤ M} (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 233).toQuadraticForm') :
    Universal Q := by
  apply candidate27Delta1369_universal_of_comp f
  exact hf.trans (matrixQuadraticEqCheck_sound
    (A := oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 233)
    (B := candidate27Delta1369Matrix) (by decide +kernel))

end Freely290
