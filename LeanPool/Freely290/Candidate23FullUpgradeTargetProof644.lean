/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23FullUpgradeTargets
public import LeanPool.Freely290.Candidate23PrimeRational644Packed

/-! # Candidate 23 full upgrade target proof 644

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate23FullUpgradeQuadTarget644_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate23FullUpgradeQuadTarget 644).toQuadraticForm') :
    Universal Q :=
  by
  have heq :
    (candidate23FullUpgradeQuadTarget 644).toQuadraticForm' =
      candidate23PrimeRational644Matrix.toQuadraticForm' :=
    by
    exact
      matrixQuadraticEqCheck_sound (A := candidate23FullUpgradeQuadTarget 644) (B :=
        candidate23PrimeRational644Matrix) (by decide +kernel)
  exact candidate23PrimeRational644Packed_universal_of_comp hchecks f (hf.trans heq)

end Freely290
