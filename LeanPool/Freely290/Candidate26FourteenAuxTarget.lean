/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FourteenTargets

/-! # Candidate 26 fourteen aux target

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The integral quadratic form used for candidate 26 fourteen aux target. -/
def Candidate26FourteenAuxTarget {M : Type*} [AddCommGroup M] (Q : QuadraticForm ℤ M)
    (i : Fin 330) : Prop :=
  ∀ f : (Fin 4 → ℤ) →ₗ[ℤ] M,
    Q.comp f = (candidate26FourteenTarget i).toQuadraticForm' →
      ∀ n : ℕ, Squarefree n → n % 16 = 14 → n ∉ critical → Represents Q n

end Freely290
