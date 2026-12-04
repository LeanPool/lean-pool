/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform

/-! # Candidate 26 full upgrade remaining targets

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 full upgrade remaining targets data used in the quadratic-form certificates.
-/
def candidate26FullUpgradeRemainingTargets : Finset (Fin 236) :=
  { 178, 199 }

/-- The integral quadratic form used for candidate 26 target conclusion. -/
def Candidate26TargetConclusion {M : Type*} [AddCommGroup M] (Q : QuadraticForm ℤ M)
    (i : Fin 236) : Prop :=
  ∀ f : (Fin 4 → ℤ) →ₗ[ℤ] M,
    Q.comp f = (candidate26FullUpgradeQuadTarget i).toQuadraticForm' → Universal Q

end Freely290
