/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform

/-! # Candidate 28 full upgrade remaining targets

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section
namespace Freely290

/-- The candidate 28 full upgrade remaining targets data used in the quadratic-form certificates.
-/
def candidate28FullUpgradeRemainingTargets : Finset (Fin 259) :=
  ∅

/-- The integral quadratic form used for candidate 28 target conclusion. -/
def Candidate28TargetConclusion {M : Type*} [AddCommGroup M] (Q : QuadraticForm ℤ M)
    (i : Fin 259) : Prop :=
  ∀ f : (Fin 4 → ℤ) →ₗ[ℤ] M,
    Q.comp f = (candidate28FullUpgradeQuadTarget i).toQuadraticForm' → Universal Q

end Freely290
