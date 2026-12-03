/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21EmbeddedSeed
public import LeanPool.Freely290.Candidate25FullUpgradeTargets
public import LeanPool.Freely290.CheckedTernaryUpgradeLift

/-! # Candidate 25 closed seed inclusions 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25ClosedSeedQuadTarget084_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget 84).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, -6], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]
  exact
    universal_of_candidate21_embedded hQ hc (f.comp T.toLin')
      (checkedTernaryUpgradeLift 21 T (by decide +kernel) f hf)

end Freely290
