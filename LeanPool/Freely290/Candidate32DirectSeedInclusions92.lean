/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate25CompactCosetSeed
public import LeanPool.Freely290.CheckedTernaryUpgradeLift

/-! # Candidate 32 direct seed inclusions 92

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32ClosedSeedQuadTarget109_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 109).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]
  exact
    universal_of_candidate25_compact_coset hQ hc (f.comp T.toLin')
      (checkedTernaryUpgradeLift 25 T (by decide +kernel) f hf)

theorem candidate32ClosedSeedQuadTarget125_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 125).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]
  exact
    universal_of_candidate25_compact_coset hQ hc (f.comp T.toLin')
      (checkedTernaryUpgradeLift 25 T (by decide +kernel) f hf)

end Freely290
