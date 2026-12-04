/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedDivisible066LargePart00

/-! # Candidate 25 indexed divisible 066 large public

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private theorem candidate25IndexedDivisible066LargeAll :
    ∀ r : Fin 1, candidate25IndexedDivisible066LargeCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 1) (by decide)
  intro j
  fin_cases j
  · exact candidate25IndexedDivisible066LargeTile0

theorem candidate25IndexedDivisible066Large_universal_of_comp (r : Fin 1) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate25FullUpgradeQuadTarget
            (candidate25IndexedDivisible066LargeEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate25IndexedDivisible066LargeSound (candidate25IndexedDivisible066LargeEntry r)
    (of_decide_eq_true (candidate25IndexedDivisible066LargeAll r)) hc f hf

end Freely290
