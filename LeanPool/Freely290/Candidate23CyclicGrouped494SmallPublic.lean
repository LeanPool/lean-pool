/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPart00

/-! # Candidate 23 cyclic grouped 494 small public

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

private theorem candidate23CyclicGrouped494SmallAll :
    ∀ r : Fin 12, candidate23CyclicGrouped494SmallCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 2) (by decide)
  intro j
  fin_cases j
  · exact candidate23CyclicGrouped494SmallTile0
  · exact candidate23CyclicGrouped494SmallTile1

theorem candidate23CyclicGrouped494Small_universal_of_comp (r : Fin 12) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23IndexedGrouped494SmallEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate23CyclicGrouped494SmallSound (candidate23IndexedGrouped494SmallEntry r)
    (of_decide_eq_true (candidate23CyclicGrouped494SmallAll r)) hc f hf

end Freely290
