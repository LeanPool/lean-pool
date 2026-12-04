/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPart00
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPart01

/-! # Candidate 23 cyclic grouped 286 small public

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

private theorem candidate23CyclicGrouped286SmallAll :
    ∀ r : Fin 38, candidate23CyclicGrouped286SmallCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 5) (by decide)
  intro j
  fin_cases j
  · exact candidate23CyclicGrouped286SmallTile0
  · exact candidate23CyclicGrouped286SmallTile1
  · exact candidate23CyclicGrouped286SmallTile2
  · exact candidate23CyclicGrouped286SmallTile3
  · exact candidate23CyclicGrouped286SmallTile4

theorem candidate23CyclicGrouped286Small_universal_of_comp (r : Fin 38) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23IndexedGrouped286SmallEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate23CyclicGrouped286SmallSound (candidate23IndexedGrouped286SmallEntry r)
    (of_decide_eq_true (candidate23CyclicGrouped286SmallAll r)) hc f hf

end Freely290
