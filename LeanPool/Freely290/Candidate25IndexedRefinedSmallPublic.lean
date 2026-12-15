/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPart00
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPart01

/-! # Candidate 25 indexed refined small public

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private theorem candidate25IndexedRefinedSmallAll :
    ∀ r : Fin 33, candidate25IndexedRefinedSmallCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 5) (by decide)
  intro j
  fin_cases j
  · exact candidate25IndexedRefinedSmallTile0
  · exact candidate25IndexedRefinedSmallTile1
  · exact candidate25IndexedRefinedSmallTile2
  · exact candidate25IndexedRefinedSmallTile3
  · exact candidate25IndexedRefinedSmallTile4

theorem candidate25IndexedRefinedSmall_universal_of_comp (r : Fin 33) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate25FullUpgradeQuadTarget
            (candidate25IndexedRefinedSmallEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate25IndexedRefinedSmallSound (candidate25IndexedRefinedSmallEntry r)
    (of_decide_eq_true (candidate25IndexedRefinedSmallAll r)) hc f hf

end Freely290
