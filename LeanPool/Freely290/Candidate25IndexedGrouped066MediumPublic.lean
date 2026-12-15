/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPart00
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPart01

/-! # Candidate 25 indexed grouped 066 medium public

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private theorem candidate25IndexedGrouped066MediumAll :
    ∀ r : Fin 63, candidate25IndexedGrouped066MediumCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 8) (by decide)
  intro j
  fin_cases j
  · exact candidate25IndexedGrouped066MediumTile0
  · exact candidate25IndexedGrouped066MediumTile1
  · exact candidate25IndexedGrouped066MediumTile2
  · exact candidate25IndexedGrouped066MediumTile3
  · exact candidate25IndexedGrouped066MediumTile4
  · exact candidate25IndexedGrouped066MediumTile5
  · exact candidate25IndexedGrouped066MediumTile6
  · exact candidate25IndexedGrouped066MediumTile7

theorem candidate25IndexedGrouped066Medium_universal_of_comp (r : Fin 63) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate25FullUpgradeQuadTarget
            (candidate25IndexedGrouped066MediumEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate25IndexedGrouped066MediumSound (candidate25IndexedGrouped066MediumEntry r)
    (of_decide_eq_true (candidate25IndexedGrouped066MediumAll r)) hc f hf

end Freely290
