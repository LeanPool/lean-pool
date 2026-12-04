/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25ProperQuaternaryInclusions
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic

/-! # Candidate 25 indexed grouped 066 micro proper batch 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25IndexedGrouped066MicroProperBatch00Target112 {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate25FullUpgradeQuadTarget 112).toQuadraticForm') :
    Universal Q :=
  by
  apply candidate25ProperQuaternaryInclusions_of_anchor 33 _ f hf
  intro g hg
  exact candidate25IndexedGrouped066Micro_universal_of_comp 28 hc g hg

end Freely290
