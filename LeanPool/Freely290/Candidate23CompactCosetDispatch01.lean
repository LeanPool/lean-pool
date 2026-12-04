/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23ClosedTernarySubforms
public import LeanPool.Freely290.Candidate23ClosedSeedInclusions00
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic

/-! # Candidate 23 compact coset dispatch 01

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch01 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 32 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨32 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped070MediumProperBatch00Target032 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 32 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 33 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 34 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 35 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 36 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 37 hQ hc f hf
  · exact candidate23ClosedSeedQuadTarget039_universal_of_comp hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 38 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 39 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 40 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 41 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 42 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 43 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 44 hQ hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 3 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 3).target.val = 47 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 3).target = ⟨32 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 45 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 46 hQ hc f hf
  · exact candidate23ClosedSeedQuadTarget050_universal_of_comp hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 47 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target052 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 48 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 49 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 50 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 51 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 52 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 53 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 54 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 55 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 56 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 57 hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 15 hc f hf

end Freely290
