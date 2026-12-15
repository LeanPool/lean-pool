/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23ClosedTernarySubforms
public import LeanPool.Freely290.Candidate23ClosedSeedInclusions00
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23CheckedC25Anchors
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic

/-! # Candidate 23 compact coset dispatch 02

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch02 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 64 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨64 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23ClosedTernarySubforms_universal_of_comp 58 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 59 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 60 hQ hc f hf
  · exact candidate23ClosedSeedQuadTarget067_universal_of_comp hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 61 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 62 hQ hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 19 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 19).target.val = 70 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 19).target = ⟨64 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 63 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 64 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 65 hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 17 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 1 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 66 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 67 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 68 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 69 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 70 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 71 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 72 hQ hc f hf
  · exact candidate23ClosedSeedQuadTarget083_universal_of_comp hQ hc f hf
  · exact candidate23ViaChecked25_084_universal_of_comp hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 73 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 74 hQ hc f hf
  · exact candidate23ClosedSeedQuadTarget087_universal_of_comp hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target088 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 1 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target090 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 75 hQ hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 18 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 76 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 77 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target095 hc f hf

end Freely290
