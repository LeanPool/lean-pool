/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23CheckedC25Anchors
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumProperBatch00
public import LeanPool.Freely290.Candidate23ClosedTernarySubforms
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23ProperQuaternaryInclusions
public import LeanPool.Freely290.Candidate23CyclicDivisible182LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic

/-! # Candidate 23 compact coset dispatch 03

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch03 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 96 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨96 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 28 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 28).target.val = 96 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 28).target = ⟨96 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ViaChecked25_097_universal_of_comp hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target098 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 78 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target100 hc f hf
  · exact candidate23ViaChecked25_101_universal_of_comp hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target102 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 79 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 80 hQ hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 2 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target106 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 5 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 5).target.val = 107 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 5).target = ⟨96 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 31 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 31).target.val = 108 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 31).target = ⟨96 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ViaChecked25_109_universal_of_comp hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 32 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 32).target.val = 111 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 32).target = ⟨96 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ViaChecked25_112_universal_of_comp hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target113 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 33 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 33).target.val = 114 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 33).target = ⟨96 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 81 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target116 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 82 hQ hc f hf
  · have indexMatches : (candidate23ProperQuaternaryInclusionsSource 35).val = 118 := by
      decide +kernel
    have transferred : Q.comp f =
        (candidate23FullUpgradeQuadTarget
          (candidate23ProperQuaternaryInclusionsSource 35)).toQuadraticForm' := by
      rw [show candidate23ProperQuaternaryInclusionsSource 35 = ⟨96 + 22, hl⟩
        from Fin.ext indexMatches]
      exact hf
    apply candidate23ProperQuaternaryInclusions_of_anchor 35 _ f transferred
    intro g hg
    apply candidate23CyclicDivisible182Large_universal_of_comp 0 hc g
    have destinationMatches : (candidate23IndexedDivisible182LargeEntry 0).target =
        candidate23ProperQuaternaryInclusionsDest 35 := by decide +kernel
    rw [destinationMatches]
    exact hg
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 6 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 6).target.val = 119 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 6).target = ⟨96 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 5 hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target121 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 2 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 83 hQ hc f hf
  · exact candidate23IndexedGrouped070MediumProperBatch00Target124 hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 84 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 85 hQ hc f hf
  · exact candidate23ClosedTernarySubforms_universal_of_comp 86 hQ hc f hf

end Freely290
