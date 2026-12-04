/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic

/-! # Candidate 23 compact coset dispatch 21

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch21 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 672 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨672 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 55 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 55).target.val = 672 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 55).target = ⟨672 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 63 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 127 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 127).target.val = 674 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 127).target = ⟨672 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 128 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 128).target.val = 675 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 128).target = ⟨672 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 56 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 56).target.val = 676 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 56).target = ⟨672 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 129 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 129).target.val = 677 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 129).target = ⟨672 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 57 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 57).target.val = 679 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 57).target = ⟨672 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 11 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 24 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 58 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 58).target.val = 682 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 58).target = ⟨672 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 59 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 59).target.val = 683 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 59).target = ⟨672 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 130 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 130).target.val = 685 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 130).target = ⟨672 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 8 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 25 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 64 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 30 hc f hf
  · exact candidate23CyclicGrouped238Large_universal_of_comp 1 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 65 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 131 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 131).target.val = 692 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 131).target = ⟨672 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 132 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 132).target.val = 693 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 132).target = ⟨672 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CompactNatural694_universal_of_comp hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 60 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 60).target.val = 695 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 60).target = ⟨672 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 133 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 133).target.val = 696 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 133).target = ⟨672 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 61 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 61).target.val = 698 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 61).target = ⟨672 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 62 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 62).target.val = 699 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 62).target = ⟨672 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 13 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 26 hc f hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 63 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 63).target.val = 703 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 63).target = ⟨672 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
