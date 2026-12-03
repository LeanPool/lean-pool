/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedDivisible138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic

/-! # Candidate 23 compact coset dispatch 23

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch23 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 736 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨736 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 75 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 75).target.val = 736 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 75).target = ⟨736 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 144 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 144).target.val = 737 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 144).target = ⟨736 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Large_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 145 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 145).target.val = 739 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 145).target = ⟨736 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 76 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 76).target.val = 740 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 76).target = ⟨736 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 77 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 77).target.val = 741 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 77).target = ⟨736 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Large_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 78 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 78).target.val = 743 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 78).target = ⟨736 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 146 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 146).target.val = 744 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 146).target = ⟨736 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 147 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 147).target.val = 745 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 147).target = ⟨736 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 79 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 79).target.val = 747 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 79).target = ⟨736 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 80 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 80).target.val = 748 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 80).target = ⟨736 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible138Small_universal_of_comp 1 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 70 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 81 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 81).target.val = 751 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 81).target = ⟨736 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 7 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 29 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 82 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 82).target.val = 754 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 82).target = ⟨736 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 148 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 148).target.val = 755 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 148).target = ⟨736 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 71 hc f hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 9 hc f hf
  · exact candidate23CyclicGrouped238Large_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 83 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 83).target.val = 759 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 83).target = ⟨736 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 72 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 149 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 149).target.val = 761 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 149).target = ⟨736 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 15 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 73 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 84 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 84).target.val = 764 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 84).target = ⟨736 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 74 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 31 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 85 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 85).target.val = 767 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 85).target = ⟨736 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
