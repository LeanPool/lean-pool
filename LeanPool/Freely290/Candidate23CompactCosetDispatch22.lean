/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic

/-! # Candidate 23 compact coset dispatch 22

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch22 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 704 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨704 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 66 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 134 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 134).target.val = 705 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 134).target = ⟨704 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 64 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 64).target.val = 706 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 64).target = ⟨704 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 65 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 65).target.val = 707 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 65).target = ⟨704 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 135 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 135).target.val = 708 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 135).target = ⟨704 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Large_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 136 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 136).target.val = 710 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 136).target = ⟨704 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 137 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 137).target.val = 711 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 137).target = ⟨704 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 14 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 66 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 66).target.val = 713 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 66).target = ⟨704 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 67 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 138 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 138).target.val = 715 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 138).target = ⟨704 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 27 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 28 hc f hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 67 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 67).target.val = 719 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 67).target = ⟨704 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 68 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 68).target.val = 720 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 68).target = ⟨704 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 69 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 69).target.val = 721 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 69).target = ⟨704 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 139 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 139).target.val = 722 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 139).target = ⟨704 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 70 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 70).target.val = 723 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 70).target = ⟨704 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 71 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 71).target.val = 724 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 71).target = ⟨704 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 17 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 140 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 140).target.val = 726 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 140).target = ⟨704 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 72 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 72).target.val = 728 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 72).target = ⟨704 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 68 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 141 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 141).target.val = 730 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 141).target = ⟨704 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 73 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 73).target.val = 731 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 73).target = ⟨704 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 142 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 142).target.val = 732 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 142).target = ⟨704 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 74 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 74).target.val = 733 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 74).target = ⟨704 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 69 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 143 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 143).target.val = 735 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 143).target = ⟨704 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
