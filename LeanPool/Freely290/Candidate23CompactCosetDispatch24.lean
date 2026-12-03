/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238LargePublic

/-! # Candidate 23 compact coset dispatch 24

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch24 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 768 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨768 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 150 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 150).target.val = 768 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 150).target = ⟨768 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 151 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 151).target.val = 769 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 151).target = ⟨768 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 152 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 152).target.val = 770 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 152).target = ⟨768 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 86 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 86).target.val = 771 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 86).target = ⟨768 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 153 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 153).target.val = 772 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 153).target = ⟨768 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 154 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 154).target.val = 773 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 154).target = ⟨768 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 87 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 87).target.val = 774 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 87).target = ⟨768 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 75 hc f hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 88 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 88).target.val = 777 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 88).target = ⟨768 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 89 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 89).target.val = 778 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 89).target = ⟨768 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 76 hc f hf
  · exact candidate23IndexedDivisible070Large_universal_of_comp 1 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 30 hc f hf
  · exact candidate23IndexedGrouped138Large_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 155 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 155).target.val = 784 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 155).target = ⟨768 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 8 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 16 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 156 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 156).target.val = 787 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 156).target = ⟨768 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 90 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 90).target.val = 789 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 90).target = ⟨768 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 13 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 157 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 157).target.val = 791 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 157).target = ⟨768 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 91 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 91).target.val = 792 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 91).target = ⟨768 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 32 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 77 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 158 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 158).target.val = 795 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 158).target = ⟨768 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 92 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 92).target.val = 796 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 92).target = ⟨768 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 78 hc f hf
  · exact candidate23CyclicGrouped238Large_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 93 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 93).target.val = 799 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 93).target = ⟨768 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
