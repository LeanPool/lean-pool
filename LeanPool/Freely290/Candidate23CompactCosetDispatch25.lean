/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110LargePublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic

/-! # Candidate 23 compact coset dispatch 25

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch25 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 800 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨800 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 94 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 94).target.val = 800 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 94).target = ⟨800 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 159 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 159).target.val = 801 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 159).target = ⟨800 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 160 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 160).target.val = 803 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 160).target = ⟨800 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 79 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 33 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 95 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 95).target.val = 806 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 95).target = ⟨800 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Large_universal_of_comp 2 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 31 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 161 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 161).target.val = 809 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 161).target = ⟨800 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Large_universal_of_comp 5 hc f hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 18 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 96 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 96).target.val = 812 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 96).target = ⟨800 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 162 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 162).target.val = 813 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 162).target = ⟨800 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 97 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 97).target.val = 814 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 97).target = ⟨800 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 98 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 98).target.val = 815 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 98).target = ⟨800 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 163 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 163).target.val = 816 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 163).target = ⟨800 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 99 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 99).target.val = 817 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 99).target = ⟨800 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CompactNatural818_universal_of_comp hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 164 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 164).target.val = 819 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 164).target = ⟨800 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 34 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 80 hc f hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 100 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 100).target.val = 823 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 100).target = ⟨800 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 165 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 165).target.val = 824 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 165).target = ⟨800 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 101 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 101).target.val = 825 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 101).target = ⟨800 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 32 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 35 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 102 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 102).target.val = 828 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 102).target = ⟨800 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 166 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 166).target.val = 829 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 166).target = ⟨800 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 167 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 167).target.val = 830 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 167).target = ⟨800 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 17 hc f hf

end Freely290
