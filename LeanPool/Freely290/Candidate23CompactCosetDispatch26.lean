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
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic

/-! # Candidate 23 compact coset dispatch 26

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch26 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 832 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨832 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 103 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 103).target.val = 832 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 103).target = ⟨832 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 104 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 104).target.val = 833 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 104).target = ⟨832 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 81 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 168 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 168).target.val = 835 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 168).target = ⟨832 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 169 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 169).target.val = 836 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 169).target = ⟨832 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 105 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 105).target.val = 837 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 105).target = ⟨832 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 106 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 106).target.val = 838 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 106).target = ⟨832 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 20 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 82 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 107 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 107).target.val = 841 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 107).target = ⟨832 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 170 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 170).target.val = 842 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 170).target = ⟨832 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 108 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 108).target.val = 844 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 108).target = ⟨832 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 171 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 171).target.val = 845 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 171).target = ⟨832 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 172 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 172).target.val = 846 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 172).target = ⟨832 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 10 hc f hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 109 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 109).target.val = 849 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 109).target = ⟨832 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 83 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 173 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 173).target.val = 851 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 173).target = ⟨832 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Large_universal_of_comp 2 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 84 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 110 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 110).target.val = 854 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 110).target = ⟨832 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 85 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 174 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 174).target.val = 856 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 174).target = ⟨832 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 111 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 111).target.val = 857 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 111).target = ⟨832 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 175 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 175).target.val = 858 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 175).target = ⟨832 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 11 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 36 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 112 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 112).target.val = 861 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 112).target = ⟨832 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 86 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 14 hc f hf

end Freely290
