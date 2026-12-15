/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible070SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23IndexedGrouped110LargePublic

/-! # Candidate 23 compact coset dispatch 09

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch09 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 288 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨288 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped110Small_universal_of_comp 11 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 7 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 34 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 88 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 88).target.val = 291 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 88).target = ⟨288 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 18 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 54 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 89 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 89).target.val = 294 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 89).target = ⟨288 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 12 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 36 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 36).target.val = 296 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 36).target = ⟨288 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 13 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 90 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 90).target.val = 298 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 90).target = ⟨288 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 37 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 37).target.val = 299 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 37).target = ⟨288 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 55 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 91 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 91).target.val = 301 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 91).target = ⟨288 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 19 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 92 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 92).target.val = 304 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 92).target = ⟨288 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 93 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 93).target.val = 305 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 93).target = ⟨288 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 35 hc f hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 36 hc f hf
  · exact candidate23IndexedDivisible070Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 38 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 38).target.val = 309 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 38).target = ⟨288 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 37 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 39 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 39).target.val = 311 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 39).target = ⟨288 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 40 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 40).target.val = 312 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 40).target = ⟨288 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 41 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 41).target.val = 314 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 41).target = ⟨288 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 56 hc f hf
  · exact candidate23CompactNatural316_universal_of_comp hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 94 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 94).target.val = 317 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 94).target = ⟨288 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Large_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 42 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 42).target.val = 319 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 42).target = ⟨288 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
