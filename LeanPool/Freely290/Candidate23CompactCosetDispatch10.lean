/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MicroPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic

/-! # Candidate 23 compact coset dispatch 10

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch10 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 320 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨320 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 95 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 95).target.val = 320 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 95).target = ⟨320 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 96 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 96).target.val = 321 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 96).target = ⟨320 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 57 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 20 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 43 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 43).target.val = 324 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 43).target = ⟨320 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 97 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 97).target.val = 325 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 97).target = ⟨320 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 38 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 44 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 44).target.val = 327 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 44).target = ⟨320 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 98 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 98).target.val = 328 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 98).target = ⟨320 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 99 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 99).target.val = 329 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 99).target = ⟨320 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 45 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 45).target.val = 330 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 45).target = ⟨320 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 46 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 46).target.val = 332 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 46).target = ⟨320 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 39 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 47 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 47).target.val = 334 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 47).target = ⟨320 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 100 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 100).target.val = 335 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 100).target = ⟨320 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Micro_universal_of_comp 40 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 21 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 48 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 48).target.val = 338 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 48).target = ⟨320 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 101 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 101).target.val = 340 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 101).target = ⟨320 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 14 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 102 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 102).target.val = 342 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 102).target = ⟨320 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 103 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 103).target.val = 343 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 103).target = ⟨320 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 49 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 49).target.val = 344 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 49).target = ⟨320 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 104 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 104).target.val = 345 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 104).target = ⟨320 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 105 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 105).target.val = 346 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 105).target = ⟨320 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 7 hc f hf
  · exact candidate23IndexedGrouped070Micro_universal_of_comp 58 hc f hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 106 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 106).target.val = 350 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 106).target = ⟨320 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 22 hc f hf

end Freely290
