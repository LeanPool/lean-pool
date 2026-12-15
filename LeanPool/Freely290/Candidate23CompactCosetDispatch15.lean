/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic

/-! # Candidate 23 compact coset dispatch 15

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch15 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 480 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨480 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 78 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 78).target.val = 480 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 78).target = ⟨480 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 79 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 79).target.val = 481 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 79).target = ⟨480 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 148 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 148).target.val = 482 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 148).target = ⟨480 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 19 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 80 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 80).target.val = 484 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 80).target = ⟨480 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 149 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 149).target.val = 485 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 149).target = ⟨480 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 41 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 20 hc f hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 10 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 150 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 150).target.val = 489 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 150).target = ⟨480 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 6 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 16 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 151 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 151).target.val = 492 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 151).target = ⟨480 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 42 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 81 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 81).target.val = 494 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 81).target = ⟨480 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 152 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 152).target.val = 495 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 152).target = ⟨480 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 153 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 153).target.val = 496 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 153).target = ⟨480 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 82 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 82).target.val = 497 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 82).target = ⟨480 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 43 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 83 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 83).target.val = 499 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 83).target = ⟨480 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 84 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 84).target.val = 500 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 84).target = ⟨480 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Large_universal_of_comp 3 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 85 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 85).target.val = 502 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 85).target = ⟨480 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 86 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 86).target.val = 503 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 86).target = ⟨480 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 3 hc f hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 4 hc f hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 0 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 0).target.val = 507 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 0).target = ⟨480 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 44 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 1 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 1).target.val = 509 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 1).target = ⟨480 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 2 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 2).target.val = 510 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 2).target = ⟨480 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 87 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 87).target.val = 511 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 87).target = ⟨480 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
