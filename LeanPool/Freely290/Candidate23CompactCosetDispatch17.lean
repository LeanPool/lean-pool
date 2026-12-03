/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23CompactSmallNaturalTargets
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic

/-! # Candidate 23 compact coset dispatch 17

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch17 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 544 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨544 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped238Large_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 14 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 14).target.val = 545 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 14).target = ⟨544 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Large_universal_of_comp 0 hc f hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 7 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 15 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 15).target.val = 548 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 15).target = ⟨544 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 49 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 17 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 98 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 98).target.val = 551 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 98).target = ⟨544 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 16 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 16).target.val = 552 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 16).target = ⟨544 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 17 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 17).target.val = 553 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 17).target = ⟨544 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 99 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 99).target.val = 554 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 99).target = ⟨544 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 18 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 18).target.val = 555 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 18).target = ⟨544 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 50 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 100 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 100).target.val = 557 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 100).target = ⟨544 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 101 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 101).target.val = 558 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 101).target = ⟨544 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 19 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 19).target.val = 559 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 19).target = ⟨544 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 20 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 20).target.val = 560 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 20).target = ⟨544 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 13 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 102 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 102).target.val = 562 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 102).target = ⟨544 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 21 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 21).target.val = 563 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 21).target = ⟨544 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 51 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 103 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 103).target.val = 565 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 103).target = ⟨544 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 22 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 22).target.val = 566 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 22).target = ⟨544 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 3 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 52 hc f hf
  · exact candidate23CompactNatural569_universal_of_comp hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 104 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 104).target.val = 570 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 104).target = ⟨544 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 23 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 23).target.val = 571 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 23).target = ⟨544 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 105 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 105).target.val = 572 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 105).target = ⟨544 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 18 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 106 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 106).target.val = 574 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 106).target = ⟨544 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 23 hc f hf

end Freely290
