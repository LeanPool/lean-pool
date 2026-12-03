/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible154SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped154LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic

/-! # Candidate 23 compact coset dispatch 18

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch18 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 576 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨576 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 24 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 24).target.val = 576 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 24).target = ⟨576 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 107 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 107).target.val = 577 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 107).target = ⟨576 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 25 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 25).target.val = 579 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 25).target = ⟨576 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 53 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 19 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 26 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 26).target.val = 582 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 26).target = ⟨576 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 54 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 55 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 27 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 27).target.val = 585 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 27).target = ⟨576 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 108 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 108).target.val = 586 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 108).target = ⟨576 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 109 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 109).target.val = 587 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 109).target = ⟨576 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 28 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 28).target.val = 588 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 28).target = ⟨576 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 29 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 29).target.val = 589 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 29).target = ⟨576 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 110 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 110).target.val = 590 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 110).target = ⟨576 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 24 hc f hf
  · exact candidate23IndexedDivisible154Small_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 111 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 111).target.val = 593 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 111).target = ⟨576 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 112 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 112).target.val = 594 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 112).target = ⟨576 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 20 hc f hf
  · exact candidate23IndexedGrouped154Large_universal_of_comp 0 hc f hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 113 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 113).target.val = 598 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 113).target = ⟨576 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 21 hc f hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 14 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 30 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 30).target.val = 601 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 30).target = ⟨576 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 114 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 114).target.val = 602 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 114).target = ⟨576 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Large_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 31 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 31).target.val = 604 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 31).target = ⟨576 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 32 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 32).target.val = 605 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 32).target = ⟨576 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 3 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 7 hc f hf

end Freely290
