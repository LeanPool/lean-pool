/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped182LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped138SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic

/-! # Candidate 23 compact coset dispatch 19

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch19 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 608 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨608 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped182Large_universal_of_comp 4 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 33 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 33).target.val = 609 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 33).target = ⟨608 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 34 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 34).target.val = 611 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 34).target = ⟨608 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 35 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 35).target.val = 612 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 35).target = ⟨608 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 56 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 115 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 115).target.val = 614 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 115).target = ⟨608 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 116 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 116).target.val = 615 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 116).target = ⟨608 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 25 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 36 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 36).target.val = 617 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 36).target = ⟨608 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 117 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 117).target.val = 618 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 117).target = ⟨608 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 118 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 118).target.val = 619 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 118).target = ⟨608 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 11 hc f hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 6 hc f hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 37 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 37).target.val = 623 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 37).target = ⟨608 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 7 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 38 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 38).target.val = 625 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 38).target = ⟨608 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 39 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 39).target.val = 626 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 39).target = ⟨608 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 119 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 119).target.val = 627 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 119).target = ⟨608 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 40 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 40).target.val = 628 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 40).target = ⟨608 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 41 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 41).target.val = 629 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 41).target = ⟨608 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 15 hc f hf
  · exact candidate23IndexedGrouped138Small_universal_of_comp 9 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 120 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 120).target.val = 632 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 120).target = ⟨608 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 42 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 42).target.val = 633 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 42).target = ⟨608 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 121 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 121).target.val = 634 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 121).target = ⟨608 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 122 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 122).target.val = 635 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 122).target = ⟨608 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 43 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 43).target.val = 636 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 43).target = ⟨608 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 123 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 123).target.val = 637 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 123).target = ⟨608 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 44 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 44).target.val = 638 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 44).target = ⟨608 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 57 hc f hf

end Freely290
