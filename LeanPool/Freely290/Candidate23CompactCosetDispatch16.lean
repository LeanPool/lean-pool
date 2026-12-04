/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPublic
public import LeanPool.Freely290.Candidate23FullUpgradeTargetProof534
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic

/-! # Candidate 23 compact coset dispatch 16

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch16 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 512 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨512 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 88 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 88).target.val = 512 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 88).target = ⟨512 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 21 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 3 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 3).target.val = 514 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 3).target = ⟨512 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 89 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 89).target.val = 515 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 89).target = ⟨512 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped494Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 4 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 4).target.val = 517 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 4).target = ⟨512 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 5 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 5).target.val = 518 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 5).target = ⟨512 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 45 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 90 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 90).target.val = 520 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 90).target = ⟨512 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 91 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 91).target.val = 521 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 91).target = ⟨512 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 46 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 92 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 92).target.val = 523 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 92).target = ⟨512 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 6 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 6).target.val = 524 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 6).target = ⟨512 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 93 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 93).target.val = 525 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 93).target = ⟨512 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 2 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 94 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 94).target.val = 527 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 94).target = ⟨512 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 95 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 95).target.val = 528 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 95).target = ⟨512 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible054Small_universal_of_comp 5 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 7 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 7).target.val = 530 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 7).target = ⟨512 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 96 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 96).target.val = 531 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 96).target = ⟨512 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 8 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 8).target.val = 532 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 8).target = ⟨512 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 9 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 9).target.val = 533 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 9).target = ⟨512 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23FullUpgradeQuadTarget534_universal_of_comp hQ hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 10 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 10).target.val = 535 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 10).target = ⟨512 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 11 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 11).target.val = 536 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 11).target = ⟨512 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 47 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 22 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 12 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 12).target.val = 540 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 12).target = ⟨512 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 97 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 97).target.val = 541 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 97).target = ⟨512 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 48 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 13 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 13).target.val = 543 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 13).target = ⟨512 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
