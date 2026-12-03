/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MicroPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23CyclicDivisible182LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped238SmallPublic

/-! # Candidate 23 compact coset dispatch 14

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch14 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 448 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨448 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 36 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 137 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 137).target.val = 449 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 137).target = ⟨448 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 69 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 69).target.val = 450 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 69).target = ⟨448 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 138 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 138).target.val = 451 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 138).target = ⟨448 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 70 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 70).target.val = 452 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 70).target = ⟨448 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped070Large_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 139 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 139).target.val = 454 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 139).target = ⟨448 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 37 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 71 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 71).target.val = 456 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 71).target = ⟨448 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 15 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 140 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 140).target.val = 458 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 140).target = ⟨448 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 141 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 141).target.val = 459 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 141).target = ⟨448 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 72 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 72).target.val = 460 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 72).target = ⟨448 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 142 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 142).target.val = 461 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 142).target = ⟨448 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 1 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 73 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 73).target.val = 463 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 73).target = ⟨448 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 74 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 74).target.val = 464 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 74).target = ⟨448 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 143 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 143).target.val = 465 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 143).target = ⟨448 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 144 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 144).target.val = 466 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 144).target = ⟨448 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 11 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 38 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 145 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 145).target.val = 469 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 145).target = ⟨448 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 18 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 75 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 75).target.val = 471 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 75).target = ⟨448 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 146 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 146).target.val = 472 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 146).target = ⟨448 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 39 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 76 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 76).target.val = 474 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 76).target = ⟨448 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicDivisible182Large_universal_of_comp 0 hc f hf
  · exact candidate23CyclicGrouped238Small_universal_of_comp 6 hc f hf
  · apply candidate23IndexedGrouped054Micro_universal_of_comp 147 hc f
    have indexMatches : (candidate23IndexedGrouped054MicroEntry 147).target.val = 477 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MicroEntry 147).target = ⟨448 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 40 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 77 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 77).target.val = 479 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 77).target = ⟨448 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
