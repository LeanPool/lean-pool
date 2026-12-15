/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible066SmallPublic

/-! # Candidate 25 compact coset dispatch 14

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch14 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 448 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨448 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 20 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 166 hc f
    have indexMatches : (candidate25IndexedFiveEntry 166).target.val = 449 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 166).target = ⟨448 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 14 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 28 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 68 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 68).target.val = 452 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 68).target = ⟨448 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 28 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 167 hc f
    have indexMatches : (candidate25IndexedFiveEntry 167).target.val = 454 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 167).target = ⟨448 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 168 hc f
    have indexMatches : (candidate25IndexedFiveEntry 168).target.val = 455 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 168).target = ⟨448 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 7 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 169 hc f
    have indexMatches : (candidate25IndexedFiveEntry 169).target.val = 457 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 169).target = ⟨448 + 9, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 69 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 69).target.val = 459 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 69).target = ⟨448 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 29 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 170 hc f
    have indexMatches : (candidate25IndexedFiveEntry 170).target.val = 461 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 170).target = ⟨448 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 3 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 70 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 70).target.val = 463 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 70).target = ⟨448 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 71 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 71).target.val = 464 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 71).target = ⟨448 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 21 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 171 hc f
    have indexMatches : (candidate25IndexedFiveEntry 171).target.val = 466 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 171).target = ⟨448 + 18, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 20 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 172 hc f
    have indexMatches : (candidate25IndexedFiveEntry 172).target.val = 468 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 172).target = ⟨448 + 20, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 72 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 72).target.val = 469 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 72).target = ⟨448 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 173 hc f
    have indexMatches : (candidate25IndexedFiveEntry 173).target.val = 470 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 173).target = ⟨448 + 22, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 10 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 4 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 30 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 15 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 73 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 73).target.val = 475 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 73).target = ⟨448 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 31 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 74 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 74).target.val = 477 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 74).target = ⟨448 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 22 hc f hf
  · exact candidate25IndexedDivisible066Small_universal_of_comp 4 hc f hf

end Freely290
