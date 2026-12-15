/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicSlices560
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic

/-! # Candidate 25 compact coset dispatch 17

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch17 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 544 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨544 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedFive_universal_of_comp 187 hc f
    have indexMatches : (candidate25IndexedFiveEntry 187).target.val = 544 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 187).target = ⟨544 + 0, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 95 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 95).target.val = 545 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 95).target = ⟨544 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 96 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 96).target.val = 547 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 96).target = ⟨544 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 97 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 97).target.val = 548 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 97).target = ⟨544 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 33 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 9 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 98 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 98).target.val = 551 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 98).target = ⟨544 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 99 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 99).target.val = 552 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 99).target = ⟨544 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 37 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 34 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 100 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 100).target.val = 555 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 100).target = ⟨544 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 26 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 25 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 101 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 101).target.val = 558 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 101).target = ⟨544 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 38 hc f hf
  · exact candidate25CyclicSlices560_universal_of_comp hc f hf
  · apply candidate25IndexedFive_universal_of_comp 188 hc f
    have indexMatches : (candidate25IndexedFiveEntry 188).target.val = 561 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 188).target = ⟨544 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 102 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 102).target.val = 562 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 102).target = ⟨544 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 16 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 103 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 103).target.val = 564 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 103).target = ⟨544 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 104 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 104).target.val = 565 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 104).target = ⟨544 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 105 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 105).target.val = 566 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 105).target = ⟨544 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 39 hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 106 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 106).target.val = 569 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 106).target = ⟨544 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 189 hc f
    have indexMatches : (candidate25IndexedFiveEntry 189).target.val = 570 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 189).target = ⟨544 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 190 hc f
    have indexMatches : (candidate25IndexedFiveEntry 190).target.val = 571 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 190).target = ⟨544 + 27, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 31 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 107 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 107).target.val = 573 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 107).target = ⟨544 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 27 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 32 hc f hf

end Freely290
