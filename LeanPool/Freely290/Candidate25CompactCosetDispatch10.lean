/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicDivisible238LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicSlices350
public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic

/-! # Candidate 25 compact coset dispatch 10

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch10 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 320 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨320 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedFive_universal_of_comp 120 hc f
    have indexMatches : (candidate25IndexedFiveEntry 120).target.val = 320 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 120).target = ⟨320 + 0, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 121 hc f
    have indexMatches : (candidate25IndexedFiveEntry 121).target.val = 321 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 121).target = ⟨320 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Large_universal_of_comp 1 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 18 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 52 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 52).target.val = 324 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 52).target = ⟨320 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 11 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 122 hc f
    have indexMatches : (candidate25IndexedFiveEntry 122).target.val = 326 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 122).target = ⟨320 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 53 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 53).target.val = 327 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 53).target = ⟨320 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 20 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 54 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 54).target.val = 329 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 54).target = ⟨320 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible238Large_universal_of_comp 0 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 21 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 19 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 123 hc f
    have indexMatches : (candidate25IndexedFiveEntry 123).target.val = 333 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 123).target = ⟨320 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 22 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 0 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 124 hc f
    have indexMatches : (candidate25IndexedFiveEntry 124).target.val = 336 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 124).target = ⟨320 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 6 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 125 hc f
    have indexMatches : (candidate25IndexedFiveEntry 125).target.val = 338 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 125).target = ⟨320 + 18, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 12 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 126 hc f
    have indexMatches : (candidate25IndexedFiveEntry 126).target.val = 340 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 126).target = ⟨320 + 20, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 26 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 55 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 55).target.val = 342 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 55).target = ⟨320 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 127 hc f
    have indexMatches : (candidate25IndexedFiveEntry 127).target.val = 343 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 127).target = ⟨320 + 23, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 13 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 8 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 15 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 128 hc f
    have indexMatches : (candidate25IndexedFiveEntry 128).target.val = 347 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 128).target = ⟨320 + 27, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 1 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 20 hc f hf
  · exact candidate25CyclicSlices350_universal_of_comp hc f hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 0 hc f hf

end Freely290
