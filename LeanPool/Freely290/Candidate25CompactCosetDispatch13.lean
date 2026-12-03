/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25CyclicDivisible238LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic

/-! # Candidate 25 compact coset dispatch 13

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch13 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 416 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨416 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25CyclicGrouped310Small_universal_of_comp 9 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 156 hc f
    have indexMatches : (candidate25IndexedFiveEntry 156).target.val = 417 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 156).target = ⟨416 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 157 hc f
    have indexMatches : (candidate25IndexedFiveEntry 157).target.val = 418 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 157).target = ⟨416 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 19 hc f hf
  · exact candidate25CyclicDivisible170Small_universal_of_comp 2 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 158 hc f
    have indexMatches : (candidate25IndexedFiveEntry 158).target.val = 421 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 158).target = ⟨416 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 159 hc f
    have indexMatches : (candidate25IndexedFiveEntry 159).target.val = 422 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 159).target = ⟨416 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 160 hc f
    have indexMatches : (candidate25IndexedFiveEntry 160).target.val = 423 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 160).target = ⟨416 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 8 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 26 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 63 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 63).target.val = 426 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 63).target = ⟨416 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 7 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 161 hc f
    have indexMatches : (candidate25IndexedFiveEntry 161).target.val = 428 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 161).target = ⟨416 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 3 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 27 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 64 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 64).target.val = 431 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 64).target = ⟨416 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 162 hc f
    have indexMatches : (candidate25IndexedFiveEntry 162).target.val = 432 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 162).target = ⟨416 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 26 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 27 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 163 hc f
    have indexMatches : (candidate25IndexedFiveEntry 163).target.val = 435 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 163).target = ⟨416 + 19, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 65 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 65).target.val = 436 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 65).target = ⟨416 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 164 hc f
    have indexMatches : (candidate25IndexedFiveEntry 164).target.val = 437 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 164).target = ⟨416 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 28 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 165 hc f
    have indexMatches : (candidate25IndexedFiveEntry 165).target.val = 439 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 165).target = ⟨416 + 23, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 9 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 66 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 66).target.val = 442 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 66).target = ⟨416 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 67 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 67).target.val = 443 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 67).target = ⟨416 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 2 hc f hf
  · exact candidate25CyclicDivisible238Large_universal_of_comp 1 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 19 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 29 hc f hf

end Freely290
