/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426LargePublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic

/-! # Candidate 25 compact coset dispatch 16

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch16 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 512 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨512 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25CyclicGrouped238Large_universal_of_comp 3 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 182 hc f
    have indexMatches : (candidate25IndexedFiveEntry 182).target.val = 513 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 182).target = ⟨512 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 23 hc f hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 86 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 86).target.val = 516 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 86).target = ⟨512 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 34 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 5 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 87 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 87).target.val = 519 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 87).target = ⟨512 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 88 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 88).target.val = 520 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 88).target = ⟨512 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Large_universal_of_comp 0 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 24 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 183 hc f
    have indexMatches : (candidate25IndexedFiveEntry 183).target.val = 523 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 183).target = ⟨512 + 11, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 89 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 89).target.val = 524 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 89).target = ⟨512 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 25 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 184 hc f
    have indexMatches : (candidate25IndexedFiveEntry 184).target.val = 526 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 184).target = ⟨512 + 14, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 90 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 90).target.val = 527 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 90).target = ⟨512 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 32 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 185 hc f
    have indexMatches : (candidate25IndexedFiveEntry 185).target.val = 529 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 185).target = ⟨512 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 91 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 91).target.val = 530 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 91).target = ⟨512 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 30 hc f hf
  · exact candidate25CyclicGrouped1426Large_universal_of_comp 1 hc f hf
  · exact candidate25CyclicDivisible170Large_universal_of_comp 1 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 92 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 92).target.val = 534 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 92).target = ⟨512 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 9 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 35 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 186 hc f
    have indexMatches : (candidate25IndexedFiveEntry 186).target.val = 537 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 186).target = ⟨512 + 25, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 5 hc f hf
  · exact candidate25IndexedGrouped066Large_universal_of_comp 1 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 24 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 93 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 93).target.val = 541 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 93).target = ⟨512 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 94 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 94).target.val = 542 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 94).target = ⟨512 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 36 hc f hf

end Freely290
