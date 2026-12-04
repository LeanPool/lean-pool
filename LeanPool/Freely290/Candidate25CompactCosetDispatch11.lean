/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic

/-! # Candidate 25 compact coset dispatch 11

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch11 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 352 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨352 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedFive_universal_of_comp 129 hc f
    have indexMatches : (candidate25IndexedFiveEntry 129).target.val = 352 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 129).target = ⟨352 + 0, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 130 hc f
    have indexMatches : (candidate25IndexedFiveEntry 130).target.val = 353 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 130).target = ⟨352 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 131 hc f
    have indexMatches : (candidate25IndexedFiveEntry 131).target.val = 354 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 131).target = ⟨352 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible170Small_universal_of_comp 1 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 21 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 132 hc f
    have indexMatches : (candidate25IndexedFiveEntry 132).target.val = 357 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 132).target = ⟨352 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 133 hc f
    have indexMatches : (candidate25IndexedFiveEntry 133).target.val = 358 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 133).target = ⟨352 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 23 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 12 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 134 hc f
    have indexMatches : (candidate25IndexedFiveEntry 134).target.val = 361 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 134).target = ⟨352 + 9, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 135 hc f
    have indexMatches : (candidate25IndexedFiveEntry 135).target.val = 362 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 135).target = ⟨352 + 10, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 56 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 56).target.val = 363 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 56).target = ⟨352 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 22 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 136 hc f
    have indexMatches : (candidate25IndexedFiveEntry 136).target.val = 365 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 136).target = ⟨352 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 5 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 14 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 57 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 57).target.val = 369 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 57).target = ⟨352 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 1 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 137 hc f
    have indexMatches : (candidate25IndexedFiveEntry 137).target.val = 371 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 137).target = ⟨352 + 19, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 138 hc f
    have indexMatches : (candidate25IndexedFiveEntry 138).target.val = 372 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 138).target = ⟨352 + 20, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 16 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 58 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 58).target.val = 374 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 58).target = ⟨352 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 139 hc f
    have indexMatches : (candidate25IndexedFiveEntry 139).target.val = 375 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 139).target = ⟨352 + 23, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 140 hc f
    have indexMatches : (candidate25IndexedFiveEntry 140).target.val = 376 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 140).target = ⟨352 + 24, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 59 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 59).target.val = 377 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 59).target = ⟨352 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 141 hc f
    have indexMatches : (candidate25IndexedFiveEntry 141).target.val = 378 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 141).target = ⟨352 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 142 hc f
    have indexMatches : (candidate25IndexedFiveEntry 142).target.val = 379 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 142).target = ⟨352 + 27, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 15 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 143 hc f
    have indexMatches : (candidate25IndexedFiveEntry 143).target.val = 381 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 143).target = ⟨352 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 24 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 6 hc f hf

end Freely290
