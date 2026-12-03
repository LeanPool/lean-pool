/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic

/-! # Candidate 25 compact coset dispatch 08

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch08 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 256 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨256 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25CyclicGrouped442Small_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 44 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 44).target.val = 257 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 44).target = ⟨256 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 11 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 5 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 12 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 98 hc f
    have indexMatches : (candidate25IndexedFiveEntry 98).target.val = 261 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 98).target = ⟨256 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 45 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 45).target.val = 263 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 45).target = ⟨256 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 99 hc f
    have indexMatches : (candidate25IndexedFiveEntry 99).target.val = 264 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 99).target = ⟨256 + 8, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 100 hc f
    have indexMatches : (candidate25IndexedFiveEntry 100).target.val = 265 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 100).target = ⟨256 + 9, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 9 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 6 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 101 hc f
    have indexMatches : (candidate25IndexedFiveEntry 101).target.val = 268 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 101).target = ⟨256 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 102 hc f
    have indexMatches : (candidate25IndexedFiveEntry 102).target.val = 269 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 102).target = ⟨256 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 2 hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 1 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 103 hc f
    have indexMatches : (candidate25IndexedFiveEntry 103).target.val = 272 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 103).target = ⟨256 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 104 hc f
    have indexMatches : (candidate25IndexedFiveEntry 104).target.val = 273 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 104).target = ⟨256 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 13 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 7 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 15 hc f hf
  · exact candidate25IndexedGrouped102Large_universal_of_comp 0 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 105 hc f
    have indexMatches : (candidate25IndexedFiveEntry 105).target.val = 278 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 105).target = ⟨256 + 22, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 24 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 14 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 16 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 106 hc f
    have indexMatches : (candidate25IndexedFiveEntry 106).target.val = 282 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 106).target = ⟨256 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 46 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 46).target.val = 283 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 46).target = ⟨256 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 25 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 107 hc f
    have indexMatches : (candidate25IndexedFiveEntry 107).target.val = 285 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 107).target = ⟨256 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 3 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 108 hc f
    have indexMatches : (candidate25IndexedFiveEntry 108).target.val = 287 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 108).target = ⟨256 + 31, hl⟩ from Fin.ext indexMatches]
    exact hf

end Freely290
