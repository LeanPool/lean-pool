/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic

/-! # Candidate 25 compact coset dispatch 07

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch07 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 224 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨224 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25CyclicGrouped442Small_universal_of_comp 5 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 13 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 84 hc f
    have indexMatches : (candidate25IndexedFiveEntry 84).target.val = 226 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 84).target = ⟨224 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 85 hc f
    have indexMatches : (candidate25IndexedFiveEntry 85).target.val = 227 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 85).target = ⟨224 + 3, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 14 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 86 hc f
    have indexMatches : (candidate25IndexedFiveEntry 86).target.val = 229 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 86).target = ⟨224 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 87 hc f
    have indexMatches : (candidate25IndexedFiveEntry 87).target.val = 230 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 87).target = ⟨224 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 41 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 41).target.val = 231 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 41).target = ⟨224 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 88 hc f
    have indexMatches : (candidate25IndexedFiveEntry 88).target.val = 232 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 88).target = ⟨224 + 8, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 8 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 9 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 22 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 8 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 89 hc f
    have indexMatches : (candidate25IndexedFiveEntry 89).target.val = 237 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 89).target = ⟨224 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 23 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 0 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 90 hc f
    have indexMatches : (candidate25IndexedFiveEntry 90).target.val = 240 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 90).target = ⟨224 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible170Large_universal_of_comp 0 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 5 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 10 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 5 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 91 hc f
    have indexMatches : (candidate25IndexedFiveEntry 91).target.val = 245 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 91).target = ⟨224 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 1 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 92 hc f
    have indexMatches : (candidate25IndexedFiveEntry 92).target.val = 247 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 92).target = ⟨224 + 23, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 93 hc f
    have indexMatches : (candidate25IndexedFiveEntry 93).target.val = 248 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 93).target = ⟨224 + 24, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 42 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 42).target.val = 249 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 42).target = ⟨224 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 94 hc f
    have indexMatches : (candidate25IndexedFiveEntry 94).target.val = 250 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 94).target = ⟨224 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 95 hc f
    have indexMatches : (candidate25IndexedFiveEntry 95).target.val = 251 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 95).target = ⟨224 + 27, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 43 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 43).target.val = 252 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 43).target = ⟨224 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 14 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 96 hc f
    have indexMatches : (candidate25IndexedFiveEntry 96).target.val = 254 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 96).target = ⟨224 + 30, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 97 hc f
    have indexMatches : (candidate25IndexedFiveEntry 97).target.val = 255 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 97).target = ⟨224 + 31, hl⟩ from Fin.ext indexMatches]
    exact hf

end Freely290
