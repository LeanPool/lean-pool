/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic

/-! # Candidate 25 compact coset dispatch 06

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch06 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 192 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨192 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedFive_universal_of_comp 71 hc f
    have indexMatches : (candidate25IndexedFiveEntry 71).target.val = 192 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 71).target = ⟨192 + 0, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Large_universal_of_comp 0 hc f hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 5 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 72 hc f
    have indexMatches : (candidate25IndexedFiveEntry 72).target.val = 195 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 72).target = ⟨192 + 3, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 37 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 37).target.val = 196 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 37).target = ⟨192 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 19 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 4 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 73 hc f
    have indexMatches : (candidate25IndexedFiveEntry 73).target.val = 199 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 73).target = ⟨192 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 20 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 38 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 38).target.val = 201 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 38).target = ⟨192 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 21 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 5 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 74 hc f
    have indexMatches : (candidate25IndexedFiveEntry 74).target.val = 204 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 74).target = ⟨192 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 75 hc f
    have indexMatches : (candidate25IndexedFiveEntry 75).target.val = 205 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 75).target = ⟨192 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 76 hc f
    have indexMatches : (candidate25IndexedFiveEntry 76).target.val = 206 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 76).target = ⟨192 + 14, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 0 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 12 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 77 hc f
    have indexMatches : (candidate25IndexedFiveEntry 77).target.val = 209 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 77).target = ⟨192 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 78 hc f
    have indexMatches : (candidate25IndexedFiveEntry 78).target.val = 210 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 78).target = ⟨192 + 18, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 4 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 79 hc f
    have indexMatches : (candidate25IndexedFiveEntry 79).target.val = 212 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 79).target = ⟨192 + 20, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 80 hc f
    have indexMatches : (candidate25IndexedFiveEntry 80).target.val = 213 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 80).target = ⟨192 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 12 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 39 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 39).target.val = 215 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 39).target = ⟨192 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 81 hc f
    have indexMatches : (candidate25IndexedFiveEntry 81).target.val = 216 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 81).target = ⟨192 + 24, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 40 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 40).target.val = 218 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 40).target = ⟨192 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 7 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 4 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 13 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 82 hc f
    have indexMatches : (candidate25IndexedFiveEntry 82).target.val = 222 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 82).target = ⟨192 + 30, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 83 hc f
    have indexMatches : (candidate25IndexedFiveEntry 83).target.val = 223 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 83).target = ⟨192 + 31, hl⟩ from Fin.ext indexMatches]
    exact hf

end Freely290
