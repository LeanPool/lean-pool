/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic

/-! # Candidate 25 compact coset dispatch 12

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch12 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 384 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨384 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 23 hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 2 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 144 hc f
    have indexMatches : (candidate25IndexedFiveEntry 144).target.val = 386 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 144).target = ⟨384 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 24 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 17 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 145 hc f
    have indexMatches : (candidate25IndexedFiveEntry 145).target.val = 389 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 145).target = ⟨384 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 3 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 18 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 7 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 25 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 146 hc f
    have indexMatches : (candidate25IndexedFiveEntry 146).target.val = 394 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 146).target = ⟨384 + 10, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 60 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 60).target.val = 395 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 60).target = ⟨384 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 147 hc f
    have indexMatches : (candidate25IndexedFiveEntry 147).target.val = 396 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 147).target = ⟨384 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 148 hc f
    have indexMatches : (candidate25IndexedFiveEntry 148).target.val = 397 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 148).target = ⟨384 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 16 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 149 hc f
    have indexMatches : (candidate25IndexedFiveEntry 149).target.val = 399 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 149).target = ⟨384 + 15, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 150 hc f
    have indexMatches : (candidate25IndexedFiveEntry 150).target.val = 400 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 150).target = ⟨384 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 25 hc f hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 2 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 151 hc f
    have indexMatches : (candidate25IndexedFiveEntry 151).target.val = 403 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 151).target = ⟨384 + 19, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 152 hc f
    have indexMatches : (candidate25IndexedFiveEntry 152).target.val = 404 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 152).target = ⟨384 + 20, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 27 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 17 hc f hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 1 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 61 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 61).target.val = 408 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 61).target = ⟨384 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 2 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 153 hc f
    have indexMatches : (candidate25IndexedFiveEntry 153).target.val = 410 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 153).target = ⟨384 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 62 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 62).target.val = 411 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 62).target = ⟨384 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 18 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 154 hc f
    have indexMatches : (candidate25IndexedFiveEntry 154).target.val = 413 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 154).target = ⟨384 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 155 hc f
    have indexMatches : (candidate25IndexedFiveEntry 155).target.val = 414 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 155).target = ⟨384 + 30, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 13 hc f hf

end Freely290
