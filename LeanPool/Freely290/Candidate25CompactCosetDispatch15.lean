/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic

/-! # Candidate 25 compact coset dispatch 15

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch15 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 480 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨480 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 75 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 75).target.val = 480 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 75).target = ⟨480 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 10 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 174 hc f
    have indexMatches : (candidate25IndexedFiveEntry 174).target.val = 482 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 174).target = ⟨480 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 76 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 76).target.val = 483 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 76).target = ⟨480 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 21 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 175 hc f
    have indexMatches : (candidate25IndexedFiveEntry 175).target.val = 485 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 175).target = ⟨480 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 77 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 77).target.val = 486 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 77).target = ⟨480 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 176 hc f
    have indexMatches : (candidate25IndexedFiveEntry 176).target.val = 487 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 176).target = ⟨480 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 30 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 78 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 78).target.val = 489 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 78).target = ⟨480 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 4 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 32 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 177 hc f
    have indexMatches : (candidate25IndexedFiveEntry 177).target.val = 492 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 177).target = ⟨480 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 11 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 79 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 79).target.val = 494 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 79).target = ⟨480 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 33 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 178 hc f
    have indexMatches : (candidate25IndexedFiveEntry 178).target.val = 496 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 178).target = ⟨480 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 29 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 31 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 80 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 80).target.val = 499 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 80).target = ⟨480 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 22 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 179 hc f
    have indexMatches : (candidate25IndexedFiveEntry 179).target.val = 501 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 179).target = ⟨480 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 81 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 81).target.val = 502 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 81).target = ⟨480 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 82 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 82).target.val = 503 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 82).target = ⟨480 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 4 hc f hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 11 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 83 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 83).target.val = 506 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 83).target = ⟨480 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 180 hc f
    have indexMatches : (candidate25IndexedFiveEntry 180).target.val = 507 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 180).target = ⟨480 + 27, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 84 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 84).target.val = 508 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 84).target = ⟨480 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 181 hc f
    have indexMatches : (candidate25IndexedFiveEntry 181).target.val = 509 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 181).target = ⟨480 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 85 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 85).target.val = 510 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 85).target = ⟨480 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 23 hc f hf

end Freely290
