/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible066SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic

/-! # Candidate 25 compact coset dispatch 09

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch09 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 288 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨288 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 8 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 109 hc f
    have indexMatches : (candidate25IndexedFiveEntry 109).target.val = 289 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 109).target = ⟨288 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 15 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 16 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 110 hc f
    have indexMatches : (candidate25IndexedFiveEntry 110).target.val = 292 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 110).target = ⟨288 + 4, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 17 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 9 hc f hf
  · exact candidate25IndexedDivisible066Small_universal_of_comp 3 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 47 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 47).target.val = 296 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 47).target = ⟨288 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 48 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 48).target.val = 298 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 48).target = ⟨288 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 111 hc f
    have indexMatches : (candidate25IndexedFiveEntry 111).target.val = 299 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 111).target = ⟨288 + 11, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 49 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 49).target.val = 301 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 49).target = ⟨288 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 7 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 4 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 112 hc f
    have indexMatches : (candidate25IndexedFiveEntry 112).target.val = 304 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 112).target = ⟨288 + 16, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 113 hc f
    have indexMatches : (candidate25IndexedFiveEntry 113).target.val = 305 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 113).target = ⟨288 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 17 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 114 hc f
    have indexMatches : (candidate25IndexedFiveEntry 114).target.val = 307 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 114).target = ⟨288 + 19, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 0 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 115 hc f
    have indexMatches : (candidate25IndexedFiveEntry 115).target.val = 309 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 115).target = ⟨288 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 50 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 50).target.val = 310 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 50).target = ⟨288 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 116 hc f
    have indexMatches : (candidate25IndexedFiveEntry 116).target.val = 311 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 116).target = ⟨288 + 23, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 11 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 18 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 117 hc f
    have indexMatches : (candidate25IndexedFiveEntry 117).target.val = 314 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 117).target = ⟨288 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 51 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 51).target.val = 315 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 51).target = ⟨288 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 118 hc f
    have indexMatches : (candidate25IndexedFiveEntry 118).target.val = 316 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 118).target = ⟨288 + 28, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 7 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 119 hc f
    have indexMatches : (candidate25IndexedFiveEntry 119).target.val = 318 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 119).target = ⟨288 + 30, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 19 hc f hf

end Freely290
