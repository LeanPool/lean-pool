/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25ClosedTernarySubforms
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroProperBatch00
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic

/-! # Candidate 25 compact coset dispatch 03

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch03 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 96 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨96 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedRefinedSmall_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 20 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 20).target.val = 97 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 20).target = ⟨96 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 35 hc f
    have indexMatches : (candidate25IndexedFiveEntry 35).target.val = 98 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 35).target = ⟨96 + 2, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 76 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 36 hc f
    have indexMatches : (candidate25IndexedFiveEntry 36).target.val = 100 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 36).target = ⟨96 + 4, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 37 hc f
    have indexMatches : (candidate25IndexedFiveEntry 37).target.val = 101 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 37).target = ⟨96 + 5, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 0 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 38 hc f
    have indexMatches : (candidate25IndexedFiveEntry 38).target.val = 103 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 38).target = ⟨96 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 39 hc f
    have indexMatches : (candidate25IndexedFiveEntry 39).target.val = 104 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 39).target = ⟨96 + 8, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 3 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 40 hc f
    have indexMatches : (candidate25IndexedFiveEntry 40).target.val = 106 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 40).target = ⟨96 + 10, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 77 hQ hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 4 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 78 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 22 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 22).target.val = 110 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 22).target = ⟨96 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 23 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 23).target.val = 111 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 23).target = ⟨96 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066MicroProperBatch00Target112 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 42 hc f
    have indexMatches : (candidate25IndexedFiveEntry 42).target.val = 113 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 42).target = ⟨96 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 79 hQ hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 1 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 80 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 44 hc f
    have indexMatches : (candidate25IndexedFiveEntry 44).target.val = 117 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 44).target = ⟨96 + 21, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 81 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 82 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 45 hc f
    have indexMatches : (candidate25IndexedFiveEntry 45).target.val = 120 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 45).target = ⟨96 + 24, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 46 hc f
    have indexMatches : (candidate25IndexedFiveEntry 46).target.val = 121 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 46).target = ⟨96 + 25, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 6 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 6 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 47 hc f
    have indexMatches : (candidate25IndexedFiveEntry 47).target.val = 124 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 47).target = ⟨96 + 28, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 48 hc f
    have indexMatches : (candidate25IndexedFiveEntry 48).target.val = 125 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 48).target = ⟨96 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 83 hQ hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 10 hc f hf

end Freely290
