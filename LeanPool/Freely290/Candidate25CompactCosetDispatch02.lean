/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25ClosedTernarySubforms
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25ClosedSeedInclusions00
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic

/-! # Candidate 25 compact coset dispatch 02

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch02 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 64 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨64 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25ClosedTernarySubforms_universal_of_comp 60 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 61 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 62 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 15 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 15).target.val = 67 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 15).target = ⟨64 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 7 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 63 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 64 hQ hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 8 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 65 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 17 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 17).target.val = 73 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 17).target = ⟨64 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 66 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 67 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 68 hQ hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 1 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 18 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 18).target.val = 78 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 18).target = ⟨64 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 28 hc f
    have indexMatches : (candidate25IndexedFiveEntry 28).target.val = 79 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 28).target = ⟨64 + 15, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 69 hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 70 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 30 hc f
    have indexMatches : (candidate25IndexedFiveEntry 30).target.val = 82 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 30).target = ⟨64 + 18, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 31 hc f
    have indexMatches : (candidate25IndexedFiveEntry 31).target.val = 83 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 31).target = ⟨64 + 19, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedSeedQuadTarget084_universal_of_comp hQ hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 71 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 19 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 19).target.val = 86 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 19).target = ⟨64 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 72 hQ hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 2 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 73 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 33 hc f
    have indexMatches : (candidate25IndexedFiveEntry 33).target.val = 90 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 33).target = ⟨64 + 26, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 74 hQ hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 2 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 34 hc f
    have indexMatches : (candidate25IndexedFiveEntry 34).target.val = 93 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 34).target = ⟨64 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 4 hc f hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 75 hQ hc f hf

end Freely290
