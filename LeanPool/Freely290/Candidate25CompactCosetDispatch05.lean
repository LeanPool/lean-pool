/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible066SmallPublic

/-! # Candidate 25 compact coset dispatch 05

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch05 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 160 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨160 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedRefinedSmall_universal_of_comp 11 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 60 hc f
    have indexMatches : (candidate25IndexedFiveEntry 60).target.val = 161 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 60).target = ⟨160 + 1, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 10 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 61 hc f
    have indexMatches : (candidate25IndexedFiveEntry 61).target.val = 163 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 61).target = ⟨160 + 3, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 33 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 33).target.val = 164 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 33).target = ⟨160 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 13 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 62 hc f
    have indexMatches : (candidate25IndexedFiveEntry 62).target.val = 166 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 62).target = ⟨160 + 6, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 3 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 63 hc f
    have indexMatches : (candidate25IndexedFiveEntry 63).target.val = 168 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 63).target = ⟨160 + 8, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 14 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 64 hc f
    have indexMatches : (candidate25IndexedFiveEntry 64).target.val = 170 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 64).target = ⟨160 + 10, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 1 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 65 hc f
    have indexMatches : (candidate25IndexedFiveEntry 65).target.val = 172 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 65).target = ⟨160 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 66 hc f
    have indexMatches : (candidate25IndexedFiveEntry 66).target.val = 173 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 66).target = ⟨160 + 13, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 15 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 34 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 34).target.val = 175 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 34).target = ⟨160 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 11 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 7 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 67 hc f
    have indexMatches : (candidate25IndexedFiveEntry 67).target.val = 178 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 67).target = ⟨160 + 18, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 4 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 16 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 3 hc f hf
  · exact candidate25IndexedDivisible066Small_universal_of_comp 2 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 2 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 35 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 35).target.val = 184 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 35).target = ⟨160 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 68 hc f
    have indexMatches : (candidate25IndexedFiveEntry 68).target.val = 185 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 68).target = ⟨160 + 25, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 3 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 17 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 69 hc f
    have indexMatches : (candidate25IndexedFiveEntry 69).target.val = 188 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 69).target = ⟨160 + 28, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 18 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 70 hc f
    have indexMatches : (candidate25IndexedFiveEntry 70).target.val = 190 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 70).target = ⟨160 + 30, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 36 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 36).target.val = 191 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 36).target = ⟨160 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
