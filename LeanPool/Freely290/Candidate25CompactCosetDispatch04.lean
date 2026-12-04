/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25ClosedTernarySubforms
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedFivePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25ProperQuaternaryInclusions
public import LeanPool.Freely290.Candidate25CyclicSlices622

/-! # Candidate 25 compact coset dispatch 04

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch04 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 128 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨128 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25ClosedTernarySubforms_universal_of_comp 84 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 26 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 26).target.val = 129 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 26).target = ⟨128 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 85 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 50 hc f
    have indexMatches : (candidate25IndexedFiveEntry 50).target.val = 131 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 50).target = ⟨128 + 3, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 4 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 27 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 27).target.val = 133 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 27).target = ⟨128 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 8 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 51 hc f
    have indexMatches : (candidate25IndexedFiveEntry 51).target.val = 135 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 51).target = ⟨128 + 7, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 2 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 3 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 52 hc f
    have indexMatches : (candidate25IndexedFiveEntry 52).target.val = 138 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 52).target = ⟨128 + 10, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 86 hQ hc f hf
  · apply candidate25IndexedFive_universal_of_comp 53 hc f
    have indexMatches : (candidate25IndexedFiveEntry 53).target.val = 140 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 53).target = ⟨128 + 12, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 28 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 28).target.val = 141 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 28).target = ⟨128 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 54 hc f
    have indexMatches : (candidate25IndexedFiveEntry 54).target.val = 142 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 54).target = ⟨128 + 14, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 29 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 29).target.val = 144 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 29).target = ⟨128 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 55 hc f
    have indexMatches : (candidate25IndexedFiveEntry 55).target.val = 145 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 55).target = ⟨128 + 17, hl⟩ from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 87 hQ hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 30 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 30).target.val = 147 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 30).target = ⟨128 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25ClosedTernarySubforms_universal_of_comp 88 hQ hc f hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 2 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 31 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 31).target.val = 150 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 31).target = ⟨128 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 9 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 56 hc f
    have indexMatches : (candidate25IndexedFiveEntry 56).target.val = 152 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 56).target = ⟨128 + 24, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25ProperQuaternaryInclusions_of_anchor 64 _ f hf
    intro g hg
    exact candidate25CyclicSlices622_universal_of_comp hc g hg
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 11 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 12 hc f hf
  · apply candidate25IndexedFive_universal_of_comp 57 hc f
    have indexMatches : (candidate25IndexedFiveEntry 57).target.val = 156 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 57).target = ⟨128 + 28, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 58 hc f
    have indexMatches : (candidate25IndexedFiveEntry 58).target.val = 157 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 58).target = ⟨128 + 29, hl⟩ from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 32 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 32).target.val = 158 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 32).target = ⟨128 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedFive_universal_of_comp 59 hc f
    have indexMatches : (candidate25IndexedFiveEntry 59).target.val = 159 := by decide +kernel
    rw [show (candidate25IndexedFiveEntry 59).target = ⟨128 + 31, hl⟩ from Fin.ext indexMatches]
    exact hf

end Freely290
