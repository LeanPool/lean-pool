/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicSlices622
public import LeanPool.Freely290.Candidate25IndexedDivisible066SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic

/-! # Candidate 25 compact coset dispatch 19

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch19 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 608 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨608 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 124 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 124).target.val = 608 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 124).target = ⟨608 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 125 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 125).target.val = 609 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 125).target = ⟨608 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 31 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 126 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 126).target.val = 611 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 126).target = ⟨608 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 12 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 127 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 127).target.val = 613 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 127).target = ⟨608 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 5 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 128 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 128).target.val = 615 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 128).target = ⟨608 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 129 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 129).target.val = 616 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 129).target = ⟨608 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 34 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 130 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 130).target.val = 618 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 130).target = ⟨608 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 39 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 18 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 131 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 131).target.val = 621 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 131).target = ⟨608 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicSlices622_universal_of_comp hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 32 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 40 hc f hf
  · exact candidate25IndexedDivisible066Small_universal_of_comp 6 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 41 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 132 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 132).target.val = 627 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 132).target = ⟨608 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 133 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 133).target.val = 628 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 133).target = ⟨608 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 33 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 42 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 134 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 134).target.val = 631 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 134).target = ⟨608 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 34 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 135 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 135).target.val = 633 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 135).target = ⟨608 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 136 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 136).target.val = 634 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 136).target = ⟨608 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 137 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 137).target.val = 635 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 137).target = ⟨608 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 11 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 41 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 138 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 138).target.val = 638 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 138).target = ⟨608 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 139 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 139).target.val = 639 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 139).target = ⟨608 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
