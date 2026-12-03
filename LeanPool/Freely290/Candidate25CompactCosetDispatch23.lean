/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible066LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic

/-! # Candidate 25 compact coset dispatch 23

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch23 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 736 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨736 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 54 hc f hf
  · exact candidate25IndexedDivisible066Large_universal_of_comp 0 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 187 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 187).target.val = 738 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 187).target = ⟨736 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 41 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 188 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 188).target.val = 740 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 188).target = ⟨736 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 189 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 189).target.val = 741 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 189).target = ⟨736 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 21 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 190 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 190).target.val = 743 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 190).target = ⟨736 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 46 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 15 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 191 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 191).target.val = 746 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 191).target = ⟨736 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 192 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 192).target.val = 747 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 192).target = ⟨736 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 42 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 193 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 193).target.val = 749 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 193).target = ⟨736 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 55 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 194 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 194).target.val = 751 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 194).target = ⟨736 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 195 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 195).target.val = 752 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 195).target = ⟨736 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 196 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 196).target.val = 753 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 196).target = ⟨736 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 43 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 47 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 197 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 197).target.val = 756 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 197).target = ⟨736 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 198 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 198).target.val = 757 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 198).target = ⟨736 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 199 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 199).target.val = 758 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 199).target = ⟨736 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 200 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 200).target.val = 760 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 200).target = ⟨736 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 5 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 201 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 201).target.val = 762 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 201).target = ⟨736 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 202 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 202).target.val = 763 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 202).target = ⟨736 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 9 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 56 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 203 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 203).target.val = 766 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 203).target = ⟨736 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 22 hc f hf

end Freely290
