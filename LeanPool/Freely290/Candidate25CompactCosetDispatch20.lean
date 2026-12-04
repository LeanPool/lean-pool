/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066LargePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic

/-! # Candidate 25 compact coset dispatch 20

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch20 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 640 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨640 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 43 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 7 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 140 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 140).target.val = 642 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 140).target = ⟨640 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 6 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 141 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 141).target.val = 644 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 141).target = ⟨640 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 35 hc f hf
  · exact candidate25IndexedGrouped066Large_universal_of_comp 3 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 142 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 142).target.val = 647 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 142).target = ⟨640 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 143 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 143).target.val = 648 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 143).target = ⟨640 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 144 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 144).target.val = 649 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 144).target = ⟨640 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 7 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 27 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 145 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 145).target.val = 652 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 145).target = ⟨640 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 146 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 146).target.val = 653 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 146).target = ⟨640 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 36 hc f hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 19 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 147 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 147).target.val = 656 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 147).target = ⟨640 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 148 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 148).target.val = 657 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 148).target = ⟨640 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 42 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 149 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 149).target.val = 659 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 149).target = ⟨640 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 150 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 150).target.val = 660 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 150).target = ⟨640 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 44 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 151 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 151).target.val = 662 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 151).target = ⟨640 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 45 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 13 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 28 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 152 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 152).target.val = 666 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 152).target = ⟨640 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 153 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 153).target.val = 667 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 153).target = ⟨640 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 12 hc f hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 9 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 154 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 154).target.val = 670 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 154).target = ⟨640 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 155 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 155).target.val = 671 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 155).target = ⟨640 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
