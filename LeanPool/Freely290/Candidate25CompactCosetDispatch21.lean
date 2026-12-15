/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic

/-! # Candidate 25 compact coset dispatch 21

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch21 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 672 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨672 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate25CyclicGrouped170Small_universal_of_comp 43 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 156 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 156).target.val = 673 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 156).target = ⟨672 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 157 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 157).target.val = 674 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 157).target = ⟨672 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 158 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 158).target.val = 675 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 158).target = ⟨672 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 159 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 159).target.val = 676 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 159).target = ⟨672 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 37 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 46 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 35 hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 160 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 160).target.val = 681 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 160).target = ⟨672 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 29 hc f hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 161 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 161).target.val = 684 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 161).target = ⟨672 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible170Large_universal_of_comp 2 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 13 hc f hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 7 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 38 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 162 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 162).target.val = 689 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 162).target = ⟨672 + 17, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 163 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 163).target.val = 690 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 163).target = ⟨672 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 164 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 164).target.val = 691 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 164).target = ⟨672 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 165 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 165).target.val = 692 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 165).target = ⟨672 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 166 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 166).target.val = 693 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 166).target = ⟨672 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 167 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 167).target.val = 694 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 167).target = ⟨672 + 22, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 168 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 168).target.val = 695 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 168).target = ⟨672 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 36 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 169 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 169).target.val = 697 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 169).target = ⟨672 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 170 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 170).target.val = 698 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 170).target = ⟨672 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 11 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 171 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 171).target.val = 700 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 171).target = ⟨672 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 47 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 14 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 48 hc f hf

end Freely290
