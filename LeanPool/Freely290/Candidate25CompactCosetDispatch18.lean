/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible066SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066LargePublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic

/-! # Candidate 25 compact coset dispatch 18

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch18 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 576 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨576 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 108 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 108).target.val = 576 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 108).target = ⟨576 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 12 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 109 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 109).target.val = 578 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 109).target = ⟨576 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 28 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 110 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 110).target.val = 580 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 110).target = ⟨576 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 35 hc f hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 4 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 111 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 111).target.val = 583 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 111).target = ⟨576 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 29 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 112 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 112).target.val = 585 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 112).target = ⟨576 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 113 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 113).target.val = 586 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 113).target = ⟨576 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 114 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 114).target.val = 587 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 114).target = ⟨576 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 26 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 115 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 115).target.val = 589 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 115).target = ⟨576 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 116 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 116).target.val = 590 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 116).target = ⟨576 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 30 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 117 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 117).target.val = 592 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 117).target = ⟨576 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible066Small_universal_of_comp 5 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 36 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 118 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 118).target.val = 595 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 118).target = ⟨576 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 37 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 119 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 119).target.val = 597 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 119).target = ⟨576 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 17 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 10 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 40 hc f hf
  · exact candidate25IndexedGrouped066Large_universal_of_comp 2 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 120 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 120).target.val = 602 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 120).target = ⟨576 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 121 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 121).target.val = 603 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 121).target = ⟨576 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 122 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 122).target.val = 604 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 122).target = ⟨576 + 28, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 33 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 123 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 123).target.val = 606 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 123).target = ⟨576 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 38 hc f hf

end Freely290
