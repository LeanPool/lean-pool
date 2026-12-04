/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25CyclicDivisible442SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic
public import LeanPool.Freely290.Candidate25CyclicSlices777
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238LargePublic
public import LeanPool.Freely290.Candidate25CyclicDivisible170LargePublic

/-! # Candidate 25 compact coset dispatch 24

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch24 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 768 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨768 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 204 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 204).target.val = 768 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 204).target = ⟨768 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 205 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 205).target.val = 769 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 205).target = ⟨768 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 16 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 206 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 206).target.val = 771 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 206).target = ⟨768 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible442Small_universal_of_comp 0 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 11 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 44 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 207 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 207).target.val = 775 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 207).target = ⟨768 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 14 hc f hf
  · exact candidate25CyclicSlices777_universal_of_comp hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 208 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 208).target.val = 778 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 208).target = ⟨768 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 209 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 209).target.val = 779 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 209).target = ⟨768 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 45 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 210 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 210).target.val = 781 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 210).target = ⟨768 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 37 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 211 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 211).target.val = 783 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 211).target = ⟨768 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 212 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 212).target.val = 784 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 212).target = ⟨768 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 57 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 48 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 38 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 213 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 213).target.val = 788 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 213).target = ⟨768 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 6 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 46 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 17 hc f hf
  · exact candidate25CyclicGrouped238Large_universal_of_comp 7 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 214 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 214).target.val = 793 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 214).target = ⟨768 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 215 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 215).target.val = 794 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 215).target = ⟨768 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 216 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 216).target.val = 795 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 216).target = ⟨768 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicDivisible170Large_universal_of_comp 3 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 58 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 217 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 217).target.val = 798 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 217).target = ⟨768 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 218 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 218).target.val = 799 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 218).target = ⟨768 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
