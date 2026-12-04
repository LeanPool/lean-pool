/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped238SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170LargePublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442LargePublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped442SmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped310SmallPublic

/-! # Candidate 25 compact coset dispatch 25

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch25 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 800 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨800 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 219 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 219).target.val = 800 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 219).target = ⟨800 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 220 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 220).target.val = 801 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 220).target = ⟨800 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 221 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 221).target.val = 802 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 221).target = ⟨800 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 59 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 222 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 222).target.val = 804 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 222).target = ⟨800 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped238Small_universal_of_comp 12 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 60 hc f hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 49 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 223 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 223).target.val = 808 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 223).target = ⟨800 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 224 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 224).target.val = 810 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 224).target = ⟨800 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 39 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 225 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 225).target.val = 812 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 225).target = ⟨800 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 226 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 226).target.val = 813 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 226).target = ⟨800 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 227 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 227).target.val = 814 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 227).target = ⟨800 + 14, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 228 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 228).target.val = 815 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 228).target = ⟨800 + 15, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 229 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 229).target.val = 816 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 229).target = ⟨800 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 47 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 230 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 230).target.val = 818 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 230).target = ⟨800 + 18, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Large_universal_of_comp 10 hc f hf
  · exact candidate25CyclicGrouped442Large_universal_of_comp 18 hc f hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 11 hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 10 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 231 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 231).target.val = 823 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 231).target = ⟨800 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 61 hc f hf
  · exact candidate25IndexedGrouped066Micro_universal_of_comp 40 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 232 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 232).target.val = 826 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 232).target = ⟨800 + 26, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 11 hc f hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 32 hc f hf
  · exact candidate25CyclicGrouped442Small_universal_of_comp 13 hc f hf
  · exact candidate25CyclicGrouped310Small_universal_of_comp 15 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 233 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 233).target.val = 831 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 233).target = ⟨800 + 31, hl⟩
      from Fin.ext indexMatches]
    exact hf

end Freely290
