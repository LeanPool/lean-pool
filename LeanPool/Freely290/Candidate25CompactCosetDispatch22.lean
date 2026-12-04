/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25IndexedGrouped030MicroPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped170SmallPublic
public import LeanPool.Freely290.Candidate25IndexedDivisible030MicroPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped066MediumPublic
public import LeanPool.Freely290.Candidate25CyclicSlices712
public import LeanPool.Freely290.Candidate25IndexedDivisible030MediumPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped102SmallPublic
public import LeanPool.Freely290.Candidate25IndexedRefinedSmallPublic
public import LeanPool.Freely290.Candidate25CyclicGrouped1426SmallPublic
public import LeanPool.Freely290.Candidate25IndexedGrouped030MediumPublic

/-! # Candidate 25 compact coset dispatch 22

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CompactCosetDispatch22 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 704 + t.val < 848) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate25FullUpgradeQuadTarget ⟨704 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 172 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 172).target.val = 704 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 172).target = ⟨704 + 0, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 44 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 173 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 173).target.val = 706 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 173).target = ⟨704 + 2, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 174 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 174).target.val = 707 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 174).target = ⟨704 + 3, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 175 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 175).target.val = 708 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 175).target = ⟨704 + 4, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedDivisible030Micro_universal_of_comp 20 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 49 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 176 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 176).target.val = 711 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 176).target = ⟨704 + 7, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicSlices712_universal_of_comp hc f hf
  · exact candidate25IndexedDivisible030Medium_universal_of_comp 9 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 177 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 177).target.val = 714 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 177).target = ⟨704 + 10, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 178 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 178).target.val = 715 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 178).target = ⟨704 + 11, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 179 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 179).target.val = 716 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 179).target = ⟨704 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 50 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 51 hc f hf
  · exact candidate25IndexedGrouped102Small_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 180 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 180).target.val = 720 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 180).target = ⟨704 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 30 hc f hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 52 hc f hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 8 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 181 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 181).target.val = 724 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 181).target = ⟨704 + 20, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 182 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 182).target.val = 725 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 182).target = ⟨704 + 21, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedRefinedSmall_universal_of_comp 31 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 183 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 183).target.val = 727 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 183).target = ⟨704 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped1426Small_universal_of_comp 9 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 184 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 184).target.val = 729 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 184).target = ⟨704 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 39 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 185 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 185).target.val = 731 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 185).target = ⟨704 + 27, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25IndexedGrouped066Medium_universal_of_comp 53 hc f hf
  · exact candidate25IndexedGrouped030Medium_universal_of_comp 40 hc f hf
  · apply candidate25IndexedGrouped030Micro_universal_of_comp 186 hc f
    have indexMatches : (candidate25IndexedGrouped030MicroEntry 186).target.val = 734 := by
      decide +kernel
    rw [show (candidate25IndexedGrouped030MicroEntry 186).target = ⟨704 + 30, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate25CyclicGrouped170Small_universal_of_comp 45 hc f hf

end Freely290
