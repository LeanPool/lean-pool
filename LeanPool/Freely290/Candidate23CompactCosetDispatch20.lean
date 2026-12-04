/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23CyclicGrouped494SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped054MediumPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped042MediumPublic
public import LeanPool.Freely290.Candidate23FullUpgradeTargetProof644
public import LeanPool.Freely290.Candidate23IndexedGrouped110SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070MediumPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped182SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible042SmallPublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286SmallPublic
public import LeanPool.Freely290.Candidate23IndexedGrouped066SmallPublic
public import LeanPool.Freely290.Candidate23IndexedDivisible110LargePublic
public import LeanPool.Freely290.Candidate23CyclicGrouped286LargePublic
public import LeanPool.Freely290.Candidate23IndexedGrouped070LargePublic

/-! # Candidate 23 compact coset dispatch 20

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

theorem candidate23CompactCosetDispatch20 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (t : Fin 32)
    (hl : 640 + t.val < 963) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (candidate23FullUpgradeQuadTarget ⟨640 + t.val, hl⟩).toQuadraticForm') :
    Universal Q := by
  fin_cases t
  · exact candidate23CyclicGrouped494Small_universal_of_comp 8 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 45 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 45).target.val = 641 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 45).target = ⟨640 + 1, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 58 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 59 hc f hf
  · exact candidate23FullUpgradeQuadTarget644_universal_of_comp hQ hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 46 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 46).target.val = 645 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 46).target = ⟨640 + 5, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 47 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 47).target.val = 646 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 47).target = ⟨640 + 6, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 26 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 48 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 48).target.val = 648 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 48).target = ⟨640 + 8, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 124 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 124).target.val = 649 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 124).target = ⟨640 + 9, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped182Small_universal_of_comp 12 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 27 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 49 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 49).target.val = 652 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 49).target = ⟨640 + 12, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 50 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 50).target.val = 653 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 50).target = ⟨640 + 13, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedDivisible042Small_universal_of_comp 16 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 28 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 51 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 51).target.val = 656 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 51).target = ⟨640 + 16, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 60 hc f hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 22 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 52 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 52).target.val = 659 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 52).target = ⟨640 + 19, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Small_universal_of_comp 23 hc f hf
  · exact candidate23IndexedGrouped066Small_universal_of_comp 5 hc f hf
  · exact candidate23IndexedDivisible110Large_universal_of_comp 0 hc f hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 125 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 125).target.val = 663 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 125).target = ⟨640 + 23, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 53 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 53).target.val = 664 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 53).target = ⟨640 + 24, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · apply candidate23IndexedGrouped070Medium_universal_of_comp 126 hc f
    have indexMatches : (candidate23IndexedGrouped070MediumEntry 126).target.val = 665 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped070MediumEntry 126).target = ⟨640 + 25, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23CyclicGrouped286Large_universal_of_comp 4 hc f hf
  · exact candidate23IndexedGrouped070Large_universal_of_comp 1 hc f hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 61 hc f hf
  · apply candidate23IndexedGrouped054Medium_universal_of_comp 54 hc f
    have indexMatches : (candidate23IndexedGrouped054MediumEntry 54).target.val = 669 := by
      decide +kernel
    rw [show (candidate23IndexedGrouped054MediumEntry 54).target = ⟨640 + 29, hl⟩
      from Fin.ext indexMatches]
    exact hf
  · exact candidate23IndexedGrouped042Medium_universal_of_comp 62 hc f hf
  · exact candidate23IndexedGrouped110Small_universal_of_comp 29 hc f hf

end Freely290
