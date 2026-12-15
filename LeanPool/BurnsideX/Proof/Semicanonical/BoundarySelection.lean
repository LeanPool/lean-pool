/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ShortProductSingleton

/-! # Choosing the actual eligible boundaries of a processed factor -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A processed cover of the left endpoint must be the right endpoint when
there are no processed labels strictly between the given endpoints. -/
theorem processed_cover_eq_right_boundary {ι : Type*} [LinearOrder ι]
    {T : Finset ι} {left right k : ι} (hLR : left < right)
    (hBetween : ∀ x ∈ T, x ≤ left ∨ right ≤ x) (hCover : left ⋖ k)
    (hk : k ∈ T) : k = right := by
  rcases hBetween k hk with h | h
  · exact ((not_le_of_gt hCover.lt) h).elim
  exact le_antisymm (le_of_not_gt (hCover.2 hLR)) h

/-- Classification and eligibility of the nearest cuts suffice to select
the actual boundary configuration without discarding processed labels. -/
theorem select_processed_boundaries_of_classification {ι : Type*} [LinearOrder ι]
    (T : Finset ι) (onLeft onRight eligible : ι → Prop)
    (hClass : ∀ k ∈ T, onLeft k ∨ onRight k)
    (hOrder : ∀ i ∈ T, ∀ j ∈ T, onLeft i → onRight j → i < j)
    (hLeft : ∀ i ∈ T, onLeft i → (∀ k ∈ T, onLeft k → k ≤ i) → eligible i)
    (hRight : ∀ j ∈ T, onRight j → (∀ k ∈ T, onRight k → j ≤ k) → eligible j) :
    T = ∅ ∨
    (∃ i ∈ T, onLeft i ∧ eligible i ∧ ∀ k ∈ T, k ≤ i) ∨
    (∃ j ∈ T, onRight j ∧ eligible j ∧ ∀ k ∈ T, j ≤ k) ∨
    ∃ i ∈ T, ∃ j ∈ T, i < j ∧ onLeft i ∧ onRight j ∧ eligible i ∧ eligible j ∧
      ∀ k ∈ T, k ≤ i ∨ j ≤ k := by
  classical
  by_cases hEmpty : T = ∅
  · exact Or.inl hEmpty
  apply Or.inr
  let L := T.filter onLeft
  let R := T.filter onRight
  by_cases hL : L.Nonempty
  · let i := L.max' hL
    have hI := Finset.mem_filter.mp (Finset.max'_mem L hL)
    have hi : i ∈ T := hI.1
    have hiL : onLeft i := hI.2
    have hMaxI (k : ι) (hk : k ∈ T) (hkL : onLeft k) : k ≤ i :=
      Finset.le_max' L k (Finset.mem_filter.mpr ⟨hk, hkL⟩)
    have hiEligible := hLeft i hi hiL hMaxI
    by_cases hR : R.Nonempty
    · let j := R.min' hR
      have hJ := Finset.mem_filter.mp (Finset.min'_mem R hR)
      have hj : j ∈ T := hJ.1
      have hjR : onRight j := hJ.2
      have hMinJ (k : ι) (hk : k ∈ T) (hkR : onRight k) : j ≤ k :=
        Finset.min'_le R k (Finset.mem_filter.mpr ⟨hk, hkR⟩)
      apply Or.inr ∘ Or.inr
      refine ⟨i, hi, j, hj, hOrder i hi j hj hiL hjR, hiL, hjR, hiEligible,
        hRight j hj hjR hMinJ, ?_⟩
      intro k hk
      exact (hClass k hk).imp (hMaxI k hk) (hMinJ k hk)
    · refine Or.inl ⟨i, hi, hiL, hiEligible, ?_⟩
      intro k hk
      rcases hClass k hk with hkL | hkR
      · exact hMaxI k hk hkL
      · exact (hR ⟨k, Finset.mem_filter.mpr ⟨hk, hkR⟩⟩).elim
  · have hR : R.Nonempty := by
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      rcases hClass k hk with hkL | hkR
      · exact (hL ⟨k, Finset.mem_filter.mpr ⟨hk, hkL⟩⟩).elim
      · exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkR⟩⟩
    let j := R.min' hR
    have hJ := Finset.mem_filter.mp (Finset.min'_mem R hR)
    have hj : j ∈ T := hJ.1
    have hjR : onRight j := hJ.2
    have hMinJ (k : ι) (hk : k ∈ T) (hkR : onRight k) : j ≤ k :=
      Finset.min'_le R k (Finset.mem_filter.mpr ⟨hk, hkR⟩)
    refine Or.inr (Or.inl ⟨j, hj, hjR, hRight j hj hjR hMinJ, ?_⟩)
    intro k hk
    rcases hClass k hk with hkL | hkR
    · exact (hL ⟨k, Finset.mem_filter.mpr ⟨hk, hkL⟩⟩).elim
    · exact hMinJ k hk hkR

end BurnsideX.Proof
