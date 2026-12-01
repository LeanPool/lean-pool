/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

/-! # Locating a point between consecutive ordered labels

A point different from every label has a cut in their finite increasing
enumeration. The two adjacent boundary inequalities determine all labels on
either side, including empty left or right intervals.
-/

@[expose] public section

namespace ART

/-- A point outside a strictly increasing finite sequence lies at one of its
ordered cuts. The cuts at zero and at `N` cover the two exterior intervals. -/
theorem exists_ordered_gap {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f)
    (z : ℕ) (hne : ∀ i, f i ≠ z) :
    ∃ cut : ℕ, cut ≤ N ∧
      (∀ i : Fin N, i.val < cut → f i < z) ∧
      (∀ i : Fin N, cut ≤ i.val → z < f i) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i => f i < z)
  by_cases hs : S.Nonempty
  · let i : Fin N := S.max' hs
    have hiS : i ∈ S := Finset.max'_mem S hs
    have hiz : f i < z := (Finset.mem_filter.mp hiS).2
    refine ⟨i.val + 1, ?_, ?_, ?_⟩
    · have hiN := i.isLt
      omega
    · intro j hj
      have hji : j ≤ i := by
        change j.val ≤ i.val
        omega
      exact (hf.monotone hji).trans_lt hiz
    · intro j hj
      have hnot : ¬ f j < z := by
        intro hsmall
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsmall⟩
        have hji : j ≤ i := Finset.le_max' S j hjS
        have hjiVal : j.val ≤ i.val := hji
        omega
      have hneq := hne j
      omega
  · refine ⟨0, Nat.zero_le N, ?_, ?_⟩
    · intro i hi
      omega
    · intro i _
      have hnot : ¬ f i < z := by
        intro hsmall
        exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsmall⟩⟩
      have hneq := hne i
      omega

end ART
