/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Order.Interval.Finset.Fin
public import Lean.Elab.Tactic.Omega

/-! # A physical translation fixes the gap in a complete ordered label list -/

@[expose] public section

namespace ART

/-- If the same positive physical translation is present in both directions
between two complete label windows, it preserves their numbers of labels.
The endpoints retain their actual starts; no index period is postulated. -/
theorem ordered_label_gap_eq_of_bidirectional_physical_translation {N : ℕ}
    (position : Fin N → ℕ) (horder : StrictMono position)
    (a b a' b' : Fin N) (shift : ℕ)
    (hstart : position a' = position a + shift)
    (hend : position b' = position b + shift)
    (hforward : ∀ i, a ≤ i → i < b → ∃ j, position j = position i + shift)
    (hback : ∀ j, a' ≤ j → j < b' → ∃ i, position j = position i + shift) :
    b'.val - a'.val = b.val - a.val := by
  classical
  have hforward' : ∀ i ∈ Finset.Ico a b, ∃ j, j ∈ Finset.Ico a' b' ∧
      position j = position i + shift := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    obtain ⟨j, hj⟩ := hforward i hi'.1 hi'.2
    refine ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hj⟩
    · apply horder.le_iff_le.mp
      rw [hstart, hj]
      exact Nat.add_le_add_right (horder.monotone hi'.1) shift
    · apply horder.lt_iff_lt.mp
      rw [hend, hj]
      exact Nat.add_lt_add_right (horder hi'.2) shift
  choose f hf using hforward'
  have hcard : (Finset.Ico a b).card = (Finset.Ico a' b').card := by
    apply Finset.card_bij f (fun i hi => (hf i hi).1)
    · intro i hi j hj heq
      apply horder.injective
      have hfi := (hf i hi).2
      have hfj := (hf j hj).2
      rw [heq] at hfi
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      obtain ⟨i, hi⟩ := hback j hj'.1 hj'.2
      have himem : i ∈ Finset.Ico a b := by
        apply Finset.mem_Ico.mpr
        constructor
        · apply horder.le_iff_le.mp
          have hle := horder.monotone hj'.1
          rw [hstart, hi] at hle
          omega
        · apply horder.lt_iff_lt.mp
          have hlt := horder hj'.2
          rw [hend, hi] at hlt
          omega
      refine ⟨i, himem, horder.injective ?_⟩
      have hfi := (hf i himem).2
      omega
  simpa only [Fin.card_Ico] using hcard.symm

end ART
