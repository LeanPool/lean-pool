/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.SuccPred.Nat

/-! # Reversing the same finite neighbor choices -/

@[expose] public section

namespace ART

/-- Reversing an ordered finite family exchanges its two neighbor bits. -/
theorem neighbor_mask_image_rev {N : ℕ} (j : Fin N) (p : Bool × Bool) :
    (Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j.rev ∧ p.1 = true) ∨ (j.rev ⋖ i ∧ p.2 = true))).image Fin.rev =
    Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ p.2 = true) ∨ (j ⋖ i ∧ p.1 = true)) := by
  classical
  have hCover (i k : Fin N) : i.rev ⋖ k.rev ↔ k ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (k.val + 1) ↔ k.val + 1 = i.val
    have hi := i.isLt
    have hk := k.isLt
    omega
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hi
    have hData := (Finset.mem_filter.mp hk).2
    have hiRev : k = i.rev := by rw [← hki, Fin.rev_rev]
    rw [hiRev] at hData
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [hCover, Prod.fst, Prod.snd, or_comm] using hData
  · intro hi
    have hData := (Finset.mem_filter.mp hi).2
    apply Finset.mem_image.mpr
    refine ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev i⟩
    simpa only [hCover, Prod.fst, Prod.snd, or_comm] using hData

/-- The own bit stays fixed under the same reversal. -/
theorem neighbor_full_mask_image_rev {N : ℕ} (j : Fin N) (own : Bool) (p : Bool × Bool) :
    (if own then insert j.rev (Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j.rev ∧ p.1 = true) ∨ (j.rev ⋖ i ∧ p.2 = true)))
      else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j.rev ∧ p.1 = true) ∨ (j.rev ⋖ i ∧ p.2 = true))).image Fin.rev =
    if own then insert j (Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ p.2 = true) ∨ (j ⋖ i ∧ p.1 = true)))
      else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ p.2 = true) ∨ (j ⋖ i ∧ p.1 = true)) := by
  classical
  cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    Finset.image_insert, Fin.rev_rev, neighbor_mask_image_rev]

end ART
