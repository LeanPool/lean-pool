/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.SuccPred.Nat
public import Lean.Elab.Tactic.Omega

/-! # Local corners of a left-to-right interpolation of two finite masks -/

@[expose] public section

namespace ART

/-- Set one label to the prescribed membership bit. This either retains the
mask or flips exactly that label; all other memberships are unchanged. -/
theorem exists_single_label_membership_update {α : Type*} [DecidableEq α]
    (V M : Finset α) (i : α) :
    ∃ U : Finset α, (U = V ∨ U = if i ∈ V then V.erase i else insert i V) ∧
      ∀ k, (k ∈ U ↔ if k = i then i ∈ M else k ∈ V) := by
  classical
  refine ⟨if i ∈ M then insert i V else V.erase i, ?_, ?_⟩
  · by_cases hiM : i ∈ M <;> by_cases hiV : i ∈ V <;> simp [hiM, hiV]
  · intro k
    by_cases hki : k = i
    · subst k
      by_cases hiM : i ∈ M <;> simp [hiM]
    · by_cases hiM : i ∈ M <;> simp [hiM, hki]

/-- Once an ordered interpolation has passed a label, its own and left
bits already agree with the target. Only its right neighbour can differ. -/
theorem exists_target_neighbour_corner_of_ordered_mix {N : ℕ}
    (S T M : Finset (Fin N)) (cut : ℕ)
    (hM : ∀ k : Fin N, k ∈ M ↔ if k.val < cut then k ∈ T else k ∈ S)
    (j : Fin N) (hj : j.val < cut) :
    ∃ U : Finset (Fin N),
      (U = T ∨ ∃ i : Fin N, j ≠ i ∧ U = if i ∈ T then T.erase i else insert i T) ∧
      (j ∈ M ↔ j ∈ U) ∧
      ∀ k : Fin N, (j ⋖ k ∨ k ⋖ j) → (k ∈ M ↔ k ∈ U) := by
  classical
  have values {a b : Fin N} (h : a ⋖ b) : a.val + 1 = b.val :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
  by_cases hnext : j.val + 1 < N
  · let i : Fin N := ⟨j.val + 1, hnext⟩
    have hji : j ≠ i := by
      intro heq
      have h := congrArg Fin.val heq
      dsimp only [i] at h
      omega
    obtain ⟨U, hU, hmem⟩ := exists_single_label_membership_update T M i
    refine ⟨U, hU.elim Or.inl (fun h => Or.inr ⟨i, hji, h⟩), ?_, ?_⟩
    · calc
        j ∈ M ↔ j ∈ T := by simpa only [ite_eq_left hj] using hM j
        _ ↔ j ∈ U := by simpa only [ite_eq_right hji] using (hmem j).symm
    · intro k hk
      rcases hk with hk | hk
      · have hval := values hk
        have hki : k = i := Fin.ext (by dsimp only [i]; omega)
        subst k
        simpa only [ite_eq_left (rfl : i = i), ite_true] using (hmem i).symm
      · have hval := values hk
        have hki : k ≠ i := by
          intro heq
          have h := congrArg Fin.val heq
          dsimp only [i] at h
          omega
        calc
          k ∈ M ↔ k ∈ T := by
            simpa only [ite_eq_left (show k.val < cut by omega)] using hM k
          _ ↔ k ∈ U := by simpa only [ite_eq_right hki] using (hmem k).symm
  · refine ⟨T, Or.inl rfl, ?_, ?_⟩
    · simpa only [ite_eq_left hj] using hM j
    · intro k hk
      rcases hk with hk | hk
      · have hval := values hk
        have hkN := k.isLt
        omega
      · have hval := values hk
        simpa only [ite_eq_left (show k.val < cut by omega)] using hM k

/-- In an ordered interpolation, a label and its two neighbours agree with
one endpoint mask except possibly at ONE other label. The statement keeps
the actual comparison mask and flip; it identifies no absolute contexts. -/
theorem exists_one_neighbour_corner_of_ordered_mix {N : ℕ}
    (S T M : Finset (Fin N)) (cut : ℕ)
    (hM : ∀ k : Fin N, k ∈ M ↔ if k.val < cut then k ∈ T else k ∈ S)
    (j : Fin N) :
    ∃ V U : Finset (Fin N), (V = S ∨ V = T) ∧
      (U = V ∨ ∃ i : Fin N, j ≠ i ∧ U = if i ∈ V then V.erase i else insert i V) ∧
      (j ∈ M ↔ j ∈ U) ∧
      ∀ k : Fin N, (j ⋖ k ∨ k ⋖ j) → (k ∈ M ↔ k ∈ U) := by
  classical
  have values {a b : Fin N} (h : a ⋖ b) : a.val + 1 = b.val :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
  by_cases hj : j.val < cut
  · by_cases hnext : j.val + 1 < N
    · let i : Fin N := ⟨j.val + 1, hnext⟩
      have hji : j ≠ i := by intro heq; have h := congrArg Fin.val heq; dsimp only [i] at h; omega
      obtain ⟨U, hU, hmem⟩ := exists_single_label_membership_update T M i
      refine ⟨T, U, Or.inr rfl, ?_, ?_, ?_⟩
      · exact hU.elim Or.inl (fun h => Or.inr ⟨i, hji, h⟩)
      · calc
          j ∈ M ↔ j ∈ T := by simpa only [ite_eq_left hj] using hM j
          _ ↔ j ∈ U := by simpa only [ite_eq_right hji] using (hmem j).symm
      · intro k hk
        rcases hk with hk | hk
        · have hval := values hk
          have hki : k = i := Fin.ext (by dsimp only [i]; omega)
          subst k
          simpa only [ite_eq_left (rfl : i = i), ite_true] using (hmem i).symm
        · have hval := values hk
          have hki : k ≠ i := by
            intro heq
            have h := congrArg Fin.val heq
            dsimp only [i] at h
            omega
          calc
            k ∈ M ↔ k ∈ T := by
              simpa only [ite_eq_left (show k.val < cut by omega)] using hM k
            _ ↔ k ∈ U := by simpa only [ite_eq_right hki] using (hmem k).symm
    · refine ⟨T, T, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · simpa only [ite_eq_left hj] using hM j
      · intro k hk
        rcases hk with hk | hk
        · have hval := values hk
          have hkN := k.isLt
          omega
        · have hval := values hk
          simpa only [ite_eq_left (show k.val < cut by omega)] using hM k
  · by_cases hprevious : 0 < j.val
    · let i : Fin N := ⟨j.val - 1, by omega⟩
      have hji : j ≠ i := by intro heq; have h := congrArg Fin.val heq; dsimp only [i] at h; omega
      obtain ⟨U, hU, hmem⟩ := exists_single_label_membership_update S M i
      refine ⟨S, U, Or.inl rfl, ?_, ?_, ?_⟩
      · exact hU.elim Or.inl (fun h => Or.inr ⟨i, hji, h⟩)
      · calc
          j ∈ M ↔ j ∈ S := by simpa only [ite_eq_right hj] using hM j
          _ ↔ j ∈ U := by simpa only [ite_eq_right hji] using (hmem j).symm
      · intro k hk
        rcases hk with hk | hk
        · have hval := values hk
          have hki : k ≠ i := by
            intro heq
            have h := congrArg Fin.val heq
            dsimp only [i] at h
            omega
          calc
            k ∈ M ↔ k ∈ S := by
              simpa only [ite_eq_right (show ¬k.val < cut by omega)] using hM k
            _ ↔ k ∈ U := by simpa only [ite_eq_right hki] using (hmem k).symm
        · have hval := values hk
          have hki : k = i := Fin.ext (by dsimp only [i]; omega)
          subst k
          simpa only [ite_eq_left (rfl : i = i), ite_true] using (hmem i).symm
    · refine ⟨S, S, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
      · simpa only [ite_eq_right hj] using hM j
      · intro k hk
        rcases hk with hk | hk
        · have hval := values hk
          simpa only [ite_eq_right (show ¬k.val < cut by omega)] using hM k
        · have hval := values hk
          omega

end ART
