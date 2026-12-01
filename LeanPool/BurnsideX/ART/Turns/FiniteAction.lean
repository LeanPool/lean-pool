/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Turns.FiniteCommutation
public import Mathlib.Data.Finset.Sort

/-! # Coherent subset families from active commuting steps -/

@[expose] public section

namespace ART

/-- A list of distinct active labels removes exactly its finite set of
labels from the active set. -/
theorem active_foldl_eq_sdiff {ι σ : Type*} [DecidableEq ι]
    (step : ι → σ → σ) (active : σ → Finset ι)
    (hstep : ∀ x i, i ∈ active x → active (step i x) = (active x).erase i)
    (x : σ) (l : List ι) (hnodup : l.Nodup) (hmem : ∀ i ∈ l, i ∈ active x) :
    active (l.foldl (fun y i => step i y) x) = active x \ l.toFinset := by
  induction l generalizing x with
  | nil => simp only [List.foldl_nil, List.toFinset_nil, Finset.sdiff_empty]
  | cons a l ih =>
    have ha : a ∈ active x := hmem a List.mem_cons_self
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnodup
    have htailMem : ∀ i ∈ l, i ∈ active (step a x) := by
      intro i hi
      rw [hstep x a ha]
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hi), hmem i (List.mem_cons_of_mem a hi)⟩
    rw [List.foldl_cons, ih (step a x) htail htailMem, hstep x a ha]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
      not_or, and_assoc, and_left_comm]

/-- Inserting an additional active label into the chosen sorted order is
the same as applying its step after the original finite family. -/
theorem foldl_sort_insert_eq_step {ι σ : Type*} [LinearOrder ι]
    (step : ι → σ → σ) (active : σ → Finset ι)
    (hstep : ∀ x i, i ∈ active x → active (step i x) = (active x).erase i)
    (hdiamond : ∀ x i j, i ∈ active x → j ∈ active x → i ≠ j →
      step j (step i x) = step i (step j x))
    (x : σ) (T : Finset ι) (hT : T ⊆ active x) (i : ι) (hi : i ∈ active x) (hinot : i ∉ T) :
    (insert i T).sort.foldl (fun y j => step j y) x = step i (T.sort.foldl (fun y j => step j y)
        x) := by
  have hnodup : (T.sort ++ [i]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨T.sort_nodup (· ≤ ·), by simp, ?_⟩
    intro a ha b hb heq
    have hb' : b = i := by simpa only [List.mem_singleton] using hb
    apply hinot
    have ha' : a ∈ T := by simpa only [Finset.mem_sort] using ha
    simpa only [heq, hb'] using ha'
  have hperm : (insert i T).sort.Perm (T.sort ++ [i]) := by
    apply (List.perm_ext_iff_of_nodup ((insert i T).sort_nodup (· ≤ ·)) hnodup).mpr
    intro a
    simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton, or_comm]
  have hpreserve : ∀ S y, active y = S → ∀ j ∈ S, active (step j y) = S.erase j := by
    intro S y hS j hj
    rw [hstep y j (by rwa [hS]), hS]
  have hcommute : ∀ S y, active y = S → ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
      step k (step j y) = step j (step k y) := by
    intro S y hS j hj k hk hne
    exact hdiamond y j k (by rwa [hS]) (by rwa [hS]) hne
  have hfold := foldl_eq_of_active_diamonds step (fun S y => active y = S) hpreserve hcommute
    hperm (active x) x rfl ((insert i T).sort_nodup (· ≤ ·)) (by
      intro j hj
      have hj' : j ∈ insert i T := by simpa only [Finset.mem_sort] using hj
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact hi
      · exact hT hj')
  exact hfold.trans (by simp only [List.foldl_append, List.foldl_cons, List.foldl_nil])

/-- Active commuting steps admit a coherent family indexed by the processed
finite subsets. This chooses an order using Mathlib's finite-set sorting and
proves that every one-label face is the actual corresponding step. -/
theorem exists_finite_active_action_family {ι σ : Type*} [LinearOrder ι]
    (step : ι → σ → σ) (active : σ → Finset ι)
    (hstep : ∀ x i, i ∈ active x → active (step i x) = (active x).erase i)
    (hdiamond : ∀ x i j, i ∈ active x → j ∈ active x → i ≠ j →
      step j (step i x) = step i (step j x)) (x : σ) :
    ∃ F : Finset ι → σ, F ∅ = x ∧
      (∀ T ⊆ active x, active (F T) = active x \ T) ∧
      (∀ T ⊆ active x, ∀ i ∈ active x \ T, F (insert i T) = step i (F T)) := by
  refine ⟨fun T => T.sort.foldl (fun y i => step i y) x, ?_, ?_, ?_⟩
  · simp only [Finset.sort_empty, List.foldl_nil]
  · intro T hT
    have hremaining := active_foldl_eq_sdiff step active hstep x T.sort (T.sort_nodup (· ≤ ·))
      (fun i hi => hT (by simpa only [Finset.mem_sort] using hi))
    simpa only [Finset.sort_toFinset] using hremaining
  · intro T hT i hi
    exact foldl_sort_insert_eq_step step active hstep hdiamond x T hT i
      (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2

end ART
