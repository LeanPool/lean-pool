/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

/-! # Local data in a coherent finite family depend only on interacting labels -/

@[expose] public section

namespace ART

/-- If every irrelevant one-label face preserves some data, removing all
irrelevant labels preserves those data. No assertion about whole ambient
words or absolute occurrence positions is implicit in this lemma. -/
theorem finite_subset_locality {ι α : Type*} [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (S : Finset ι) (value : Finset ι → α)
    (hface : ∀ U ⊆ S, ∀ i ∈ S \ U, ¬p i → value (insert i U) = value U)
    (T : Finset ι) (hT : T ⊆ S) : value T = value (T.filter p) := by
  classical
  revert hT
  refine Finset.strongInductionOn T ?_
  intro T ih hT
  by_cases hall : ∀ i ∈ T, p i
  · rw [Finset.filter_eq_self.mpr hall]
  · push Not at hall
    obtain ⟨i, hi, hnot⟩ := hall
    have herase : T.erase i ⊆ S := (Finset.erase_subset i T).trans hT
    have hiActive : i ∈ S \ T.erase i :=
      Finset.mem_sdiff.mpr ⟨hT hi, Finset.notMem_erase i T⟩
    have heq : value T = value (T.erase i) := by
      simpa only [Finset.insert_erase hi] using hface (T.erase i) herase i hiActive hnot
    have hiNot : i ∉ T.filter p := fun h => hnot (Finset.mem_filter.mp h).2
    calc
      _ = value (T.erase i) := heq
      _ = value ((T.erase i).filter p) := ih (T.erase i) (Finset.erase_ssubset hi) herase
      _ = value (T.filter p) := by rw [Finset.filter_erase, Finset.erase_eq_of_notMem hiNot]

end ART
