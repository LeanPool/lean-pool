/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.Dowker

/-!
# Point-star refinements imply countable paracompactness

Apply a point-star refinement to the complements of a decreasing closed
sequence. The unions of refinement members meeting each closed set are open
envelopes with empty intersection. Normality then shrinks these envelopes, so
the closed-sequence criterion applies.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- Every fully T₄ space is countably paracompact. -/
theorem FullyT4Space.countablyParacompactSpace {X : Type*} [TopologicalSpace X]
    [FullyT4Space X] : CountablyParacompactSpace X := by
  classical
  apply countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
  intro F hFc _ hF
  have hcov : ⋃₀ range (fun n ↦ (F n)ᶜ) = univ := by
    ext x
    simp only [sUnion_range, mem_iUnion, mem_compl_iff, mem_univ, iff_true]
    by_contra! h
    have hx := mem_iInter.2 h
    simp only [hF, mem_empty_iff_false] at hx
  obtain ⟨V, hVo, hV, hstar⟩ := FullyT4Space.pointStar_refinement
    (range (fun n ↦ (F n)ᶜ)) (by rintro _ ⟨n, rfl⟩; exact (hFc n).isOpen_compl) hcov
  let U : ℕ → Set X := fun n ↦ ⋃₀ {v ∈ V | (v ∩ F n).Nonempty}
  have hUo (n : ℕ) : IsOpen (U n) := isOpen_sUnion fun v hv ↦ hVo v hv.1
  have hFU (n : ℕ) : F n ⊆ U n := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hV ▸ mem_univ x)
    exact mem_sUnion.2 ⟨v, ⟨hv, x, hxv, hx⟩, hxv⟩
  have hUi : ⋂ n, U n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := hstar x
    obtain ⟨v, ⟨hv, y, hyv, hyF⟩, hxv⟩ := mem_sUnion.1 (mem_iInter.1 hx n)
    exact hsub v hv hxv hyv hyF
  choose G hGo hFG hGU using fun n ↦ normal_exists_closure_subset (hFc n) (hUo n) (hFU n)
  exact ⟨G, hGo, hFG, subset_empty_iff.1 (hUi ▸ iInter_mono hGU)⟩

end TopologyByExample
