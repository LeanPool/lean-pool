/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Dowker
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase

/-!
# Regular spaces with sigma-locally finite bases

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- A regular space with a sigma-locally finite base is countably paracompact. -/
theorem countablyParacompactSpace_of_regularSpace_of_sigmaLocallyFiniteBase
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [SigmaLocallyFiniteBase X] :
    CountablyParacompactSpace X := by
  obtain ⟨B, hB, hlf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  apply countablyParacompactSpace_of_exists_open_iInter_closure_eq_empty
  intro F hFc hFa hF
  let K (n j : ℕ) : Set X := ⋃ b : {b : B j // closure (b : Set X) ⊆ (F n)ᶜ},
    closure (b.val : Set X)
  have hKc (n j : ℕ) : IsClosed (K n j) :=
    ((hlf j).closure.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
  let G (n : ℕ) : Set X := (⋃ j ∈ Iic n, K n j)ᶜ
  refine ⟨G, fun n ↦ ((finite_Iic n).isClosed_biUnion fun j _ ↦ hKc n j).isOpen_compl,
    ?_, ?_⟩
  · intro n x hx hmem
    obtain ⟨j, _, h⟩ := mem_iUnion₂.1 hmem
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact (b.property hb) hx
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hex : ∃ n, x ∉ F n := by
      by_contra! hall
      exact (show x ∉ ⋂ n, F n by rw [hF]; exact notMem_empty _) (mem_iInter.2 hall)
    obtain ⟨n, hn⟩ := hex
    obtain ⟨b, hb, hxb, hbF⟩ := hB.exists_closure_subset ((hFc n).isOpen_compl.mem_nhds hn)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    let m := max n j
    have hsub : b ⊆ (G m)ᶜ := by
      intro y hy
      apply not_not_intro
      refine mem_iUnion₂.2 ⟨j, le_max_right n j, mem_iUnion.2 ⟨⟨⟨b, hj⟩, ?_⟩, subset_closure hy⟩⟩
      exact hbF.trans (compl_subset_compl.2 (hFa (le_max_left n j)))
    exact (closure_minimal (subset_compl_comm.1 hsub) (hB.isOpen hb).isClosed_compl
      (mem_iInter.1 hx m)) hxb

end TopologyByExample
