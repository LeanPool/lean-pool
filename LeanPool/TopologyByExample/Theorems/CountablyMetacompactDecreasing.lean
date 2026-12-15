/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import Mathlib.Topology.Baire.Lemmas

/-!
# Decreasing closed sets and countable metacompactness

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- Decreasing closed sets with empty intersection admit open supersets with
empty intersection in a countably metacompact space. -/
theorem exists_open_supersets_of_countablyMetacompactSpace
    {X : Type*} [TopologicalSpace X] [CountablyMetacompactSpace X]
    (F : ℕ → Set X) (hFc : ∀ n, IsClosed (F n)) (hFm : Antitone F)
    (hF : ⋂ n, F n = ∅) :
    ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ ⋂ n, G n = ∅ := by
  classical
  let U : ℕ → Set X := fun n ↦ (F n)ᶜ
  have hU : ⋃₀ range U = univ := by
    rw [sUnion_range]
    simp only [U, ← compl_iInter, hF, compl_empty]
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyMetacompactSpace.pointFinite_refinement
    (range U) (countable_range U) (forall_mem_range.mpr fun n ↦ (hFc n).isOpen_compl) hU
  have hex (v : V) : ∃ n, (v : Set X) ⊆ (F n)ᶜ := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hVU v v.property
    exact ⟨n, hn⟩
  choose idx hidx using hex
  let G (n : ℕ) : Set X := ⋃ v : V, ⋃ (_ : n < idx v), (v : Set X)
  refine ⟨G, fun n ↦ isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦ hVo v v.property, ?_, ?_⟩
  · intro n x hx
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (hV ▸ mem_univ x)
    have hi : n < idx ⟨v, hv⟩ := by
      by_contra hi
      exact hidx ⟨v, hv⟩ hxv (hFm (le_of_not_gt hi) hx)
    exact mem_iUnion₂.mpr ⟨⟨v, hv⟩, hi, hxv⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨N, hN⟩ := ((hVf x).image idx).bddAbove
    obtain ⟨v, hvN, hxv⟩ := mem_iUnion₂.mp (mem_iInter.mp hx N)
    exact (not_lt_of_ge (hN (mem_image_of_mem idx hxv))) hvN

/-- Dense ordinary interiors of traces give a Baire obstruction to countable
metacompactness, without requiring continuity of the trace map. -/
theorem not_countablyMetacompactSpace_of_dense_interiors
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (e : Y → X) (F : ℕ → Set X) (hFc : ∀ n, IsClosed (F n)) (hFm : Antitone F)
    (hF : ⋂ n, F n = ∅)
    (hd : ∀ n U, IsOpen U → F n ⊆ U → Dense (interior (e ⁻¹' U))) :
    ¬ CountablyMetacompactSpace X := by
  intro h
  let := h
  obtain ⟨G, hGo, hFG, hG⟩ :=
    exists_open_supersets_of_countablyMetacompactSpace F hFc hFm hF
  have hden := dense_iInter_of_isOpen (fun _ ↦ isOpen_interior)
    (fun n ↦ hd n (G n) (hGo n) (hFG n))
  obtain ⟨y, hy⟩ := hden.nonempty
  have hey : e y ∈ ⋂ n, G n :=
    mem_iInter.mpr fun n ↦ (show y ∈ e ⁻¹' G n from interior_subset (mem_iInter.mp hy n))
  simp only [hG, notMem_empty] at hey

/-- A Baire subspace obstructs countable metacompactness when every open
superset of each closed set in a decreasing null sequence meets it densely. -/
theorem not_countablyMetacompactSpace_of_dense_traces
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (e : Y → X) (he : Continuous e) (F : ℕ → Set X)
    (hFc : ∀ n, IsClosed (F n)) (hFm : Antitone F) (hF : ⋂ n, F n = ∅)
    (hd : ∀ n U, IsOpen U → F n ⊆ U → Dense (e ⁻¹' U)) :
    ¬ CountablyMetacompactSpace X := by
  apply not_countablyMetacompactSpace_of_dense_interiors e F hFc hFm hF
  intro n U hU hFU
  simpa only [(hU.preimage he).interior_eq] using hd n U hU hFU

end TopologyByExample
