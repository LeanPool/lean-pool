/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndecomposableInverseLimits
public import LeanPool.TopologyByExample.Theorems.NestedSubcontinua
public import Mathlib.Topology.Baire.Lemmas

/-!
# Proper subcontinua of indecomposable continua

Closed covers with connected intersection yield the complement criterion.
Consequently proper subcontinua of an indecomposable continuum are nowhere
dense, and a nondegenerate indecomposable continuum is not locally connected.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- A Hausdorff continuous image of a compact locally connected space is locally connected. -/
theorem locallyConnectedSpace_of_compact_surjective
    {D : Type*} [TopologicalSpace D] [CompactSpace D] [LocallyConnectedSpace D] [T2Space X]
    {f : D → X} (hf : Continuous f) (hs : Function.Surjective f) : LocallyConnectedSpace X :=
  (Topology.IsQuotientMap.of_surjective_continuous hs hf).isCoinducing.locallyConnectedSpace

/-- A two-set closed cover of a connected space with connected intersection has connected pieces. -/
theorem isPreconnected_left_of_closed_cover [PreconnectedSpace X] {M N : Set X}
    (hM : IsClosed M) (hN : IsClosed N) (hcover : M ∪ N = univ)
    (hMN : IsPreconnected (M ∩ N)) : IsPreconnected M := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hM).mpr
  intro A B hA hB hcov hdis
  have hinter := (isPreconnected_iff_subset_of_fully_disjoint_closed (hM.inter hN)).mp
    hMN A B hA hB (inter_subset_left.trans hcov) hdis
  suffices aux : ∀ A B : Set X, IsClosed A → IsClosed B → M ⊆ A ∪ B →
      Disjoint A B → M ∩ N ⊆ A → M ⊆ A ∨ M ⊆ B by
    rcases hinter with h | h
    · exact aux A B hA hB hcov hdis h
    · exact (aux B A hB hA (by simpa only [union_comm] using hcov) hdis.symm h).symm
  intro A B hA hB hcov hdis hsub
  have hcover' : (univ : Set X) ⊆ (M ∩ B) ∪ (N ∪ A) := by
    intro x _
    have hx : x ∈ M ∪ N := hcover ▸ mem_univ x
    rcases hx with hx | hx
    · rcases hcov hx with ha | hb
      · exact Or.inr (Or.inr ha)
      · exact Or.inl ⟨hx, hb⟩
    · exact Or.inr (Or.inl hx)
  have hdis' : Disjoint (M ∩ B) (N ∪ A) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxM, hxB⟩ (hxN | hxA)
    · exact hdis.notMem_of_mem_left (hsub ⟨hxM, hxN⟩) hxB
    · exact hdis.notMem_of_mem_left hxA hxB
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
      isPreconnected_univ _ _ (hM.inter hB) (hN.union hA) hcover' hdis' with h | h
  · exact Or.inr fun x _ ↦ (h (mem_univ x)).2
  · left
    intro x hx
    rcases h (mem_univ x) with hxN | hxA
    · exact hsub ⟨hx, hxN⟩
    · exact hxA

namespace IndecomposableSpace

variable [CompactSpace X] [PreconnectedSpace X]

/-- The complement of a closed connected subset of an indecomposable continuum is connected. -/
theorem isPreconnected_compl (h : IndecomposableSpace X) {C : Set X}
    (hCc : IsClosed C) (hC : IsPreconnected C) : IsPreconnected Cᶜ := by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U V hU hV hcover hdis
  let M := C ∪ Uᶜ
  let N := C ∪ Vᶜ
  have hMc : IsClosed M := hCc.union hU.isClosed_compl
  have hNc : IsClosed N := hCc.union hV.isClosed_compl
  have hcov : M ∪ N = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C
    · exact Or.inl (Or.inl hx)
    by_cases hxU : x ∈ U
    · refine Or.inr (Or.inr ?_)
      intro hxV
      have hbad : x ∈ Cᶜ ∩ (U ∩ V) := ⟨hx, hxU, hxV⟩
      simp only [hdis, mem_empty_iff_false] at hbad
    · exact Or.inl (Or.inr hxU)
  have hinter : M ∩ N = C := by
    ext x
    constructor
    · intro hx
      by_contra hxC
      exact (hcover hxC).elim (hx.1.resolve_left hxC) (hx.2.resolve_left hxC)
    · intro hx
      exact ⟨Or.inl hx, Or.inl hx⟩
  have hMN : IsPreconnected (M ∩ N) := hinter ▸ hC
  have hM := isPreconnected_left_of_closed_cover hMc hNc hcov hMN
  have hN := isPreconnected_left_of_closed_cover hNc hMc
    (by simpa only [union_comm] using hcov) (by simpa only [inter_comm] using hMN)
  rcases h M N hMc.isCompact hM hNc.isCompact hN hcov with hfull | hfull
  · right
    intro x hx
    have hxM : x ∈ M := hfull ▸ mem_univ x
    exact (hcover hx).resolve_left (hxM.resolve_left hx)
  · left
    intro x hx
    have hxN : x ∈ N := hfull ▸ mem_univ x
    exact (hcover hx).resolve_right (hxN.resolve_left hx)

variable [T2Space X]

/-- Every proper subcontinuum of an indecomposable continuum has empty interior. -/
theorem interior_eq_empty (h : IndecomposableSpace X) {C : Set X} (hCc : IsCompact C)
    (hC : IsPreconnected C) (hproper : C ≠ univ) : interior C = ∅ := by
  have hcompl := (h.isPreconnected_compl hCc.isClosed hC).closure
  have hcover : C ∪ closure Cᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ C
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  have hcfull := (h C (closure Cᶜ) hCc hC isClosed_closure.isCompact hcompl hcover).resolve_left
    hproper
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hc : x ∈ closure Cᶜ := hcfull ▸ mem_univ x
  rw [closure_compl] at hc
  exact hc hx

/-- Proper subcontinua of an indecomposable continuum are nowhere dense. -/
theorem isNowhereDense (h : IndecomposableSpace X) {C : Set X} (hCc : IsCompact C)
    (hC : IsPreconnected C) (hproper : C ≠ univ) : IsNowhereDense C := by
  rw [IsNowhereDense, hCc.isClosed.closure_eq]
  exact h.interior_eq_empty hCc hC hproper

/-- A nondegenerate indecomposable continuum is not locally connected. -/
theorem not_locallyConnectedSpace [Nontrivial X] (h : IndecomposableSpace X) :
    ¬LocallyConnectedSpace X := by
  intro hloc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, hUx, hUc, hUy⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set X)ᶜ from hxy))
  obtain ⟨V, hVU, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hloc x U hUx
  have hyC : y ∉ closure V := fun hy ↦ hUy (closure_minimal hVU hUc hy) rfl
  have hi := h.interior_eq_empty isClosed_closure.isCompact hVc.isPreconnected.closure
    (show closure V ≠ univ from fun he ↦ hyC (he ▸ mem_univ y))
  have hx := hVo.subset_interior_closure hxV
  simp only [hi, mem_empty_iff_false] at hx

/-- A compact locally connected domain cannot map onto a nondegenerate indecomposable continuum. -/
theorem not_surjective_of_locallyConnected [Nontrivial X] (h : IndecomposableSpace X)
    {D : Type*} [TopologicalSpace D] [CompactSpace D] [LocallyConnectedSpace D]
    {f : D → X} (hf : Continuous f) : ¬Function.Surjective f := by
  intro hs
  let : LocallyConnectedSpace X := locallyConnectedSpace_of_compact_surjective hf hs
  exact h.not_locallyConnectedSpace inferInstance

end IndecomposableSpace
end TopologyByExample
