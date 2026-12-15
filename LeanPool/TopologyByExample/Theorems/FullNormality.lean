/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Point-star refinements

Fully T₄ means that every open cover has an open point-star refinement. Fully normal
adds T₁, following the terminology of Steen and Seebach's charts.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- Every open cover has an open point-star refinement. -/
class FullyT4Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Refine an open cover so every point-star lies in an original member. -/
  pointStar_refinement : ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v) ∧ ⋃₀ V = univ ∧
      ∀ x : X, ∃ u ∈ U, ∀ v ∈ V, x ∈ v → v ⊆ u

/-- Fully normal means fully T₄ and T₁. -/
def FullyNormalSpace (X : Type*) [TopologicalSpace X] : Prop := FullyT4Space X ∧ T1Space X

variable {X : Type*} [TopologicalSpace X]

/-- Point-star refinements separate disjoint closed sets. -/
instance (priority := 100) FullyT4Space.normalSpace [FullyT4Space X] : NormalSpace X := by
  classical
  constructor
  intro s t hs ht hst
  have hcover : ⋃₀ ({sᶜ, tᶜ} : Set (Set X)) = univ := by
    ext x
    simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hx : x ∈ s
    · exact ⟨tᶜ, Or.inr rfl, fun hxt ↦ Set.disjoint_left.mp hst hx hxt⟩
    · exact ⟨sᶜ, Or.inl rfl, hx⟩
  obtain ⟨V, hVo, hV, hstar⟩ := FullyT4Space.pointStar_refinement {sᶜ, tᶜ}
    (by intro u hu; simp only [mem_insert_iff, mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hs.isOpen_compl
        · exact ht.isOpen_compl) hcover
  let A : Set X := ⋃₀ {v ∈ V | (v ∩ s).Nonempty}
  let B : Set X := ⋃₀ {v ∈ V | (v ∩ t).Nonempty}
  have hAo : IsOpen A := isOpen_sUnion fun v hv ↦ hVo v hv.1
  have hBo : IsOpen B := isOpen_sUnion fun v hv ↦ hVo v hv.1
  have hsA : s ⊆ A := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (show x ∈ ⋃₀ V by rw [hV]; trivial)
    exact mem_sUnion.mpr ⟨v, ⟨hv, x, hxv, hx⟩, hxv⟩
  have htB : t ⊆ B := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (show x ∈ ⋃₀ V by rw [hV]; trivial)
    exact mem_sUnion.mpr ⟨v, ⟨hv, x, hxv, hx⟩, hxv⟩
  refine ⟨A, B, hAo, hBo, hsA, htB, ?_⟩
  apply Set.disjoint_left.mpr
  intro x hxA hxB
  obtain ⟨v, ⟨hv, a, hav, has⟩, hxv⟩ := mem_sUnion.mp hxA
  obtain ⟨w, ⟨hw, b, hbw, hbt⟩, hxw⟩ := mem_sUnion.mp hxB
  obtain ⟨u, hu, huV⟩ := hstar x
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · exact huV v hv hxv hav has
  · exact huV w hw hxw hbw hbt

/-- Discrete spaces admit the singleton point-star refinement. -/
instance (priority := 100) FullyT4Space.of_discreteTopology [DiscreteTopology X] :
    FullyT4Space X := by
  refine ⟨fun U _ hU ↦ ⟨Set.range (fun x : X ↦ ({x} : Set X)), ?_, ?_, ?_⟩⟩
  · intro v _; exact isOpen_discrete v
  · ext x
    simp
  · intro x
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (show x ∈ ⋃₀ U by rw [hU]; trivial)
    refine ⟨u, hu, ?_⟩
    rintro v ⟨y, rfl⟩ hxy
    have : x = y := mem_singleton_iff.mp hxy
    subst y
    exact singleton_subset_iff.mpr hxu

/-- A fully normal space is fully T₄. -/
theorem fullyT4Space_of_fullyNormalSpace (h : FullyNormalSpace X) : FullyT4Space X := h.1

/-- A fully normal space is T₁. -/
theorem t1Space_of_fullyNormalSpace (h : FullyNormalSpace X) : T1Space X := h.2

/-- Fully normal spaces are normal, without changing the separation convention. -/
theorem normalSpace_of_fullyNormalSpace (h : FullyNormalSpace X) : NormalSpace X := by
  let := h.1
  infer_instance

/-- A normal paracompact space admits open point-star refinements. -/
theorem fullyT4Space_of_normalSpace_of_paracompactSpace [NormalSpace X]
    [ParacompactSpace X] : FullyT4Space X := by
  classical
  constructor
  intro U hUo hU
  obtain ⟨W, hWo, hW, hWf, hWU⟩ := precise_refinement
    (fun u : U ↦ (u : Set X)) (fun u ↦ hUo u u.property)
    (by simpa only [iUnion_subtype, sUnion_eq_biUnion] using hU)
  obtain ⟨F, hF, _, hFW⟩ := exists_subset_iUnion_closure_subset isClosed_univ hWo
    (fun x _ ↦ hWf.point_finite x) hW.ge
  have hFf : LocallyFinite (fun i ↦ closure (F i)) := hWf.subset hFW
  have hnhds (x : X) :
      (⋂ (i) (_ : x ∈ closure (F i)), W i) ∩
      (⋂ (i) (_ : x ∉ closure (F i)), (closure (F i))ᶜ) ∈ nhds x := by
    apply Filter.inter_mem
    · apply (Filter.biInter_mem (hFf.point_finite x)).mpr
      intro i hi
      exact (hWo i).mem_nhds (hFW i hi)
    · exact hFf.iInter_compl_mem_nhds (fun _ ↦ isClosed_closure) x
  choose V hVsub hVo hxV using fun x ↦ mem_nhds_iff.mp (hnhds x)
  refine ⟨range V, ?_, ?_, ?_⟩
  · exact forall_mem_range.mpr hVo
  · rw [sUnion_range]
    exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hxV x⟩
  · intro x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hF (mem_univ x))
    have hxFi : x ∈ closure (F i) := subset_closure hxi
    refine ⟨i, i.property, ?_⟩
    rintro _ ⟨y, rfl⟩ hxy z hz
    have hyFi : y ∈ closure (F i) := by
      by_contra hy
      exact (mem_iInter₂.mp (hVsub y hxy).2 i hy) hxFi
    exact hWU i (mem_iInter₂.mp (hVsub y hz).1 i hyFi)

/-- Homeomorphisms transport open point-star refinements. -/
theorem fullyT4Space_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : FullyT4Space X) : FullyT4Space Y := by
  classical
  constructor
  intro U hUo hU
  let U' : Set (Set X) := (fun u : Set Y ↦ e ⁻¹' u) '' U
  have hU'o : ∀ u ∈ U', IsOpen u := by
    rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage e.continuous
  have hU' : ⋃₀ U' = univ := by
    ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (show e x ∈ ⋃₀ U by rw [hU]; trivial)
    exact ⟨e ⁻¹' u, ⟨u, hu, rfl⟩, hxu⟩
  obtain ⟨V, hVo, hV, hstar⟩ := h.pointStar_refinement U' hU'o hU'
  refine ⟨(fun v : Set X ↦ e '' v) '' V, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact e.isOpenMap _ (hVo v hv)
  · ext y
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨v, hv, hyv⟩ := mem_sUnion.mp
      (show e.symm y ∈ ⋃₀ V by rw [hV]; trivial)
    exact ⟨e '' v, ⟨v, hv, rfl⟩, e.symm y, hyv, e.apply_symm_apply y⟩
  · intro y
    obtain ⟨_, ⟨u, hu, rfl⟩, hsub⟩ := hstar (e.symm y)
    refine ⟨u, hu, ?_⟩
    rintro _ ⟨v, hv, rfl⟩ hy _ ⟨x, hx, rfl⟩
    apply hsub v hv _ hx
    simpa only [← e.preimage_symm, mem_preimage] using hy

/-- Fully T₄ is invariant under homeomorphisms. -/
theorem Homeomorph.fullyT4Space_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FullyT4Space X ↔ FullyT4Space Y :=
  ⟨fullyT4Space_of_homeomorph e, fullyT4Space_of_homeomorph e.symm⟩

/-- Fully normality is invariant under homeomorphisms. -/
theorem Homeomorph.fullyNormalSpace_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FullyNormalSpace X ↔ FullyNormalSpace Y := by
  unfold FullyNormalSpace
  exact (Homeomorph.fullyT4Space_iff e).and (Homeomorph.t1Space_iff e)

/-- Combining fully T₄ with T₁ gives fully normality. -/
theorem fullyNormalSpace_of_fullyT4Space_of_t1Space [FullyT4Space X] [T1Space X] :
    FullyNormalSpace X := ⟨inferInstance, inferInstance⟩

end TopologyByExample
