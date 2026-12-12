/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteBranchExtensions

/-!
# Finite-boundary neighborhoods in dendrites

A point on the initial part of the unique arc from p to y separates p from y.
Its p-side component has only that point in its boundary. Compactness extracts
finitely many such cuts to exclude the complement of a prescribed open
neighborhood. Their intersection is an open neighborhood of p with finite
boundary, contained in the prescribed neighborhood.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace unitInterval

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [MetricSpace X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
variable (hX : NoSimpleClosedCurve X)

include hX in
/-- A one-point cut inside a neighborhood separates its center from any prescribed outside point. -/
theorem exists_pointBoundary_cut {p y : X} {U : Set X} (hU : IsOpen U)
    (hp : p ∈ U) (hy : y ∉ U) :
    ∃ c ∈ U, ∃ V : Set X, PointBoundary V c ∧ p ∈ V ∧ y ∉ closure V := by
  have hpy : p ≠ y := fun he ↦ hy (he ▸ hp)
  obtain ⟨f, hf⟩ := ArcConnectedSpace.exists_injective_path p y hpy
  have hd : Dense (Ioo (0 : I) 1) := by
    apply dense_iff_exists_between.mpr
    intro a b hab
    obtain ⟨t, hat, htb⟩ := exists_between hab
    exact ⟨t, ⟨lt_of_le_of_lt a.property.1 hat, lt_of_lt_of_le htb b.property.2⟩, hat, htb⟩
  obtain ⟨t, ht, htU⟩ := hd.exists_mem_open (hU.preimage f.continuous)
    ⟨0, by simpa only [mem_preimage, f.source] using hp⟩
  have hpc : p ≠ f t := by
    intro he
    have he' := hf (f.source.trans he)
    exact (ne_of_gt ht.1) he'.symm
  let V := connectedComponentIn ({f t}ᶜ : Set X) p
  have hb : PointBoundary V (f t) := pointBoundary_puncture_component (f t) ⟨p, hpc⟩
  have hpV : p ∈ V := mem_connectedComponentIn hpc
  have hyV : y ∉ V := by
    intro hyV
    have hsub := hX.arc_subset_of_isPreconnected isPreconnected_connectedComponentIn hpV hyV f hf
    exact hb.not_mem (hsub (mem_range_self t))
  refine ⟨f t, htU, V, hb, hpV, ?_⟩
  intro hycl
  rcases hb.closure_subset hycl with he | he
  · exact hy (he ▸ htU)
  · exact hyV he

variable [CompactSpace X]

include hX in
/-- Every open neighborhood in a dendrite contains an open neighborhood with finite boundary. -/
theorem exists_finite_boundary_neighborhood (p : X) {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ (frontier V).Finite := by
  classical
  have hcut (y : (Uᶜ : Set X)) := exists_pointBoundary_cut hX hU hp y.property
  choose c hc V hb hpV hyV using hcut
  have hcover : (Uᶜ : Set X) ⊆ ⋃ y : (Uᶜ : Set X), (closure (V y))ᶜ := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : (Uᶜ : Set X) ↦ (closure (V y))ᶜ) (fun _ ↦ isClosed_closure.isOpen_compl) hcover
  let W : Set X := ⋂ y ∈ F, V y
  have hWo : IsOpen W := isOpen_biInter_finset fun y _ ↦ (hb y).isOpen
  have hpW : p ∈ W := mem_iInter₂.mpr fun y _ ↦ hpV y
  have hWU : W ⊆ U := by
    intro x hx
    by_contra hxU
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hxU)
    exact hxy (subset_closure (mem_iInter₂.mp hx y hyF))
  refine ⟨W, hWo, hpW, hWU, ?_⟩
  apply (F.finite_toSet.image c).subset
  intro x hx
  by_contra hxC
  have hxW : x ∈ W := by
    apply mem_iInter₂.mpr
    intro y hy
    have hxcl : x ∈ closure (V y) :=
      closure_minimal (fun z hz ↦ subset_closure (mem_iInter₂.mp hz y hy))
        isClosed_closure hx.1
    rcases (hb y).closure_subset hxcl with he | he
    · exact False.elim (hxC ⟨y, hy, he.symm⟩)
    · exact he
  apply hx.2
  rw [hWo.interior_eq]
  exact hxW

end TopologyByExample.DendriteTheory
