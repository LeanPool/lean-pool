/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
public import LeanPool.TopologyByExample.Theorems.PathlessConeTransfers
import Mathlib.Order.Zorn

/-!
# Spaces with a closed point

A topological space has a closed point if some singleton `{x}` is closed. This auxiliary
property holds for every nonempty T₁ space, every nonempty compact T₀ space, and every
open extension or uniform/pathless cone, and passes through products, sums, closed
extensions, and closed-point wedges.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- A space has a closed point if some singleton is closed. -/
class HasClosedPoint (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a closed singleton. -/
  exists_isClosed : ∃ x : X, IsClosed ({x} : Set X)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Having a closed point implies nonemptiness. -/
theorem nonempty_of_hasClosedPoint [HasClosedPoint X] : Nonempty X :=
  let ⟨x, _⟩ := HasClosedPoint.exists_isClosed (X := X); ⟨x⟩

/-- A homeomorphism preserves having a closed point. -/
theorem Homeomorph.hasClosedPoint_iff (e : X ≃ₜ Y) :
    HasClosedPoint X ↔ HasClosedPoint Y := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e x, ?_⟩
    simpa only [image_singleton] using e.isClosedMap _ hx
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    simpa only [image_singleton] using e.symm.isClosedMap _ hy

/-- Every nonempty T₁ space has a closed point. -/
theorem hasClosedPoint_of_t1Space [T1Space X] [Nonempty X] : HasClosedPoint X :=
  ⟨Classical.arbitrary X, isClosed_singleton⟩

/-- Every nonempty compact T₀ space has a closed point (by Zorn's lemma on nonempty closed sets). -/
theorem hasClosedPoint_of_compactSpace_t0Space [CompactSpace X] [T0Space X] [Nonempty X] :
    HasClosedPoint X := by
  let S : Set (Set X) := {F | IsClosed F ∧ F.Nonempty}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ S, ∀ a ∈ c, lb ⊆ a := by
    intro c hcS hch hne
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun F hF ↦ (hcS hF).1, ?_⟩, fun a ha ↦ sInter_subset_of_mem ha⟩
    have : Nonempty c := hne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := fun A hA B hB ↦ by
      rcases hch.total hA hB with hAB | hBA
      · exact ⟨A, hA, Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Subset.rfl⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      hdir (fun F hF ↦ (hcS hF).2) (fun F hF ↦ (hcS hF).1.isCompact)
      (fun F hF ↦ (hcS hF).1)
  obtain ⟨M, -, hMS, hmin⟩ := zorn_superset_nonempty S
    (fun c hcS hch hne ↦ hchain c hcS hch hne) univ ⟨isClosed_univ, univ_nonempty⟩
  obtain ⟨x, hxM⟩ := hMS.2
  refine ⟨x, ?_⟩
  have hcl_sub : closure ({x} : Set X) ⊆ M :=
    closure_minimal (singleton_subset_iff.mpr hxM) hMS.1
  have hcl_eq : closure ({x} : Set X) = M :=
    Subset.antisymm hcl_sub (hmin ⟨isClosed_closure, ⟨x, subset_closure rfl⟩⟩ hcl_sub)
  have hsing : M = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hxM)
    intro y hyM
    have hy_cl_sub : closure ({y} : Set X) ⊆ M :=
      closure_minimal (singleton_subset_iff.mpr hyM) hMS.1
    have hy_cl_eq : closure ({y} : Set X) = M :=
      Subset.antisymm hy_cl_sub (hmin ⟨isClosed_closure, ⟨y, subset_closure rfl⟩⟩ hy_cl_sub)
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr (hcl_eq.symm ▸ hyM)
    have hyx : y ⤳ x := specializes_iff_mem_closure.mpr (hy_cl_eq.symm ▸ hxM)
    exact (hyx.antisymm hxy).eq
  exact hsing ▸ hMS.1

/-- The open extension always has a closed point (the adjoined point). -/
theorem hasClosedPoint_openExtension : HasClosedPoint (OpenExtension X) :=
  ⟨OpenExtension.point, OpenExtension.isClosed_singleton_point⟩

/-- The closed extension preserves having a closed point. -/
theorem hasClosedPoint_closedExtension [HasClosedPoint X] :
    HasClosedPoint (ClosedExtension X) := by
  obtain ⟨x, hx⟩ := HasClosedPoint.exists_isClosed (X := X)
  refine ⟨ClosedExtension.some x, ?_⟩
  simpa only [image_singleton] using
    ClosedExtension.isClosedEmbedding_some.isClosedMap _ hx

/-- The uniform-height cone always has a closed point (the apex). -/
theorem hasClosedPoint_uniformCone : HasClosedPoint (UniformCone X) :=
  ⟨UniformCone.apex, UniformCone.isClosed_singleton_apex⟩

/-- The pathless cone always has a closed point (the apex). -/
theorem hasClosedPoint_pathlessCone : HasClosedPoint (PathlessCone X) :=
  ⟨PathlessCone.apex, PathlessCone.isClosed_singleton_apex⟩

/-- The product of two spaces with closed points has a closed point. -/
theorem hasClosedPoint_prod [HasClosedPoint X] [HasClosedPoint Y] :
    HasClosedPoint (X × Y) := by
  obtain ⟨x, hx⟩ := HasClosedPoint.exists_isClosed (X := X)
  obtain ⟨y, hy⟩ := HasClosedPoint.exists_isClosed (X := Y)
  refine ⟨(x, y), ?_⟩
  simpa only [singleton_prod_singleton] using hx.prod hy

/-- The disjoint sum has a closed point if the left summand does. -/
theorem hasClosedPoint_sum_left [HasClosedPoint X] : HasClosedPoint (X ⊕ Y) := by
  obtain ⟨x, hx⟩ := HasClosedPoint.exists_isClosed (X := X)
  refine ⟨Sum.inl x, ?_⟩
  simpa only [image_singleton] using IsClosedEmbedding.inl.isClosedMap _ hx

/-- The disjoint sum has a closed point if the right summand does. -/
theorem hasClosedPoint_sum_right [HasClosedPoint Y] : HasClosedPoint (X ⊕ Y) := by
  obtain ⟨y, hy⟩ := HasClosedPoint.exists_isClosed (X := Y)
  refine ⟨Sum.inr y, ?_⟩
  simpa only [image_singleton] using IsClosedEmbedding.inr.isClosedMap _ hy

end TopologyByExample
