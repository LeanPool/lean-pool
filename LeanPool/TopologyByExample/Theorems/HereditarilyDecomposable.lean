/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SineResolutionAtomic
public import LeanPool.TopologyByExample.Theorems.IndecomposableContinua
public import LeanPool.TopologyByExample.Theorems.ContinuumArcs

/-!
# Hereditary decomposability of sine resolutions

Compact monotone images of indecomposable spaces are indecomposable.
Applying this to every subcontinuum shows that a radial sine resolution
preserves hereditary decomposability: an indecomposable subcontinuum projects
to a point, then injects into the real height coordinate and is degenerate.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample

/-- Every indecomposable subcontinuum is degenerate. -/
def HereditarilyDecomposableSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsCompact S → IsPreconnected S → IndecomposableSpace S → S.Subsingleton

/-- A compact monotone surjection preserves indecomposability. -/
theorem IndecomposableSpace.of_surjective_monotone
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (hX : IndecomposableSpace X) {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) (hconn : HasConnectedFibers f) : IndecomposableSpace Y := by
  intro A B hAc hA hBc hB hcover
  have hpreA := isPreconnected_preimage_of_connectedFibers hf.isClosedMap hconn hA
    (by simp [range_eq_univ.mpr hs])
  have hpreB := isPreconnected_preimage_of_connectedFibers hf.isClosedMap hconn hB
    (by simp [range_eq_univ.mpr hs])
  have hprecover : (f ⁻¹' A) ∪ (f ⁻¹' B) = univ := by
    rw [← preimage_union, hcover, preimage_univ]
  rcases hX _ _ (hAc.isClosed.preimage hf).isCompact hpreA
      (hBc.isClosed.preimage hf).isCompact hpreB hprecover with h | h
  · left
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact show x ∈ f ⁻¹' A from h.symm ▸ mem_univ x
  · right
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact show x ∈ f ⁻¹' B from h.symm ▸ mem_univ x

/-- An indecomposable compact connected space that injects into the line is degenerate. -/
theorem IndecomposableSpace.subsingleton_of_injective_real
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [T2Space X]
    (hX : IndecomposableSpace X) {f : X → ℝ} (hf : Continuous f)
    (hinj : Function.Injective f) : Subsingleton X := by
  by_contra h
  let : Nontrivial X := not_subsingleton_iff_nontrivial.mp h
  let : ConnectedSpace X := ⟨inferInstance⟩
  obtain ⟨e⟩ := exists_homeomorph_unitInterval_of_injective_real hf hinj
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact hX.not_surjective_of_locallyConnected e.symm.continuous e.symm.surjective

/-- A space continuously injected into the real line is hereditarily decomposable. -/
theorem hereditarilyDecomposableSpace_of_injective_real
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → ℝ}
    (hf : Continuous f) (hinj : Function.Injective f) : HereditarilyDecomposableSpace X := by
  intro S hSc hS hI
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hsub := hI.subsingleton_of_injective_real (hf.comp continuous_subtype_val)
    (hinj.comp Subtype.val_injective)
  intro x hx y hy
  exact congrArg Subtype.val (@Subsingleton.elim S hsub ⟨x, hx⟩ ⟨y, hy⟩)

/-- The real line is hereditarily decomposable. -/
theorem hereditarilyDecomposableSpace_real : HereditarilyDecomposableSpace ℝ :=
  hereditarilyDecomposableSpace_of_injective_real continuous_id Function.injective_id

namespace SineInsertion

variable {X : Type*} [MetricSpace X]

/-- A radial sine point resolution preserves hereditary decomposability. -/
theorem hereditarilyDecomposableSpace_resolution (hX : HereditarilyDecomposableSpace X)
    (p : X) : HereditarilyDecomposableSpace (Resolution p) := by
  intro S hSc hS hI
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let R := projection p '' S
  let q : S → R := fun z ↦ ⟨projection p z.val, mem_image_of_mem _ z.property⟩
  have hq : Continuous q :=
    ((projection p).continuous.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hqconn : HasConnectedFibers q := by
    intro y
    convert hasConnectedFibers_restriction p hSc hS y.val using 1
    ext z
    simp [q, Subtype.ext_iff]
  have hR : R.Subsingleton := hX R (hSc.image (projection p).continuous)
    (hS.image _ (projection p).continuous.continuousOn)
    (hI.of_surjective_monotone hq hqs hqconn)
  have hinj : Function.Injective (fun z : S ↦ z.val.val.2) := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext _ he
    exact hR (mem_image_of_mem _ a.property) (mem_image_of_mem _ b.property)
  have hsub := hI.subsingleton_of_injective_real
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) hinj
  intro x hx y hy
  exact congrArg Subtype.val (@Subsingleton.elim S hsub ⟨x, hx⟩ ⟨y, hy⟩)

end SineInsertion
end TopologyByExample
