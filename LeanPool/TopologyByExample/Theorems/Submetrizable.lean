/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.Uniformity
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# Submetrizable spaces

A space is *submetrizable* if some metrizable topology on its underlying set is coarser than its
own topology. In Mathlib's order on topologies a finer topology is smaller, so the condition on a
topology `t` is `‹TopologicalSpace X› ≤ t`. No separation axiom is built into the definition; a
submetrizable space is nevertheless functionally Hausdorff, since the continuous real functions of
the coarser metrizable topology are continuous for the finer one.

## Main definitions

* `TopologyByExample.SubmetrizableSpace`: some coarser topology is metrizable.

## Main statements

* `TopologyByExample.SubmetrizableSpace.of_metrizableSpace`: a metrizable space is submetrizable.
* `TopologyByExample.SubmetrizableSpace.functionallyHausdorffSpace`: a submetrizable space is
  functionally Hausdorff.
* `TopologyByExample.SubmetrizableSpace.of_le`: a topology finer than a submetrizable one is
  submetrizable.
* `TopologyByExample.Homeomorph.submetrizableSpace_iff`: submetrizability is invariant under
  homeomorphism.

## Tags

submetrizable, metrizable, coarser topology, functionally Hausdorff

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample

/-- A space is *submetrizable* if some metrizable topology on its underlying set is coarser than
its own topology (in Mathlib's order on topologies, a coarser topology is larger). -/
@[MeasureTheory.unifIntegrable_iff_tendsto]
class SubmetrizableSpace (X : Type*) [τ : TopologicalSpace X] : Prop where
  /-- Some metrizable topology is coarser than the topology of the space. -/
  exists_metrizable_le : ∃ t : TopologicalSpace X, τ ≤ t ∧ @MetrizableSpace X t

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace SubmetrizableSpace

/-- A metrizable space is submetrizable: its own topology is a coarser metrizable topology. -/
instance (priority := 100) of_metrizableSpace [h : MetrizableSpace X] : SubmetrizableSpace X :=
  ⟨⟨_, le_rfl, h⟩⟩

/-- A topology finer than a submetrizable topology is submetrizable. -/
theorem of_le {Z : Type*} {t τ : TopologicalSpace Z} (hle : t ≤ τ)
    [h : @SubmetrizableSpace Z τ] : @SubmetrizableSpace Z t :=
  @SubmetrizableSpace.mk Z t ⟨h.exists_metrizable_le.choose,
    hle.trans h.exists_metrizable_le.choose_spec.1, h.exists_metrizable_le.choose_spec.2⟩

/-- A submetrizable space is functionally Hausdorff: the identity map to the coarser metrizable
topology is a continuous injection into a functionally Hausdorff space. -/
instance (priority := 100) functionallyHausdorffSpace [h : SubmetrizableSpace X] :
    FunctionallyHausdorffSpace X := by
  have hm := h.exists_metrizable_le.choose_spec.2
  have : @FunctionallyHausdorffSpace X h.exists_metrizable_le.choose := by
    let := h.exists_metrizable_le.choose
    infer_instance
  exact @FunctionallyHausdorffSpace.of_injective_continuous X X _ h.exists_metrizable_le.choose
    this id injective_id
    (@continuous_id_of_le X _ h.exists_metrizable_le.choose h.exists_metrizable_le.choose_spec.1)

end SubmetrizableSpace

/-- The discrete topology on a metric space is submetrizable (a check of the direction of the
order on topologies in the definition). -/
example {M : Type*} [MetricSpace M] : @SubmetrizableSpace M ⊥ :=
  @SubmetrizableSpace.of_le M ⊥ _ bot_le SubmetrizableSpace.of_metrizableSpace

namespace Homeomorph

private theorem submetrizableSpace_of (e : X ≃ₜ Y) [h : SubmetrizableSpace X] :
    SubmetrizableSpace Y := by
  have hle := h.exists_metrizable_le.choose_spec.1
  have hm := h.exists_metrizable_le.choose_spec.2
  refine ⟨⟨h.exists_metrizable_le.choose.induced e.symm, ?_, ?_⟩⟩
  · rw [← coinduced_le_iff_le_induced, e.symm.coinduced_eq]
    exact hle
  · exact @IsEmbedding.metrizableSpace Y X (h.exists_metrizable_le.choose.induced e.symm)
      h.exists_metrizable_le.choose hm e.symm
      (@IsEmbedding.mk Y X (h.exists_metrizable_le.choose.induced e.symm)
        h.exists_metrizable_le.choose e.symm
        (@IsInducing.induced Y X h.exists_metrizable_le.choose e.symm) e.symm.injective)

/-- Submetrizability is invariant under homeomorphism. -/
theorem submetrizableSpace_iff (e : X ≃ₜ Y) : SubmetrizableSpace X ↔ SubmetrizableSpace Y :=
  ⟨fun _ ↦ submetrizableSpace_of e, fun _ ↦ submetrizableSpace_of e.symm⟩

end Homeomorph

end TopologyByExample
