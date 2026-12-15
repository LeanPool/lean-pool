/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MonotoneMapsAndLimits
public import Mathlib.Topology.Separation.Regular

/-!
# Subcontinua of hereditarily unicoherent locally connected continua

Hereditary unicoherence is inherited by subspaces. In a compact Hausdorff
locally connected ambient space, each compact connected subset is locally
connected as well: intersections with closures of small connected ambient
neighborhoods provide a connected neighborhood basis.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Hereditary unicoherence is inherited by every subspace. -/
theorem HereditarilyUnicoherentSpace.subtype {X : Type*} [TopologicalSpace X]
    (hX : HereditarilyUnicoherentSpace X) (K : Set X) : HereditarilyUnicoherentSpace K := by
  intro A B hAc hA hBc hB
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [Set.image_inter Subtype.val_injective]
  exact hX _ _ (hAc.image continuous_subtype_val)
    (hA.image _ continuous_subtype_val.continuousOn) (hBc.image continuous_subtype_val)
    (hB.image _ continuous_subtype_val.continuousOn)

/-- Compact connected subspaces of locally connected compact Hausdorff HUC spaces
are locally connected. -/
theorem HereditarilyUnicoherentSpace.locallyConnectedSpace_subtype {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    (hX : HereditarilyUnicoherentSpace X) {K : Set X} (hKc : IsCompact K)
    (hK : IsPreconnected K) : LocallyConnectedSpace K := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype K x U).mp hU
  obtain ⟨W, ⟨hWo, hW⟩, hxW, hWV⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_isPreconnected (α := X)).exists_closure_subset hV
  refine ⟨Subtype.val ⁻¹' closure W, ?_, ?_, (preimage_mono hWV).trans hVU⟩
  · exact Filter.mem_of_superset ((hWo.preimage continuous_subtype_val).mem_nhds hxW)
      (preimage_mono subset_closure)
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_val]
    exact hX _ _ isClosed_closure.isCompact hW.closure hKc hK

end TopologyByExample
