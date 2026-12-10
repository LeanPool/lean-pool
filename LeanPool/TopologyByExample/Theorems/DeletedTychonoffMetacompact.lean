/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank

/-!
# Failure of metacompactness in the deleted Tychonoff plank

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology OnePoint
namespace TopologyByExample.DeletedTychonoffPlank

/-- The top edge is a closed embedded copy of the countable ordinals. -/
theorem isClosedEmbedding_mkCoe_infty :
    IsClosedEmbedding (fun x : OmegaOne ↦ mkCoe x ∞) := by
  refine ⟨IsEmbedding.of_comp (continuous_mkCoe_left _)
    (continuous_fst.comp continuous_subtype_val) isOpenEmbedding_coe.isEmbedding, ?_⟩
  have he : range (fun x : OmegaOne ↦ mkCoe x ∞) =
      (fun z : DeletedTychonoffPlank ↦ z.val.2) ⁻¹' {∞} := by
    ext ⟨⟨x, y⟩, hz⟩
    constructor
    · rintro ⟨a, ha⟩
      exact congrArg (fun z : DeletedTychonoffPlank ↦ z.val.2) ha.symm
    · intro hy
      change y = ∞ at hy
      subst y
      cases x with
      | infty => exact (hz rfl).elim
      | coe a => exact ⟨a, rfl⟩
  rw [he]
  exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- The deleted Tychonoff plank is not metacompact. -/
theorem not_metacompactSpace : ¬ MetacompactSpace DeletedTychonoffPlank := by
  intro h
  let := h
  let : MetacompactSpace OmegaOne := isClosedEmbedding_mkCoe_infty.metacompactSpace
  exact OmegaOne.not_compactSpace compactSpace_of_metacompactSpace_of_countablyCompactSpace

end TopologyByExample.DeletedTychonoffPlank
