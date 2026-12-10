/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NovakSquare

/-!
# Compact subsets of Novak's space

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter
namespace TopologyByExample.NovakSpace
open NovakAccumulation NovakInvolution

/-- Every ambient closed subset contained in Novak's underlying set is finite. -/
theorem finite_of_closed_subset {K : Set (Ultrafilter ℕ)} (hK : IsClosed K)
    (hsub : K ⊆ underlying) : K.Finite := by
  classical
  by_contra hi
  have hI : K.Infinite := hi
  have hJ : (extension '' K).Infinite := hI.image extension_involutive.injective.injOn
  let f := hJ.natEmbedding
  let B : Set (Ultrafilter ℕ) := range (fun n ↦ (f n).val)
  have hB : B.Infinite := infinite_range_of_injective (Subtype.val_injective.comp f.injective)
  have hBJ : B ⊆ extension '' K := by rintro _ ⟨n, rfl⟩; exact (f n).property
  obtain ⟨p, hp, hpc, -⟩ := meets_accumulation ⟨B, countable_range _, hB⟩
  have hjc : IsClosed (extension '' K) := homeomorph.isClosedMap _ hK
  obtain ⟨q, hqK, hqp⟩ := (closure_minimal hBJ hjc) hpc
  have hq : q ∈ selected := by
    rcases hsub hqK with h | h
    · have hpp : p ∈ principals := hqp ▸ (extension_mem_principals_iff q).mpr h
      exact False.elim (disjoint_left.mp selected_disjoint_principals hp hpp)
    · exact h
  exact disjoint_left.mp selected_disjoint_image hp ⟨q, hq, hqp⟩

/-- Every compact subset of Novak's space is finite. -/
theorem finite_of_isCompact {K : Set Carrier} (hK : IsCompact K) : K.Finite := by
  have hf : (Subtype.val '' K : Set (Ultrafilter ℕ)).Finite :=
    finite_of_closed_subset (hK.image continuous_subtype_val).isClosed
      (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  exact hf.of_finite_image Subtype.val_injective.injOn

end TopologyByExample.NovakSpace
