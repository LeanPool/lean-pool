/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Dendrites
public import LeanPool.TopologyByExample.Theorems.IndecomposableContinua

/-!
# Hereditary unicoherence of closed one-point unions

A closed two-piece cover with at most one common point cuts every connected
set into connected pieces. If both pieces are hereditarily unicoherent, so is
their union. These results apply to actual arc attachments, including the
degenerate starting dendrite.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X]

/-- Connected sets have connected traces on a closed cover meeting in at most one point. -/
theorem isPreconnected_inter_closed_piece {A B S : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hAB : (A ∩ B).Subsingleton) (hS : IsPreconnected S) : IsPreconnected (S ∩ A) := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hpre : IsPreconnected ((Subtype.val : S → X) ⁻¹' A) := by
    apply isPreconnected_left_of_closed_cover (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
    · rw [← preimage_union, hcover, preimage_univ]
    · apply Set.Subsingleton.isPreconnected
      intro x hx y hy
      exact Subtype.ext (hAB hx hy)
  have him := hpre.image Subtype.val continuous_subtype_val.continuousOn
  simpa only [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] using him

/-- A connected set meeting both pieces of a closed cover meets their intersection. -/
theorem nonempty_inter_closed_pieces {A B S : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hS : IsPreconnected S) (hSA : (S ∩ A).Nonempty) (hSB : (S ∩ B).Nonempty) :
    (S ∩ (A ∩ B)).Nonempty :=
  isPreconnected_closed_iff.mp hS A B hA hB (by rw [hcover]; exact subset_univ S) hSA hSB

/-- Hereditary unicoherence can be used on subsets of the range of a closed embedding. -/
theorem isPreconnected_inter_in_closedEmbedding {Y : Type*} [TopologicalSpace Y]
    {f : Y → X} (hf : IsClosedEmbedding f) (hY : HereditarilyUnicoherentSpace Y)
    {S T : Set X} (hS : IsCompact S) (hSc : IsPreconnected S)
    (hT : IsCompact T) (hTc : IsPreconnected T)
    (hSf : S ⊆ range f) (hTf : T ⊆ range f) : IsPreconnected (S ∩ T) := by
  have hSpre : IsPreconnected (f ⁻¹' S) := hf.isInducing.isPreconnected_image.mp (by
    rwa [image_preimage_eq_of_subset hSf])
  have hTpre : IsPreconnected (f ⁻¹' T) := hf.isInducing.isPreconnected_image.mp (by
    rwa [image_preimage_eq_of_subset hTf])
  have hi := hY _ _ (hf.isCompact_preimage hS) hSpre (hf.isCompact_preimage hT) hTpre
  have him := hi.image f hf.continuous.continuousOn
  rw [← preimage_inter, image_preimage_eq_of_subset (inter_subset_left.trans hSf)] at him
  exact him

/-- Two closed hereditarily unicoherent pieces meeting in at most one point have HUC union. -/
theorem hereditarilyUnicoherentSpace_closed_cover {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (hAB : (A ∩ B).Subsingleton)
    (hAH : ∀ S T : Set X, IsCompact S → IsPreconnected S → IsCompact T →
      IsPreconnected T → S ⊆ A → T ⊆ A → IsPreconnected (S ∩ T))
    (hBH : ∀ S T : Set X, IsCompact S → IsPreconnected S → IsCompact T →
      IsPreconnected T → S ⊆ B → T ⊆ B → IsPreconnected (S ∩ T)) :
    HereditarilyUnicoherentSpace X := by
  intro S T hS hSc hT hTc
  have hSA := isPreconnected_inter_closed_piece hA hB hcover hAB hSc
  have hTA := isPreconnected_inter_closed_piece hA hB hcover hAB hTc
  have hcover' : B ∪ A = univ := by rwa [union_comm]
  have hBA : (B ∩ A).Subsingleton := by rwa [inter_comm]
  have hSB := isPreconnected_inter_closed_piece hB hA hcover' hBA hSc
  have hTB := isPreconnected_inter_closed_piece hB hA hcover' hBA hTc
  have hleft : IsPreconnected ((S ∩ T) ∩ A) := by
    have h := hAH _ _ (hS.inter_right hA) hSA (hT.inter_right hA) hTA
      inter_subset_right inter_subset_right
    convert h using 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hright : IsPreconnected ((S ∩ T) ∩ B) := by
    have h := hBH _ _ (hS.inter_right hB) hSB (hT.inter_right hB) hTB
      inter_subset_right inter_subset_right
    convert h using 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hunion : (S ∩ T) ∩ A ∪ (S ∩ T) ∩ B = S ∩ T := by
    rw [← inter_union_distrib_left, hcover, inter_univ]
  by_cases hleftne : ((S ∩ T) ∩ A).Nonempty
  · by_cases hrightne : ((S ∩ T) ∩ B).Nonempty
    · obtain ⟨u, hu, huA⟩ := hleftne
      obtain ⟨v, hv, hvB⟩ := hrightne
      obtain ⟨p, hpS, hpAB⟩ := nonempty_inter_closed_pieces hA hB hcover hSc
        ⟨u, hu.1, huA⟩ ⟨v, hv.1, hvB⟩
      obtain ⟨q, hqT, hqAB⟩ := nonempty_inter_closed_pieces hA hB hcover hTc
        ⟨u, hu.2, huA⟩ ⟨v, hv.2, hvB⟩
      have hpT : p ∈ T := hAB hpAB hqAB ▸ hqT
      rw [← hunion]
      exact hleft.union p ⟨⟨hpS, hpT⟩, hpAB.1⟩ ⟨⟨hpS, hpT⟩, hpAB.2⟩ hright
    · rw [not_nonempty_iff_eq_empty.mp hrightne, union_empty] at hunion
      exact hunion ▸ hleft
  · rw [not_nonempty_iff_eq_empty.mp hleftne, empty_union] at hunion
    exact hunion ▸ hright

end TopologyByExample.DendriteTheory
