/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.VertexDeletion
public import LeanPool.WhitneyTwoIsomorphism.Matroides.NonseparatingCocircuits
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidBlocks

/-!
# Nonseparating cocircuits of graphic matroids

Characterization by vertex stars in three-connected loopless networks.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section WhitneyVertexStarCocircuit

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype V] in
theorem whitney_threeConnected_vertexStar_nonempty [Finite V] (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (v : V) :
    (whitneyVertexStar G v).Nonempty := by
  classical
  let := Fintype.ofFinite V
  have h₂ : IsVertexConnected (G.simpleSupport hl) 2 :=
    isVertexConnected_mono (G.simpleSupport hl) (by decide) hc
  have ht := (G.isTwoVertexConnected_iff_isVertexConnected hl).mpr h₂
  by_contra hn
  have hi : ∀ e : E, G.tail e ≠ v ∧ G.head e ≠ v := by
    intro e
    apply not_or.mp
    intro he
    exact hn ⟨e, (whitney_mem_vertexStar_iff G hl v e).mpr he⟩
  have hall : ∀ w : V, w = v := fun w =>
    network_reaches_eq_of_no_incident G v hi (ht.2.1 v w)
  have hcard : Fintype.card V ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
  have hmin : 3 ≤ Fintype.card V := ht.1
  omega

theorem whitney_threeConnected_vertexStar_isCocircuit (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (v : V) :
    G.graphicMatroid.IsCocircuit (whitneyVertexStar G v : Set E) := by
  apply (G.graphicMatroid_isCocircuit_iff _).mpr
  exact singleton_cut_isBond_of_not_cutVertex G hl v
    (whitney_threeConnected_not_cutVertex G hl hc v)
    (whitney_threeConnected_vertexStar_nonempty G hl hc v)

end WhitneyVertexStarCocircuit

section WhitneyDeletionConnectedness

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Matroid deletion is represented by the incident subnetwork of the remaining edges. -/
theorem whitney_delete_connected_iff (G : Network V E) (B : Finset E) :
    MatroidCircuitConnected (G.graphicMatroid ＼ (B : Set E)) ↔
      MatroidCircuitConnected (G.incidentSubnetwork Bᶜ).graphicMatroid := by
  rw [Matroid.delete_eq_restrict, G.graphicMatroid_ground]
  have hs : (↑(Bᶜ) : Set E) = Set.univ \ (B : Set E) := by
    ext e
    simp
  rw [← hs]
  exact (G.incidentSubnetwork_connected_iff_restrict Bᶜ).symm

end WhitneyDeletionConnectedness

section WhitneyVertexDeletionMatroid

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Enumerate the subtype formed by omitting one element from a finite type. -/
noncomputable local instance instFintypeSubtypeNe (v : V) :
    Fintype {x : V // x ≠ v} := Fintype.ofFinite _

theorem whitneyDeleteVertex_matroid (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) :
    (whitneyDeleteVertex G hl v).graphicMatroid =
      (G.restrictEdges (whitneyVertexStar G v)ᶜ).graphicMatroid := by
  classical
  exact network_graphicMatroid_eq_of_vertexEmbedding
    (whitneyDeleteVertex G hl v)
    (G.restrictEdges (whitneyVertexStar G v)ᶜ)
    (Function.Embedding.subtype _)
    (fun _ => rfl) (fun _ => rfl)

theorem whitneyDeleteVertex_connected_iff (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) :
    MatroidCircuitConnected (whitneyDeleteVertex G hl v).graphicMatroid ↔
      MatroidCircuitConnected (G.graphicMatroid ＼ (whitneyVertexStar G v : Set E)) := by
  classical
  rw [whitneyDeleteVertex_matroid G hl v]
  rw [whitney_delete_connected_iff G (whitneyVertexStar G v)]
  rw [G.incidentSubnetwork_graphicMatroid]

end WhitneyVertexDeletionMatroid

section WhitneyNonseparatingForward

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_threeConnected_vertexStar_nonseparating (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (v : V) :
    whitneyNonseparatingCocircuit G.graphicMatroid
      (whitneyVertexStar G v : Set E) := by
  classical
  refine ⟨whitney_threeConnected_vertexStar_isCocircuit G hl hc v, ?_⟩
  apply (whitneyDeleteVertex_connected_iff G hl v).mp
  have ht := whitneyDeleteVertex_twoConnected G hl hc v
  have h₂ := ((whitneyDeleteVertex G hl v).isTwoVertexConnected_iff_isVertexConnected
    (whitneyDeleteVertex_loopless G hl v)).mpr ht
  have hi : ∀ w, ∃ e, (whitneyDeleteVertex G hl v).tail e = w ∨
      (whitneyDeleteVertex G hl v).head e = w := by
    intro w
    by_contra hn
    have hnone : ∀ e, (whitneyDeleteVertex G hl v).tail e ≠ w ∧
        (whitneyDeleteVertex G hl v).head e ≠ w := by
      intro e
      exact not_or.mp (fun he => hn ⟨e, he⟩)
    have hall : ∀ z, z = w := fun z =>
      network_reaches_eq_of_no_incident (whitneyDeleteVertex G hl v) w hnone (h₂.2.1 w z)
    have hcard : Fintype.card {x : V // x ≠ v} ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    have hmin := h₂.1
    omega
  exact ((whitneyDeleteVertex G hl v).graphicMatroid_connected_iff_twoVertexConnected
    (whitneyDeleteVertex_loopless G hl v) hi h₂.1).mpr h₂

end WhitneyNonseparatingForward

section WhitneyCutDeletion

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_cutDeletion_stable (G : Network V E) (U : Set V) :
    ∀ e : ↥((G.cutEdges U)ᶜ),
      ((G.incidentSubnetwork (G.cutEdges U)ᶜ).tail e).val ∈ U ↔
      ((G.incidentSubnetwork (G.cutEdges U)ᶜ).head e).val ∈ U := by
  classical
  intro e
  rw [G.incidentSubnetwork_tail, G.incidentSubnetwork_head]
  have hn : e.val ∉ G.cutEdges U := Finset.mem_compl.mp e.property
  rw [G.mem_cutEdges] at hn
  exact not_not.mp hn

end WhitneyCutDeletion

section WhitneyCutConfinement

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_cutDeletion_confined (G : Network V E) (U : Set V)
    (hc : MatroidCircuitConnected (G.graphicMatroid ＼ (G.cutEdges U : Set E))) :
    (∀ e : E, e ∉ G.cutEdges U → G.tail e ∈ U) ∨
      (∀ e : E, e ∉ G.cutEdges U → G.tail e ∉ U) := by
  classical
  let S := (G.cutEdges U)ᶜ
  let H := G.incidentSubnetwork S
  let W : Set ↥(incidentVerticesFinset G S) := {w | w.val ∈ U}
  have hm : MatroidCircuitConnected H.graphicMatroid :=
    (whitney_delete_connected_iff G (G.cutEdges U)).mp hc
  have hs : ∀ e : ↥S, H.tail e ∈ W ↔ H.head e ∈ W :=
    whitney_cutDeletion_stable G U
  have hr := H.reaches_all_of_graphicMatroid_connected
    (G.incidentSubnetwork_every_vertex_incident S) hm
  by_cases hex : ∃ e : E, e ∉ G.cutEdges U ∧ G.tail e ∈ U
  · left
    obtain ⟨e, he, hu⟩ := hex
    intro f hf
    let e₀ : ↥S := ⟨e, Finset.mem_compl.mpr he⟩
    let f₀ : ↥S := ⟨f, Finset.mem_compl.mpr hf⟩
    have ha : H.tail e₀ ∈ W := hu
    have hb := network_reaches_mem_of_stable H W hs ha
      (hr (H.tail e₀) (H.tail f₀))
    exact hb
  · right
    intro e he hu
    exact hex ⟨e, he, hu⟩

end WhitneyCutConfinement

section WhitneyContainedStar

variable {V E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem whitney_cut_contains_vertexStar (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (U : Set V)
    (hne : (G.cutEdges U).Nonempty)
    (hc : (∀ e : E, e ∉ G.cutEdges U → G.tail e ∈ U) ∨
      (∀ e : E, e ∉ G.cutEdges U → G.tail e ∉ U)) :
    ∃ v : V, (whitneyVertexStar G v).Nonempty ∧
      whitneyVertexStar G v ⊆ G.cutEdges U := by
  classical
  obtain ⟨e, he⟩ := hne
  have hcross := (G.mem_cutEdges U e).mp he
  have hend : (G.tail e ∈ U ∧ G.head e ∉ U) ∨
      (G.tail e ∉ U ∧ G.head e ∈ U) := by
    tauto
  have hstar : ∀ v : V,
      (G.tail e = v ∨ G.head e = v) →
      (∀ f : E, f ∉ G.cutEdges U →
        G.tail f ≠ v ∧ G.head f ≠ v) →
      (whitneyVertexStar G v).Nonempty ∧
        whitneyVertexStar G v ⊆ G.cutEdges U := by
    intro v hv hn
    refine ⟨⟨e, (whitney_mem_vertexStar_iff G hl v e).mpr hv⟩, ?_⟩
    intro f hf
    by_contra hnf
    rcases (whitney_mem_vertexStar_iff G hl v f).mp hf with ht | hh
    · exact (hn f hnf).1 ht
    · exact (hn f hnf).2 hh
  have hout : ∀ v : V, v ∉ U →
      (∀ f : E, f ∉ G.cutEdges U → G.tail f ∈ U) →
      ∀ f : E, f ∉ G.cutEdges U → G.tail f ≠ v ∧ G.head f ≠ v := by
    intro v hv hall f hf
    have ht := hall f hf
    have hs := not_not.mp (fun h => hf ((G.mem_cutEdges U f).mpr h))
    have hh := hs.mp ht
    exact ⟨fun h => hv (h ▸ ht), fun h => hv (h ▸ hh)⟩
  have hin : ∀ v : V, v ∈ U →
      (∀ f : E, f ∉ G.cutEdges U → G.tail f ∉ U) →
      ∀ f : E, f ∉ G.cutEdges U → G.tail f ≠ v ∧ G.head f ≠ v := by
    intro v hv hall f hf
    have ht := hall f hf
    have hs := not_not.mp (fun h => hf ((G.mem_cutEdges U f).mpr h))
    exact ⟨fun h => ht (h.symm ▸ hv), fun h => ht (hs.mpr (h.symm ▸ hv))⟩
  rcases hc with hc | hc
  · rcases hend with h | h
    · exact ⟨G.head e, hstar _ (Or.inr rfl) (hout _ h.2 hc)⟩
    · exact ⟨G.tail e, hstar _ (Or.inl rfl) (hout _ h.1 hc)⟩
  · rcases hend with h | h
    · exact ⟨G.tail e, hstar _ (Or.inl rfl) (hin _ h.1 hc)⟩
    · exact ⟨G.head e, hstar _ (Or.inr rfl) (hin _ h.2 hc)⟩

end WhitneyContainedStar

section WhitneyNonseparatingCharacterization

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_nonseparating_is_vertexStar (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (B : Finset E)
    (hB : whitneyNonseparatingCocircuit G.graphicMatroid (B : Set E)) :
    ∃ v : V, B = whitneyVertexStar G v := by
  classical
  have hb := (G.graphicMatroid_isCocircuit_iff B).mp hB.1
  obtain ⟨hne, ⟨U, hU⟩, hmin⟩ := hb
  have hc : MatroidCircuitConnected
      (G.graphicMatroid ＼ (G.cutEdges U : Set E)) := by
    rw [hU]
    exact hB.2
  have hneU : (G.cutEdges U).Nonempty := hU.symm ▸ hne
  obtain ⟨v, hv, hsub⟩ := whitney_cut_contains_vertexStar G hl U hneU
    (whitney_cutDeletion_confined G U hc)
  have hs : whitneyVertexStar G v ⊆ B := hU ▸ hsub
  exact ⟨v, (hmin {v} hv hs).symm⟩

/-- D1: the nonseparating cocircuits of a loopless 3-connected network
    are precisely its vertex stars. -/
theorem whitney_threeConnected_nonseparatingCocircuit_iff
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (B : Finset E) :
    whitneyNonseparatingCocircuit G.graphicMatroid (B : Set E) ↔
      ∃ v : V, B = whitneyVertexStar G v := by
  constructor
  · exact whitney_nonseparating_is_vertexStar G hl B
  · rintro ⟨v, rfl⟩
    exact whitney_threeConnected_vertexStar_nonseparating G hl hc v

end WhitneyNonseparatingCharacterization

end Theorie.Reseaux
