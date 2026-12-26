/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidConnectivity

/-! # Graphic blocks and matroid components -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
open Theorie.Matroides

open scoped Matroid

section GraphicBlocks
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem Network.graphicMatroid_component_singleton_iff (G : Network V E)
    (e : G.graphicMatroid.E) :
    matroidComponent G.graphicMatroid e = {e} ↔
      G.tail e.val = G.head e.val ∨
        ¬ (G.restrictEdges (Finset.univ.erase e.val)).Reaches
          (G.tail e.val) (G.head e.val) := by
  rw [matroidComponent_eq_singleton_iff, G.graphicMatroid_isLoop_iff,
    G.graphicMatroid_isColoop_iff]

/-- Restrict to an edge set and to the vertices incident to those edges. -/
noncomputable def Network.incidentSubnetwork (G : Network V E)
    (S : Finset E) : Network (↥(incidentVerticesFinset G S)) (↥S) where
  tail e := ⟨G.tail e.val, (mem_incidentVerticesFinset G S _).mpr
    ⟨e.val, e.property, Or.inl rfl⟩⟩
  head e := ⟨G.head e.val, (mem_incidentVerticesFinset G S _).mpr
    ⟨e.val, e.property, Or.inr rfl⟩⟩

omit [Fintype E] [DecidableEq E] in
theorem Network.incidentSubnetwork_tail (G : Network V E)
    (S : Finset E) (e : ↥S) :
    ((G.incidentSubnetwork S).tail e).val = G.tail e.val := rfl

omit [Fintype E] [DecidableEq E] in
theorem Network.incidentSubnetwork_head (G : Network V E)
    (S : Finset E) (e : ↥S) :
    ((G.incidentSubnetwork S).head e).val = G.head e.val := rfl

omit [Fintype E] [DecidableEq E] in
theorem Network.incidentSubnetwork_every_vertex_incident (G : Network V E)
    (S : Finset E) (v : ↥(incidentVerticesFinset G S)) :
    ∃ e : ↥S, (G.incidentSubnetwork S).tail e = v ∨
      (G.incidentSubnetwork S).head e = v := by
  obtain ⟨e, he, ht | hh⟩ := (mem_incidentVerticesFinset G S v.val).mp v.property
  · exact ⟨⟨e, he⟩, Or.inl (Subtype.ext ht)⟩
  · exact ⟨⟨e, he⟩, Or.inr (Subtype.ext hh)⟩

end GraphicBlocks

section VertexEmbedding
variable {U V E : Type*}

theorem network_adj_iff_of_vertexEmbedding
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (a b : U) :
    H.Adj a b ↔ G.Adj (i a) (i b) := by
  have hs (x y : U) : H.Step x y ↔ G.Step (i x) (i y) := by
    constructor
    · rintro ⟨e, he₁, he₂⟩
      exact ⟨e, (ht e).symm.trans (congrArg i he₁),
        (hh e).symm.trans (congrArg i he₂)⟩
    · rintro ⟨e, he₁, he₂⟩
      exact ⟨e, i.injective ((ht e).trans he₁),
        i.injective ((hh e).trans he₂)⟩
  exact or_congr (hs a b) (hs b a)

theorem network_reaches_iff_of_vertexEmbedding
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (a b : U) :
    H.Reaches a b ↔ G.Reaches (i a) (i b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      exact ih.tail ((network_adj_iff_of_vertexEmbedding H G i ht hh _ _).mp hs)
  · intro h
    have liftPath : ∀ {v : V}, G.Reaches (i a) v →
        ∃ u : U, i u = v ∧ H.Reaches a u := by
      intro v hv
      induction hv with
      | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hs ih =>
        obtain ⟨u, hu, hr⟩ := ih
        rcases hs with ⟨e, he₁, he₂⟩ | ⟨e, he₁, he₂⟩
        · have he : H.tail e = u := i.injective ((ht e).trans (he₁.trans hu.symm))
          exact ⟨H.head e, (hh e).trans he₂,
            hr.tail (Or.inl ⟨e, he, rfl⟩)⟩
        · have he : H.head e = u := i.injective ((hh e).trans (he₂.trans hu.symm))
          exact ⟨H.tail e, (ht e).trans he₁,
            hr.tail (Or.inr ⟨e, rfl, he⟩)⟩
    obtain ⟨u, hu, hr⟩ := liftPath h
    have he : u = b := i.injective hu
    exact he ▸ hr

end VertexEmbedding

section VertexEmbeddingForests
variable {U V E : Type*} [DecidableEq E]

theorem network_forest_iff_of_vertexEmbedding
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (S : Finset E) :
    H.IsEdgeForest S ↔ G.IsEdgeForest S := by
  have hr (e : E) :
      (H.restrictEdges (S.erase e)).Reaches (H.tail e) (H.head e) ↔
        (G.restrictEdges (S.erase e)).Reaches (G.tail e) (G.head e) := by
    have h := network_reaches_iff_of_vertexEmbedding
      (H.restrictEdges (S.erase e)) (G.restrictEdges (S.erase e)) i
      (fun f => ht f.val) (fun f => hh f.val) (H.tail e) (H.head e)
    simpa only [ht e, hh e] using h
  unfold Network.IsEdgeForest
  constructor
  · intro h e he hreach
    exact h e he ((hr e).mpr hreach)
  · intro h e he hreach
    exact h e he ((hr e).mp hreach)

theorem network_circuit_iff_of_vertexEmbedding
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (C : Finset E) :
    IsCircuit H C ↔ IsCircuit G C := by
  unfold IsCircuit
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨fun h => hn ((network_forest_iff_of_vertexEmbedding H G i ht hh C).mpr h), ?_⟩
    intro S hS
    exact (network_forest_iff_of_vertexEmbedding H G i ht hh S).mp (hm S hS)
  · rintro ⟨hn, hm⟩
    refine ⟨fun h => hn ((network_forest_iff_of_vertexEmbedding H G i ht hh C).mp h), ?_⟩
    intro S hS
    exact (network_forest_iff_of_vertexEmbedding H G i ht hh S).mpr (hm S hS)

omit [DecidableEq E] in
theorem network_independent_iff_of_vertexEmbedding [Finite U] [Finite V]
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (S : Finset E) :
    H.IsEdgeIndependent S ↔ G.IsEdgeIndependent S := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  rw [H.isEdgeIndependent_iff_forest, G.isEdgeIndependent_iff_forest]
  exact network_forest_iff_of_vertexEmbedding H G i ht hh S

end VertexEmbeddingForests

section IncidentMatroid
variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem network_graphicMatroid_eq_of_vertexEmbedding [Finite E]
    (H : Network U E) (G : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) :
    H.graphicMatroid = G.graphicMatroid := by
  let := Fintype.ofFinite E
  apply Matroid.ext_indep
  · simp
  intro I _
  rw [H.graphicMatroid_indep_set_iff, G.graphicMatroid_indep_set_iff]
  exact network_independent_iff_of_vertexEmbedding H G i ht hh I.toFinite.toFinset

omit [Fintype U] [Fintype E] in
theorem Network.incidentSubnetwork_graphicMatroid (G : Network V E)
    (S : Finset E) :
    (G.incidentSubnetwork S).graphicMatroid = (G.restrictEdges S).graphicMatroid := by
  classical
  exact network_graphicMatroid_eq_of_vertexEmbedding
    (G.incidentSubnetwork S) (G.restrictEdges S)
    (Function.Embedding.subtype _) (fun _ => rfl) (fun _ => rfl)

omit [Fintype U] [Fintype E] in
theorem Network.restrictEdges_graphicMatroid_map [Finite E] (G : Network V E)
    (S : Finset E) :
    (G.restrictEdges S).graphicMatroid.mapEmbedding (Function.Embedding.subtype _) =
      G.graphicMatroid ↾ (S : Set E) := by
  classical
  let := Fintype.ofFinite E
  apply Matroid.ext_indep
  · simp
  intro I hI
  have hIS : I ⊆ (S : Set E) := by
    simpa using hI
  rw [Matroid.mapEmbedding_indep_iff, Matroid.restrict_indep_iff]
  let J : Set ↥S := Set.preimage Subtype.val I
  let T : Finset ↥S := J.toFinite.toFinset
  have hT : (T : Set ↥S) = J := Set.Finite.coe_toFinset _
  have hJI : Set.image Subtype.val J = I := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro he
      exact ⟨⟨e, hIS he⟩, he, rfl⟩
  have hset : (↑(T.image Subtype.val) : Set E) = I := by
    rw [Finset.coe_image, hT, hJI]
  have hind : (G.restrictEdges S).graphicMatroid.Indep J ↔ G.graphicMatroid.Indep I := by
    rw [← hT, ← hset, Network.graphicMatroid_indep_iff, Network.graphicMatroid_indep_iff]
    unfold Network.IsEdgeIndependent
    rw [G.edgeRank_restrictEdges S T, Finset.card_image_of_injective T Subtype.val_injective]
  constructor
  · intro h
    exact ⟨hind.mp h.1, hIS⟩
  · intro h
    refine ⟨hind.mpr h.1, ?_⟩
    intro e he
    exact ⟨⟨e, hIS he⟩, rfl⟩

end IncidentMatroid

section GraphicRestrictionConnectedness
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.incidentSubnetwork_connected_iff_restrict [Finite E]
    (G : Network V E) (S : Finset E) :
    MatroidCircuitConnected (G.incidentSubnetwork S).graphicMatroid ↔
      MatroidCircuitConnected (G.graphicMatroid ↾ (S : Set E)) := by
  let := Fintype.ofFinite E
  rw [G.incidentSubnetwork_graphicMatroid]
  rw [← G.restrictEdges_graphicMatroid_map S]
  exact (matroid_mapEmbedding_connected_iff _ _).symm

end GraphicRestrictionConnectedness

section GraphicBlocks
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- An edge set whose incident network satisfies the connectivity conditions for a graphic block. -/
def Network.IsGraphicBlockCandidate (G : Network V E) (S : Finset E) : Prop :=
  S.Nonempty ∧ (S.card = 1 ∨
    ∃ hl : ∀ e : ↥S, (G.incidentSubnetwork S).tail e ≠ (G.incidentSubnetwork S).head e,
      (∀ u v, (G.incidentSubnetwork S).Reaches u v) ∧
        IsNonseparable (G.incidentSubnetwork S) hl)

omit [Fintype E] in
/-- An inclusion-maximal candidate for a graphic block. -/
def Network.IsGraphicBlock (G : Network V E) (S : Finset E) : Prop :=
  G.IsGraphicBlockCandidate S ∧
    ∀ T : Finset E, S ⊆ T → G.IsGraphicBlockCandidate T → T = S

omit [Fintype E] in
theorem Network.isGraphicBlockCandidate_iff_restrict_connected [Finite E]
    (G : Network V E) (S : Finset E) :
    G.IsGraphicBlockCandidate S ↔
      S.Nonempty ∧ MatroidCircuitConnected (G.graphicMatroid ↾ (S : Set E)) := by
  classical
  let := Fintype.ofFinite E
  rw [← G.incidentSubnetwork_connected_iff_restrict S]
  let H := G.incidentSubnetwork S
  constructor
  · rintro ⟨hne, hs | ⟨hl, hc, hn⟩⟩
    · refine ⟨hne, ?_⟩
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hs
      apply matroidCircuitConnected_of_subsingleton
      constructor
      intro a b
      apply Subtype.ext
      apply Subtype.ext
      have ha := a.val.property
      have hb := b.val.property
      have hsub : S ⊆ ({e} : Finset E) := he.le
      have hae := Finset.mem_singleton.mp (hsub ha)
      have hbe := Finset.mem_singleton.mp (hsub hb)
      exact hae.trans hbe.symm
    · exact ⟨hne, H.graphicMatroid_connected_of_nonseparable hl hc hn⟩
  · rintro ⟨hne, hm⟩
    refine ⟨hne, ?_⟩
    by_cases hs : S.card = 1
    · exact Or.inl hs
    · right
      have hcard : 1 < S.card := by
        have hp := Finset.card_pos.mpr hne
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      have he : ∃ a b : ↥S, a ≠ b :=
        ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
      have hl := (H.loopless_bridgeless_of_graphicMatroid_connected hm he).1
      have hi := G.incidentSubnetwork_every_vertex_incident S
      exact ⟨hl, H.reaches_all_of_graphicMatroid_connected hi hm,
        H.nonseparable_of_graphicMatroid_connected hl hi he hm⟩

end GraphicBlocks

section GraphicBlockIdentification
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.isGraphicBlock_iff_maximalConnectedRestriction [Finite E]
    (G : Network V E) (S : Finset E) :
    G.IsGraphicBlock S ↔
      IsMaximalConnectedRestriction G.graphicMatroid (S : Set E) := by
  classical
  let := Fintype.ofFinite E
  constructor
  · rintro ⟨hs, hmax⟩
    obtain ⟨hne, hc⟩ := (G.isGraphicBlockCandidate_iff_restrict_connected S).mp hs
    refine ⟨by simpa using hne, by simp, hc, ?_⟩
    intro T hST _ hT
    let U := T.toFinite.toFinset
    have hU : (U : Set E) = T := by simp [U]
    have hSU : S ⊆ U := by
      intro e he
      have ht := hST he
      simpa [U] using ht
    have hu : G.IsGraphicBlockCandidate U := by
      apply (G.isGraphicBlockCandidate_iff_restrict_connected U).mpr
      refine ⟨hne.mono hSU, ?_⟩
      rw [hU]
      exact hT
    have heq := hmax U hSU hu
    exact hU.symm.trans (congrArg (fun X : Finset E => (X : Set E)) heq)
  · rintro ⟨hne, _, hc, hmax⟩
    refine ⟨(G.isGraphicBlockCandidate_iff_restrict_connected S).mpr
      ⟨by simpa using hne, hc⟩, ?_⟩
    intro T hST hT
    have ht := (G.isGraphicBlockCandidate_iff_restrict_connected T).mp hT
    have hsub : (S : Set E) ⊆ (T : Set E) := hST
    have heq := hmax (T : Set E) hsub (by simp) ht.2
    exact Finset.coe_injective heq

omit [Fintype E] in
theorem Network.isGraphicBlock_iff_componentSupport [Finite E]
    (G : Network V E) (S : Finset E) :
    G.IsGraphicBlock S ↔
      ∃ e : G.graphicMatroid.E, (S : Set E) = matroidComponentSupport G.graphicMatroid e := by
  let := Fintype.ofFinite E
  rw [G.isGraphicBlock_iff_maximalConnectedRestriction]
  exact isMaximalConnectedRestriction_iff_componentSupport _ _

theorem Network.isGraphicBlock_singleton_iff (G : Network V E) (e : E) :
    G.IsGraphicBlock {e} ↔ G.tail e = G.head e ∨
      ¬ (G.restrictEdges (Finset.univ.erase e)).Reaches (G.tail e) (G.head e) := by
  classical
  let x : G.graphicMatroid.E := ⟨e, by simp⟩
  have hx : matroidComponentSupport G.graphicMatroid x = ({e} : Set E) ↔
      matroidComponent G.graphicMatroid x = {x} := by
    constructor
    · intro h
      ext y
      constructor
      · intro hy
        have hyS : y.val ∈ matroidComponentSupport G.graphicMatroid x := ⟨y, hy, rfl⟩
        rw [h] at hyS
        exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hyS))
      · intro hy
        have heq := Set.mem_singleton_iff.mp hy
        subst y
        exact mem_matroidComponent_self _ _
    · intro h
      unfold matroidComponentSupport
      rw [h]
      simp [x]
  rw [← G.graphicMatroid_component_singleton_iff x, ← hx]
  rw [G.isGraphicBlock_iff_componentSupport]
  constructor
  · rintro ⟨y, hy⟩
    have hym : y.val ∈ matroidComponentSupport G.graphicMatroid y :=
      (mem_matroidComponentSupport_iff _ y y).mpr (Or.inl rfl)
    rw [← hy] at hym
    have hey : y = x := Subtype.ext (by simpa using hym)
    subst y
    simpa using hy.symm
  · intro h
    exact ⟨x, by simpa using h.symm⟩

omit [DecidableEq E] [Fintype E] in
theorem network_graphicBlock_iff_of_vertexEmbedding
    {U : Type*} [Finite E] [Fintype U] (H : Network U E) (G : Network V E)
    (i : U ↪ V) (ht : ∀ e, i (H.tail e) = G.tail e)
    (hh : ∀ e, i (H.head e) = G.head e) (S : Finset E) :
    H.IsGraphicBlock S ↔ G.IsGraphicBlock S := by
  classical
  let := Fintype.ofFinite E
  rw [H.isGraphicBlock_iff_maximalConnectedRestriction,
    G.isGraphicBlock_iff_maximalConnectedRestriction,
    network_graphicMatroid_eq_of_vertexEmbedding H G i ht hh]

end GraphicBlockIdentification

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie.Matroides

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem graphicBlock_map_of_matroid_equiv [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) (hS : G.IsGraphicBlock S) :
    H.IsGraphicBlock (S.map f.toEmbedding) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  obtain ⟨a, ha⟩ := (G.isGraphicBlock_iff_componentSupport S).mp hS
  let x : H.graphicMatroid.E := ⟨f a.val, by simp⟩
  have hg : f '' G.graphicMatroid.E = H.graphicMatroid.E := by
    rw [G.graphicMatroid_ground, H.graphicMatroid_ground]
    exact Set.image_univ_of_surjective f.surjective
  have hc := (G.graphicMatroid_map_eq_iff_circuit H f).mp hm
  have ht := matroidComponentSupport_image_eq_of_circuit_equiv
    G.graphicMatroid H.graphicMatroid f hg hc a x rfl
  apply (H.isGraphicBlock_iff_componentSupport _).mpr
  refine ⟨x, ?_⟩
  rw [Finset.coe_map]
  change f '' (S : Set E) = matroidComponentSupport H.graphicMatroid x
  rw [ha]
  exact ht

end Theorie.Reseaux
namespace Theorie.Reseaux

open Theorie.Matroides

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem graphicBlock_map_iff_of_matroid_equiv [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) :
    G.IsGraphicBlock S ↔ H.IsGraphicBlock (S.map f.toEmbedding) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  constructor
  · exact graphicBlock_map_of_matroid_equiv G H f hm S
  · intro hS
    have hc := (G.graphicMatroid_map_eq_iff_circuit H f).mp hm
    have hi : H.graphicMatroid.mapEquiv f.symm = G.graphicMatroid := by
      apply (H.graphicMatroid_map_eq_iff_circuit G f.symm).mpr
      intro C
      simpa using (hc (f.symm '' C)).symm
    have ht := graphicBlock_map_of_matroid_equiv H G f.symm hi
      (S.map f.toEmbedding) hS
    have heq : (S.map f.toEmbedding).map f.symm.toEmbedding = S := by
      ext e
      simp
    rw [heq] at ht
    exact ht

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section LocalMatroidTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem incidentSubnetwork_matroid_equiv [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset E) :
    (G.incidentSubnetwork S).graphicMatroid.mapEquiv (whitneyLocalEdgeEquiv f S) =
      (H.incidentSubnetwork (S.map f.toEmbedding)).graphicMatroid := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let T := S.map f.toEmbedding
  let g := whitneyLocalEdgeEquiv f S
  let i : ↥S ↪ E := Function.Embedding.subtype _
  let j : ↥T ↪ F := Function.Embedding.subtype _
  have hG : (G.incidentSubnetwork S).graphicMatroid.mapEmbedding i =
      G.graphicMatroid ↾ (S : Set E) := by
    rw [G.incidentSubnetwork_graphicMatroid]
    exact G.restrictEdges_graphicMatroid_map S
  have hH : (H.incidentSubnetwork T).graphicMatroid.mapEmbedding j =
      H.graphicMatroid ↾ (T : Set F) := by
    rw [H.incidentSubnetwork_graphicMatroid]
    exact H.restrictEdges_graphicMatroid_map T
  have hT : (T : Set F) = f '' (S : Set E) := by
    rw [Finset.coe_map]
    rfl
  have hr : (G.graphicMatroid ↾ (S : Set E)).mapEquiv f =
      H.graphicMatroid ↾ (T : Set F) := by
    rw [matroid_mapEquiv_restrict_eq, hm, hT]
  apply ((G.incidentSubnetwork S).graphicMatroid_map_eq_iff_indep
    (H.incidentSubnetwork T) g).mpr
  intro I
  have h1 := matroid_mapEmbedding_image_indep_iff
    (G.incidentSubnetwork S).graphicMatroid i I
  have h2 := matroid_mapEmbedding_image_indep_iff
    (H.incidentSubnetwork T).graphicMatroid j (g '' I)
  rw [hG] at h1
  rw [hH] at h2
  have heq : j '' (g '' I) = f '' (i '' I) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [heq, ← hr] at h2
  change (G.incidentSubnetwork S).graphicMatroid.Indep I ↔
    (H.incidentSubnetwork T).graphicMatroid.Indep (g '' I)
  rw [← h1, ← h2, Matroid.mapEquiv_indep_iff]
  simp

end LocalMatroidTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie.Matroides

section BlockDecompositionUniqueness

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
theorem whitney_graphicBlock_eq_of_common_edge [Finite E]
    (G : Network V E) (A B : Finset E)
    (hA : G.IsGraphicBlock A) (hB : G.IsGraphicBlock B)
    (e : E) (heA : e ∈ A) (heB : e ∈ B) : A = B := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨a, ha⟩ := (G.isGraphicBlock_iff_componentSupport A).mp hA
  obtain ⟨b, hb⟩ := (G.isGraphicBlock_iff_componentSupport B).mp hB
  let x : G.graphicMatroid.E := ⟨e, by rw [G.graphicMatroid_ground]; exact Set.mem_univ e⟩
  have hxA : x.val ∈ matroidComponentSupport G.graphicMatroid a := by
    rw [← ha]
    exact heA
  have hxB : x.val ∈ matroidComponentSupport G.graphicMatroid b := by
    rw [← hb]
    exact heB
  rcases matroidComponent_eq_or_disjoint G.graphicMatroid a b with hab | hab
  · have hs : matroidComponentSupport G.graphicMatroid a =
        matroidComponentSupport G.graphicMatroid b := by
      unfold matroidComponentSupport
      rw [hab]
    ext y
    change y ∈ (A : Set E) ↔ y ∈ (B : Set E)
    rw [ha, hb, hs]
  · have hxa := (mem_matroidComponentSupport_iff G.graphicMatroid a x).mp hxA
    have hxb := (mem_matroidComponentSupport_iff G.graphicMatroid b x).mp hxB
    exact False.elim ((Set.disjoint_left.mp hab) hxa hxb)

end BlockDecompositionUniqueness

end Theorie.Reseaux
