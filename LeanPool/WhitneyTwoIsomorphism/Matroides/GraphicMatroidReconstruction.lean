/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidNonseparating
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidWhitney

/-!
# Reconstruction of three-connected networks

Reconstruction of vertex equivalences and unoriented incidences from graphic matroid equivalences.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section WhitneyStarCorrespondence

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

theorem whitney_vertexStar_correspondence
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (v : V) :
    ∃! w : W, (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H w := by
  classical
  have hs : (whitneyVertexStar G v : Set E) ⊆ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  have hn := whitney_threeConnected_vertexStar_nonseparating G hlG hcG v
  have ht := (whitney_mapEquiv_nonseparatingCocircuit_iff
    G.graphicMatroid f (whitneyVertexStar G v : Set E) hs).mpr hn
  rw [hm] at ht
  have hmap : (↑((whitneyVertexStar G v).map f.toEmbedding) : Set F) =
      Set.image f (whitneyVertexStar G v : Set E) := by
    ext y
    change y ∈ (whitneyVertexStar G v).map f.toEmbedding ↔
      y ∈ Set.image f (whitneyVertexStar G v : Set E)
    exact Finset.mem_map
  rw [← hmap] at ht
  obtain ⟨w, hw⟩ : ∃ w : W,
      (whitneyVertexStar G v).map f.toEmbedding = whitneyVertexStar H w :=
    (whitney_threeConnected_nonseparatingCocircuit_iff H hlH hcH _).mp ht
  refine ⟨w, hw, ?_⟩
  intro z hz
  exact whitney_threeConnected_vertexStar_injective H hlH hcH
    (hz.symm.trans hw)

end WhitneyStarCorrespondence

section WhitneyVertexReconstruction

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

/-- Recover the image of a vertex from the edge map and its action on vertex stars. -/
noncomputable def whitneyVertexMap (v : V) : W :=
  Classical.choose (whitney_vertexStar_correspondence G H hlG hlH hcG hcH f hm v)

theorem whitneyVertexMap_star (v : V) :
    (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H (whitneyVertexMap G H hlG hlH hcG hcH f hm v) := by
  exact (Classical.choose_spec
    (whitney_vertexStar_correspondence G H hlG hlH hcG hcH f hm v)).1

theorem whitneyVertexMap_injective :
    Function.Injective (whitneyVertexMap G H hlG hlH hcG hcH f hm) := by
  classical
  intro v w heq
  apply whitney_threeConnected_vertexStar_injective G hlG hcG
  have hv := whitneyVertexMap_star G H hlG hlH hcG hcH f hm v
  have hw := whitneyVertexMap_star G H hlG hlH hcG hcH f hm w
  rw [heq] at hv
  have hmap := hv.trans hw.symm
  ext e
  have he : f e ∈ (whitneyVertexStar G v).map f.toEmbedding ↔
      f e ∈ (whitneyVertexStar G w).map f.toEmbedding := by rw [hmap]
  simpa using he

end WhitneyVertexReconstruction

section WhitneyVertexEquivalence

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

theorem whitneyVertexMap_surjective :
    Function.Surjective (whitneyVertexMap G H hlG hlH hcG hcH f hm) := by
  classical
  intro w
  have hmInv := whitney_mapEquiv_symm_eq G.graphicMatroid H.graphicMatroid f hm
  let v := whitneyVertexMap H G hlH hlG hcH hcG f.symm hmInv w
  refine ⟨v, ?_⟩
  apply whitney_threeConnected_vertexStar_injective H hlH hcH
  rw [← whitneyVertexMap_star G H hlG hlH hcG hcH f hm v]
  have hv : (whitneyVertexStar H w).map f.symm.toEmbedding =
      whitneyVertexStar G v :=
    whitneyVertexMap_star H G hlH hlG hcH hcG f.symm hmInv w
  rw [← hv]
  ext e
  simp

/-- The vertex equivalence recovered from an edge equivalence on vertex stars. -/
noncomputable def whitneyVertexEquiv : V ≃ W :=
  Equiv.ofBijective (whitneyVertexMap G H hlG hlH hcG hcH f hm)
    ⟨whitneyVertexMap_injective G H hlG hlH hcG hcH f hm,
      whitneyVertexMap_surjective G H hlG hlH hcG hcH f hm⟩

theorem whitneyVertexEquiv_star (v : V) :
    (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H (whitneyVertexEquiv G H hlG hlH hcG hcH f hm v) := by
  exact whitneyVertexMap_star G H hlG hlH hcG hcH f hm v

end WhitneyVertexEquivalence

section WhitneyIncidenceReconstruction

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

theorem whitneyVertexEquiv_incidence (v : V) (e : E) :
    (G.tail e = v ∨ G.head e = v) ↔
      (H.tail (f e) = whitneyVertexEquiv G H hlG hlH hcG hcH f hm v ∨
       H.head (f e) = whitneyVertexEquiv G H hlG hlH hcG hcH f hm v) := by
  classical
  rw [← whitney_mem_vertexStar_iff G hlG v e,
    ← whitney_mem_vertexStar_iff H hlH _ (f e),
    ← whitneyVertexEquiv_star G H hlG hlH hcG hcH f hm v]
  simp

omit [Fintype E] [Fintype F] in
/-- D2: a graphic matroid isomorphism between loopless 3-connected networks
    reconstructs a vertex equivalence preserving every edge incidence. -/
theorem whitney_threeConnected_reconstruction [Finite E] [Finite F]
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) :
    ∃ g : V ≃ W, ∀ (v : V) (e : E),
      (G.tail e = v ∨ G.head e = v) ↔
        (H.tail (f e) = g v ∨ H.head (f e) = g v) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  exact ⟨whitneyVertexEquiv G H hlG hlH hcG hcH f hm,
    whitneyVertexEquiv_incidence G H hlG hlH hcG hcH f hm⟩

end WhitneyIncidenceReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyConnectedVertexCard
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem whitney_connected_rank_univ
    (G : Network V E) (e : E)
    (hc : ∀ u v : V, G.Reaches u v) :
    G.edgeRank Finset.univ = Fintype.card V - 1 := by
  classical
  apply G.edgeRank_eq_card_sub_one_of_reaches Finset.univ (G.tail e)
  intro v
  exact G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ)
    (fun f => by
      let g : ↥(Finset.univ : Finset E) := ⟨f, Finset.mem_univ f⟩
      exact Relation.ReflTransGen.single (Or.inl ⟨g, rfl, rfl⟩))
    (hc v (G.tail e))

omit [Fintype E] [Fintype F] in
theorem whitney_connected_vertex_card_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (e : E) (hcG : ∀ u v : V, G.Reaches u v)
    (hcH : ∀ u v : W, H.Reaches u v) :
    Fintype.card V = Fintype.card W := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hr := whitney_edgeRank_map_eq G H f hm Finset.univ
  have hu : (Finset.univ : Finset E).map f.toEmbedding = Finset.univ := by
    ext x
    simp
  rw [hu, whitney_connected_rank_univ G e hcG,
    whitney_connected_rank_univ H (f e) hcH] at hr
  let : Nonempty V := ⟨G.tail e⟩
  let : Nonempty W := ⟨H.tail (f e)⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have hW : 0 < Fintype.card W := Fintype.card_pos
  omega

end WhitneyConnectedVertexCard
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyTwoVertexNetworks
variable {V W E F : Type*} [Fintype V] [Fintype W]

theorem whitneyTwoIsomorphic_of_two_vertices
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hV : Fintype.card V = 2) (hW : Fintype.card W = 2)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let p : V ≃ W := Fintype.equivOfCardEq (hV.trans hW.symm)
  have hall (a b : W) (hab : a ≠ b) (x : W) : x = a ∨ x = b := by
    have he : ({a, b} : Finset W) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hW]
      simp [hab]
    have hx : x ∈ ({a, b} : Finset W) := by
      rw [he]
      exact Finset.mem_univ x
    simpa using hx
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f
  intro e
  have hne : p (G.tail e) ≠ p (G.head e) := fun h => hlG e (p.injective h)
  rcases hall (H.tail (f e)) (H.head (f e)) (hlH (f e)) (p (G.tail e)) with ht | ht
  · left
    refine ⟨ht, ?_⟩
    rcases hall (H.tail (f e)) (H.head (f e)) (hlH (f e)) (p (G.head e)) with hh | hh
    · exact False.elim (hne (ht.trans hh.symm))
    · exact hh
  · right
    refine ⟨ht, ?_⟩
    rcases hall (H.tail (f e)) (H.head (f e)) (hlH (f e)) (p (G.head e)) with hh | hh
    · exact hh
    · exact False.elim (hne (ht.trans hh.symm))

end WhitneyTwoVertexNetworks
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyConnectedCardBound
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_connected_vertex_card_bounds
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hn : ∃ a b : E, a ≠ b) :
    2 ≤ Fintype.card V ∧ Fintype.card V ≤ Fintype.card E := by
  classical
  have hl := G.loopless_bridgeless_of_graphicMatroid_connected hc hn
  obtain ⟨e, f, hef⟩ := hn
  have hV : 2 ≤ Fintype.card V := by
    have hh : ({G.tail e, G.head e} : Finset V).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    simpa [hl.1 e] using hh
  have hr := whitney_connected_rank_univ G e
    (G.reaches_all_of_graphicMatroid_connected hi hc)
  have hd := (G.edgeRank_insert_eq_iff_reaches (Finset.univ.erase e) e).mpr (hl.2 e)
  have hu : insert e (Finset.univ.erase e) = (Finset.univ : Finset E) :=
    Finset.insert_erase (Finset.mem_univ e)
  rw [hu] at hd
  have hb := G.edgeRank_le_card (Finset.univ.erase e)
  rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ] at hb
  exact ⟨hV, by omega⟩

end WhitneyConnectedCardBound
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyTriangleInjectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_triangle_edgePair_injective
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hV : Fintype.card V = 3) (hE : Fintype.card E = 3) :
    Function.Injective G.edgePair := by
  classical
  intro e f hp
  by_contra hef
  have hn : ∃ a b : E, a ≠ b := ⟨e, f, hef⟩
  have hl := G.loopless_bridgeless_of_graphicMatroid_connected hc hn
  have hr := whitney_connected_rank_univ G e
    (G.reaches_all_of_graphicMatroid_connected hi hc)
  rw [hV] at hr
  have hk : ∃ k : E, k ∉ ({e, f} : Finset E) := by
    by_contra h
    have hu : ({e, f} : Finset E) = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact h ⟨x, hx⟩
    have hh := congrArg Finset.card hu
    simp [hef, hE] at hh
  obtain ⟨k, hk⟩ := hk
  have hke : k ≠ e := fun h => hk (by simp [h])
  have hkf : k ≠ f := fun h => hk (by simp [h])
  have hs : ({e, f} : Finset E) = Finset.univ.erase k := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x; exact Finset.mem_erase.mpr ⟨Ne.symm hke, Finset.mem_univ _⟩
      · have hx : x = f := Finset.mem_singleton.mp hx
        subst x; exact Finset.mem_erase.mpr ⟨Ne.symm hkf, Finset.mem_univ _⟩
    · simp [hef, hE]
  have hd := (G.edgeRank_insert_eq_iff_reaches (Finset.univ.erase k) k).mpr (hl.2 k)
  rw [Finset.insert_erase (Finset.mem_univ k), ← hs] at hd
  have hpar : (G.tail f = G.tail e ∧ G.head f = G.head e) ∨
      (G.tail f = G.head e ∧ G.head f = G.tail e) :=
    Sym2.eq_iff.mp hp.symm
  have hdep := G.not_isEdgeIndependent_of_parallel
    (S := ({e, f} : Finset E)) (e := e) (f := f)
    (by simp) (by simp) (Ne.symm hef) hpar
  apply hdep
  unfold Network.IsEdgeIndependent
  rw [← hd, hr]
  simp [hef]

end WhitneyTriangleInjectivity
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyThirdVertex
variable {V : Type*} [Fintype V]

theorem whitney_existsUnique_third_vertex
    (hV : Fintype.card V = 3) (a b : V) (hab : a ≠ b) :
    ∃! c : V, c ≠ a ∧ c ≠ b := by
  classical
  let S : Finset V := Finset.univ \ {a, b}
  have hs : S.card = 1 := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hV, hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs
  have hm (x : V) : x ∈ S ↔ x ≠ a ∧ x ≠ b := by
    simp [S, not_or]
  refine ⟨c, (hm c).mp ?_, ?_⟩
  · rw [hc]
    exact Finset.mem_singleton_self c
  · intro x hx
    have hh := (hm x).mpr hx
    rw [hc] at hh
    exact Finset.mem_singleton.mp hh

/-- The vertex opposite a selected edge in the three-vertex reconstruction. -/
noncomputable def whitneyThirdVertex
    (hV : Fintype.card V = 3) (a b : V) (hab : a ≠ b) : V :=
  Classical.choose (whitney_existsUnique_third_vertex hV a b hab)

theorem whitneyThirdVertex_spec
    (hV : Fintype.card V = 3) (a b : V) (hab : a ≠ b) :
    whitneyThirdVertex hV a b hab ≠ a ∧
      whitneyThirdVertex hV a b hab ≠ b :=
  (Classical.choose_spec (whitney_existsUnique_third_vertex hV a b hab)).1

theorem whitneyThirdVertex_eq_iff
    (hV : Fintype.card V = 3) (a b : V) (hab : a ≠ b) (x : V) :
    x = whitneyThirdVertex hV a b hab ↔ x ≠ a ∧ x ≠ b := by
  constructor
  · intro h
    rw [h]
    exact whitneyThirdVertex_spec hV a b hab
  · intro h
    exact (Classical.choose_spec (whitney_existsUnique_third_vertex hV a b hab)).2 x h

end WhitneyThirdVertex
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyTriangleEquivalence
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

/-- The edge-to-opposite-vertex equivalence of the triangle case. -/
noncomputable def whitneyTriangleOppositeEquiv
    (G : Network V E)
    (hV : Fintype.card V = 3) (hE : Fintype.card E = 3)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hp : Function.Injective G.edgePair) : E ≃ V := by
  classical
  let q : E → V := fun e => whitneyThirdVertex hV (G.tail e) (G.head e) (hl e)
  have hq : Function.Injective q := by
    intro e f hef
    have he := whitneyThirdVertex_spec hV (G.tail e) (G.head e) (hl e)
    have hf := whitneyThirdVertex_spec hV (G.tail f) (G.head f) (hl f)
    change whitneyThirdVertex hV (G.tail e) (G.head e) (hl e) =
      whitneyThirdVertex hV (G.tail f) (G.head f) (hl f) at hef
    rw [← hef] at hf
    let c := whitneyThirdVertex hV (G.tail e) (G.head e) (hl e)
    have hall (x : V) (hx : x ≠ c) : x = G.tail e ∨ x = G.head e := by
      by_contra hn
      have ht : x ≠ G.tail e := fun h => hn (Or.inl h)
      have hh : x ≠ G.head e := fun h => hn (Or.inr h)
      exact hx ((whitneyThirdVertex_eq_iff hV _ _ (hl e) x).mpr ⟨ht, hh⟩)
    apply hp
    apply Sym2.eq_iff.mpr
    rcases hall (G.tail f) (Ne.symm hf.1) with ht | ht
    · left
      refine ⟨ht.symm, ?_⟩
      rcases hall (G.head f) (Ne.symm hf.2) with hh | hh
      · exact False.elim (hl f (ht.trans hh.symm))
      · exact hh.symm
    · right
      refine ⟨?_, ht.symm⟩
      rcases hall (G.head f) (Ne.symm hf.2) with hh | hh
      · exact hh.symm
      · exact False.elim (hl f (ht.trans hh.symm))
  exact Equiv.ofBijective q ⟨hq, (Fintype.bijective_iff_injective_and_card q).mpr ⟨hq,
      hE.trans hV.symm⟩ |>.2⟩

theorem whitneyTriangleOppositeEquiv_incidence
    (G : Network V E)
    (hV : Fintype.card V = 3) (hE : Fintype.card E = 3)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hp : Function.Injective G.edgePair) (e : E) (x : V) :
    (G.tail e = x ∨ G.head e = x) ↔
      x ≠ whitneyTriangleOppositeEquiv G hV hE hl hp e := by
  classical
  change (G.tail e = x ∨ G.head e = x) ↔
    x ≠ whitneyThirdVertex hV (G.tail e) (G.head e) (hl e)
  rw [ne_eq, whitneyThirdVertex_eq_iff]
  tauto

end WhitneyTriangleEquivalence
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyTriangleTwoIsomorphism
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem whitneyTwoIsomorphic_of_triangles
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hV : Fintype.card V = 3) (hW : Fintype.card W = 3)
    (hE : Fintype.card E = 3) (hF : Fintype.card F = 3)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hpG : Function.Injective G.edgePair)
    (hpH : Function.Injective H.edgePair) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let q := whitneyTriangleOppositeEquiv G hV hE hlG hpG
  let r := whitneyTriangleOppositeEquiv H hW hF hlH hpH
  let p : V ≃ W := q.symm.trans (f.trans r)
  have hp (e : E) : p (q e) = r (f e) := by
    simp [p]
  have hi (e : E) (x : V) :
      (G.tail e = x ∨ G.head e = x) ↔
        (H.tail (f e) = p x ∨ H.head (f e) = p x) := by
    rw [whitneyTriangleOppositeEquiv_incidence G hV hE hlG hpG,
      whitneyTriangleOppositeEquiv_incidence H hW hF hlH hpH]
    change x ≠ q e ↔ p x ≠ r (f e)
    rw [← hp e]
    exact not_congr p.injective.eq_iff.symm
  exact whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f
    (whitney_endpoints_of_incidence G H p f hlG (fun v e => hi e v))

end WhitneyTriangleTwoIsomorphism
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySmallConnectedNetworks
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]

omit [Fintype F] in
theorem whitneyTwoIsomorphic_of_small_connected [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ v : W, ∃ e : F, H.tail e = v ∨ H.head e = v)
    (hn : ∃ e g : E, e ≠ g) (hs : Fintype.card E ≤ 3) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨e, g, heg⟩ := hn
  have hnG : ∃ a b : E, a ≠ b := ⟨e, g, heg⟩
  have hnH : ∃ a b : F, a ≠ b := ⟨f e, f g, fun h => heg (f.injective h)⟩
  have hlG := (G.loopless_bridgeless_of_graphicMatroid_connected hcG hnG).1
  have hlH := (H.loopless_bridgeless_of_graphicMatroid_connected hcH hnH).1
  have hb := whitney_connected_vertex_card_bounds G hcG hiG hnG
  have hv := whitney_connected_vertex_card_eq G H f hm e
    (G.reaches_all_of_graphicMatroid_connected hiG hcG)
    (H.reaches_all_of_graphicMatroid_connected hiH hcH)
  have he := Fintype.card_congr f
  by_cases hV : Fintype.card V = 2
  · exact whitneyTwoIsomorphic_of_two_vertices G H f hV (by omega) hlG hlH
  · have hV3 : Fintype.card V = 3 := by omega
    have hW3 : Fintype.card W = 3 := by omega
    have hE3 : Fintype.card E = 3 := by omega
    have hF3 : Fintype.card F = 3 := by omega
    exact whitneyTwoIsomorphic_of_triangles G H f hV3 hW3 hE3 hF3 hlG hlH
      (whitney_triangle_edgePair_injective G hcG hiG hV3 hE3)
      (whitney_triangle_edgePair_injective H hcH hiH hW3 hF3)

end WhitneySmallConnectedNetworks
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySingleEdgeCard
variable {V E : Type*} [Fintype V] [DecidableEq V]

theorem whitney_singleEdge_vertex_card
    (G : Network V E) (e : E) (he : ∀ g : E, g = e)
    (hi : ∀ v : V, ∃ g : E, G.tail g = v ∨ G.head g = v) :
    Fintype.card V = if G.tail e = G.head e then 1 else 2 := by
  classical
  have hu : ({G.tail e, G.head e} : Finset V) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨g, hg⟩ := hi v
    rw [he g] at hg
    rcases hg with ht | hh
    · exact Finset.mem_insert.mpr (Or.inl ht.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hh.symm))
  have hc := congrArg Finset.card hu
  by_cases h : G.tail e = G.head e
  · simpa [h] using hc.symm
  · simpa [h] using hc.symm

end WhitneySingleEdgeCard
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
section WhitneySingleEdgeTwoIsomorphism
variable {V W E F : Type*} [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq F]

theorem whitneyTwoIsomorphic_of_singleEdge
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (e : E) (he : ∀ g : E, g = e)
    (hiG : ∀ v : V, ∃ g : E, G.tail g = v ∨ G.head g = v)
    (hiH : ∀ v : W, ∃ g : F, H.tail g = v ∨ H.head g = v) :
    WhitneyTwoIsomorphic G H f := by
  classical
  have hf (g : F) : g = f e := by
    obtain ⟨x, rfl⟩ := f.surjective g
    rw [he x]
  have hl : G.tail e = G.head e ↔ H.tail (f e) = H.head (f e) := by
    rw [← G.graphicMatroid_isLoop_iff, ← H.graphicMatroid_isLoop_iff]
    rw [← Matroid.singleton_isCircuit, ← Matroid.singleton_isCircuit]
    have hc := (Network.graphicMatroid_map_eq_iff_circuit G H f).mp hm ({e} : Set E)
    simpa only [Set.image_singleton] using hc
  have hV := whitney_singleEdge_vertex_card G e he hiG
  have hW := whitney_singleEdge_vertex_card H (f e) hf hiH
  by_cases hg : G.tail e = G.head e
  · have hh := hl.mp hg
    simp [hg] at hV
    simp [hh] at hW
    let p : V ≃ W := Fintype.equivOfCardEq (hV.trans hW.symm)
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f
    intro g
    exact Or.inl ⟨hsub.elim _ _, hsub.elim _ _⟩
  · have hh : H.tail (f e) ≠ H.head (f e) := fun h => hg (hl.mpr h)
    rw [ite_eq_right hg] at hV
    rw [ite_eq_right hh] at hW
    apply whitneyTwoIsomorphic_of_two_vertices G H f hV hW
    · intro g
      simpa only [he g] using hg
    · intro g
      simpa only [hf g] using hh

end WhitneySingleEdgeTwoIsomorphism
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyThreeConnectedTwoIsomorphism
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E]
    [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem whitneyTwoIsomorphic_of_threeConnected [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := whitney_threeConnected_reconstruction G H f hlG hlH hcG hcH hm
  exact whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f
    (whitney_endpoints_of_incidence G H p f hlG hp)

end WhitneyThreeConnectedTwoIsomorphism
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyThreeConnectedSpecialization
open Theorie.Matroides
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype E] [Fintype F] in
/-- In the loopless three-connected case, graphic matroid equivalence
recovers the vertex incidences with the prescribed edge correspondence. -/
theorem whitney_threeConnected_specialization [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∃ p : V ≃ W, ∀ e : E,
        (p (G.tail e) = H.tail (f e) ∧ p (G.head e) = H.head (f e)) ∨
        (p (G.tail e) = H.head (f e) ∧ p (G.head e) = H.tail (f e)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  constructor
  · intro hm
    obtain ⟨p, hp⟩ := whitney_threeConnected_reconstruction G H f hlG hlH hcG hcH hm
    exact ⟨p, whitney_endpoints_of_incidence G H p f hlG hp⟩
  · rintro ⟨p, hp⟩
    exact whitneyTwoIsomorphic_matroid (whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f hp)

end WhitneyThreeConnectedSpecialization
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyUnilateralReconstruction
open Theorie.Matroides
open scoped Matroid
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

open Classical in
omit [Fintype E] [Fintype F] in
/-- Unilateral reconstruction by nonseparating vertex stars and equality of vertex cardinalities
(Oxley, Lemma 5.3.2). -/
theorem whitney_unilateral_reconstruction_of_connected [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcard : Fintype.card V = Fintype.card W) :
    ∃ p : V ≃ W, ∀ (v : V) (e : E),
      (G.tail e = v ∨ G.head e = v) ↔
        (H.tail (f e) = p v ∨ H.head (f e) = p v) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hs : ∀ v : V, ∃ w : W,
      (whitneyVertexStar G v).map f.toEmbedding = whitneyVertexStar H w := by
    intro v
    have hsub : (whitneyVertexStar G v : Set E) ⊆ G.graphicMatroid.E := by
      rw [G.graphicMatroid_ground]
      exact Set.subset_univ _
    have hn := whitney_threeConnected_vertexStar_nonseparating G hlG hcG v
    have ht := (whitney_mapEquiv_nonseparatingCocircuit_iff
      G.graphicMatroid f (whitneyVertexStar G v : Set E) hsub).mpr hn
    rw [hm] at ht
    have hmap : (↑((whitneyVertexStar G v).map f.toEmbedding) : Set F) =
        Set.image f (whitneyVertexStar G v : Set E) := by
      ext y
      exact Finset.mem_map
    rw [← hmap] at ht
    exact whitney_nonseparating_is_vertexStar H hlH _ ht
  choose p hp using hs
  have hinj : Function.Injective p := by
    intro v w heq
    apply whitney_threeConnected_vertexStar_injective G hlG hcG
    have hv := hp v
    rw [heq] at hv
    have hmap := hv.trans (hp w).symm
    ext e
    have he : f e ∈ (whitneyVertexStar G v).map f.toEmbedding ↔
        f e ∈ (whitneyVertexStar G w).map f.toEmbedding := by rw [hmap]
    simpa using he
  let q : V ≃ W := Equiv.ofBijective p
    ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, hcard⟩)
  refine ⟨q, ?_⟩
  intro v e
  change (G.tail e = v ∨ G.head e = v) ↔
    (H.tail (f e) = p v ∨ H.head (f e) = p v)
  rw [← whitney_mem_vertexStar_iff G hlG v e,
    ← whitney_mem_vertexStar_iff H hlH (p v) (f e), ← hp v]
  simp

end WhitneyUnilateralReconstruction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyUnilateralSpecialization
open Theorie.Matroides
open scoped Matroid
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

open Classical in
omit [Fintype E] [Fintype F] in
/-- Whitney reconstruction with three-connectivity required only on the source network (Oxley, Lemma
5.3.2). -/
theorem whitney_threeConnected_unilateral_reconstruction [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hiH : ∀ w : W, ∃ e : F, H.tail e = w ∨ H.head e = w)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) :
    ∃ p : V ≃ W, ∀ (v : V) (e : E),
      (G.tail e = v ∨ G.head e = v) ↔
        (H.tail (f e) = p v ∨ H.head (f e) = p v) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v := by
    intro v
    obtain ⟨e, he⟩ := whitney_threeConnected_vertexStar_nonempty G hlG hcG v
    exact ⟨e, (whitney_mem_vertexStar_iff G hlG v e).mp he⟩
  have hv : 3 ≤ Fintype.card V := by
    have h := hcG.1
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hMG : MatroidCircuitConnected G.graphicMatroid :=
    (G.graphicMatroid_connected_iff_isVertexConnected hlG hiG hv).mpr
      (isVertexConnected_mono (G.simpleSupport hlG) (by decide : 2 ≤ 3) hcG)
  have hMH := (whitney_mapEquiv_connected_iff G.graphicMatroid f).mpr hMG
  rw [hm] at hMH
  obtain ⟨e, _, _⟩ := G.exists_distinct_edges_of_noIsolated_threeVertices hiG hv
  have hcard := whitney_connected_vertex_card_eq G H f hm e
    (G.reaches_all_of_graphicMatroid_connected hiG hMG)
    (H.reaches_all_of_graphicMatroid_connected hiH hMH)
  exact whitney_unilateral_reconstruction_of_connected G H f hlG hlH hcG hm hcard

end WhitneyUnilateralSpecialization
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyUnilateralFinal
open Theorie.Matroides
open scoped Matroid
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

open Classical in
omit [Fintype E] [Fintype F] in
/-- D8 unilateral specialization: graphic matroid equivalence is equivalent to unoriented graphical
isomorphism when the source is loopless and three-connected and the target has no isolated vertices.
-/
theorem whitney_threeConnected_unilateral_specialization [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hiH : ∀ w : W, ∃ e : F, H.tail e = w ∨ H.head e = w)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∃ p : V ≃ W, ∀ e : E,
        (p (G.tail e) = H.tail (f e) ∧ p (G.head e) = H.head (f e)) ∨
        (p (G.tail e) = H.head (f e) ∧ p (G.head e) = H.tail (f e)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  constructor
  · intro hm
    have hlH : ∀ j : F, H.tail j ≠ H.head j := by
      intro j hj
      have hloop : H.graphicMatroid.IsLoop j :=
        (H.graphicMatroid_isLoop_iff j).mpr hj
      have hc : H.graphicMatroid.IsCircuit ({j} : Set F) :=
        Matroid.singleton_isCircuit.mpr hloop
      have he := (G.graphicMatroid_map_eq_iff_circuit H f).mp hm ({f.symm j} : Set E)
      have hcg : G.graphicMatroid.IsCircuit ({f.symm j} : Set E) := by
        apply he.mpr
        simpa using hc
      exact hlG (f.symm j) ((G.graphicMatroid_isLoop_iff _).mp
        (Matroid.singleton_isCircuit.mp hcg))
    obtain ⟨p, hp⟩ := whitney_threeConnected_unilateral_reconstruction G H f hlG hlH hiH hcG hm
    exact ⟨p, whitney_endpoints_of_incidence G H p f hlG hp⟩
  · rintro ⟨p, hp⟩
    exact whitneyTwoIsomorphic_matroid (whitneyTwoIsomorphic_of_graphicalIsomorphism G H p f hp)

end WhitneyUnilateralFinal
end Theorie.Reseaux
