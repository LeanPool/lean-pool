/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombType
public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.UnstackFacets

/-!
# Stacked types are invariant under combinatorial equivalence

* `exists_vertexEquiv` (step (1)): an order isomorphism of face posets of polytopes induces a
  bijection `ν` of the vertices, with `v ∈ F ↔ ν v ∈ e F`, through the faces of rank `1`.
* `finrank_vectorSpan_eq_of_orderIso`: `e` maps the greatest face to the greatest face, so the
  dimensions agree.
* `IsStacking.combEquiv_of_orderIso` (step (4)): if an order isomorphism `Face X ≃o Face X'` of two
  stackings matches the stacked vertices, the polytopes `Y` and `Y'` stacked on are combinatorially
  equivalent. The vertices of `Y` are those of `X` other than `w`; the facets of `Y` are `G` and the
  facets of `X` missing `w` (`IsStacking.rank_eq_finrank_iff`), matched by `e`, with `G ↦ G'`.
  The incidences with `G` are read off from `N(w) = V(G)` (`IsStacking.setOf_isEdge_eq`). Then
  `combEquiv_of_incidence` concludes.
* `CombEquiv.exists_isStacking` (steps (1)-(3)): a polytope combinatorially equivalent to a
  stacking, of dimension at least `3`, is itself a stacking, by `isStacking_of_simple_vertex`
  applied to the vertex corresponding to the stacked one; step (4) gives the type of `Y`.

Everything is general: real vector spaces, no finite dimension, no topology.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E E' F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup F] [Module ℝ F]

section Vertices

variable {X : Set E} {X' : Set E'}

/-- Step (1) of the corollary: an order isomorphism of the face posets of two
polytopes induces a bijection `ν` of the vertices with `v ∈ F ↔ ν v ∈ e F`, through the faces of
rank `1` (`Face.rank_eq_one_iff`). -/
theorem exists_vertexEquiv (hX : PolytopeSet X) (hX' : PolytopeSet X') (e : Face X ≃o Face X') :
    ∃ ν : extremePoints ℝ X ≃ extremePoints ℝ X',
      ∀ (G : Face X) (v : extremePoints ℝ X), (v : E) ∈ (G : Set E) ↔ (ν v : E') ∈ (e G : Set
        E') := by
  have key : ∀ v : extremePoints ℝ X, ∃ v' : extremePoints ℝ X',
      (e (Face.ofExtremePoint v.property) : Set E') = {(v' : E')} := fun v ↦ by
    have h1 : (e (Face.ofExtremePoint v.property)).rank = 1 := by
      rw [Face.rank_orderIso_apply hX hX' e, Face.rank_ofExtremePoint]
    obtain ⟨v', hv', h⟩ := (Face.rank_eq_one_iff hX' _).1 h1
    exact ⟨⟨v', hv'⟩, h⟩
  choose ν hν using key
  have hinj : Function.Injective ν := fun a b hab ↦ by
    have : e (Face.ofExtremePoint a.property) = e (Face.ofExtremePoint b.property) :=
      SetLike.coe_injective ((hν a).trans ((congrArg (fun x : extremePoints ℝ X' ↦
        ({(x : E')} : Set E')) hab).trans (hν b).symm))
    have := congrArg (fun G : Face X ↦ (G : Set E)) (e.injective this)
    exact Subtype.ext (singleton_eq_singleton_iff.1 this)
  have hsurj : Function.Surjective ν := fun v' ↦ by
    have h1 : (e.symm (Face.ofExtremePoint v'.property)).rank = 1 := by
      rw [Face.rank_orderIso_apply hX' hX e.symm, Face.rank_ofExtremePoint]
    obtain ⟨v, hv, h⟩ := (Face.rank_eq_one_iff hX _).1 h1
    refine ⟨⟨v, hv⟩, Subtype.ext (singleton_eq_singleton_iff.1 ?_)⟩
    rw [← hν ⟨v, hv⟩]
    have : e.symm (Face.ofExtremePoint v'.property) = Face.ofExtremePoint hv :=
        SetLike.coe_injective h
    rw [← this, e.apply_symm_apply]
    rfl
  refine ⟨Equiv.ofBijective ν ⟨hinj, hsurj⟩, fun G v ↦ ?_⟩
  change _ ↔ (ν v : E') ∈ _
  have h1 : (Face.ofExtremePoint v.property) ≤ G ↔ (v : E) ∈ (G : Set E) :=
    Face.ofExtremePoint_le_iff v.property G
  have h2 : e (Face.ofExtremePoint v.property) ≤ e G ↔ (ν v : E') ∈ (e G : Set E') := by
    change (e (Face.ofExtremePoint v.property) : Set E') ⊆ _ ↔ _
    rw [hν v, singleton_subset_iff]
  rw [← h1, ← h2, e.le_iff_le]

/-- A face of rank `2` through two distinct vertices `x, y` is the edge `[x, y]`. -/
private theorem isEdge_iff_exists (hX : PolytopeSet X) {x y : E} (hx : x ∈ extremePoints ℝ X)
    (hy : y ∈ extremePoints ℝ X) (hxy : x ≠ y) :
    IsEdge X x y ↔ ∃ G : Face X, G.rank = 2 ∧ x ∈ (G : Set E) ∧ y ∈ (G : Set E) := by
  refine ⟨fun ⟨G, hG, hseg⟩ ↦ ⟨G, hG, hseg ▸ left_mem_segment ℝ x y,
    hseg ▸ right_mem_segment ℝ x y⟩, fun ⟨G, hG, hxG, hyG⟩ ↦ ?_⟩
  obtain ⟨p, -, q, -, -, hpq⟩ := (Face.rank_eq_two_iff hX G).1 hG
  have hmem : ∀ {z : E}, z ∈ extremePoints ℝ X → z ∈ (G : Set E) → z = p ∨ z = q :=
    fun {z} hz hzG ↦ by
    have : z ∈ extremePoints ℝ (G : Set E) := by
      rw [show extremePoints ℝ (G : Set E) = _ from G.isFaceOf.extremePoints_eq]
      exact ⟨hzG, hz⟩
    rw [hpq, ← convexHull_pair] at this
    simpa using extremePoints_convexHull_subset this
  refine ⟨G, hG, ?_⟩
  rw [hpq]
  rcases hmem hx hxG with rfl | rfl <;> rcases hmem hy hyG with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact segment_symm ℝ _ _
  · exact absurd rfl hxy

/-- Edges are transported by the vertex bijection of an order isomorphism. -/
private theorem isEdge_iff_of_vertexEquiv (hX : PolytopeSet X) (hX' : PolytopeSet X')
    (e : Face X ≃o Face X') (ν : extremePoints ℝ X ≃ extremePoints ℝ X')
    (hν : ∀ (G : Face X) (v : extremePoints ℝ X), (v : E) ∈ (G : Set E) ↔
      (ν v : E') ∈ (e G : Set E')) {a b : extremePoints ℝ X} (hab : a ≠ b) :
    IsEdge X (a : E) b ↔ IsEdge X' (ν a : E') (ν b : E') := by
  rw [isEdge_iff_exists hX a.property b.property (Subtype.coe_injective.ne hab),
    isEdge_iff_exists hX' (ν a).property (ν b).property (Subtype.coe_injective.ne
        (ν.injective.ne hab))]
  constructor
  · rintro ⟨G, hG, ha, hb⟩
    exact ⟨e G, by rw [Face.rank_orderIso_apply hX hX' e, hG], (hν G a).1 ha, (hν G b).1 hb⟩
  · rintro ⟨G, hG, ha, hb⟩
    refine ⟨e.symm G, ?_, ?_, ?_⟩
    · rw [Face.rank_orderIso_apply hX' hX e.symm, hG]
    · rw [hν, e.apply_symm_apply]
      exact ha
    · rw [hν, e.apply_symm_apply]
      exact hb

/-- An order isomorphism maps the greatest face to the greatest face: `e` preserves `dim`. -/
theorem finrank_vectorSpan_eq_of_orderIso (hX : PolytopeSet X) (hX' : PolytopeSet X')
    (hne : X'.Nonempty) (e : Face X ≃o Face X') :
    X.Nonempty ∧ finrank ℝ (vectorSpan ℝ X) = finrank ℝ (vectorSpan ℝ X') := by
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  set T' : Face X' := ⟨X', IsFaceOf.self hX'.convex⟩
  have hT : e.symm T' = T := by
    refine SetLike.coe_injective (Subset.antisymm (e.symm T').isFaceOf.isExtreme.subset ?_)
    have : T ≤ e.symm T' := e.le_symm_apply.2 (e T).isFaceOf.isExtreme.subset
    exact this
  have hr : T.rank = T'.rank := by
    rw [← hT, Face.rank_orderIso_apply hX' hX e.symm T']
  have hr' : T'.rank = finrank ℝ (vectorSpan ℝ X') + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one T' hne
  have hTne : ¬ ((T : Set E) = ∅) := by
    rw [← Face.rank_eq_zero_iff]
    omega
  have hXne : X.Nonempty := ne_empty_iff_nonempty.1 hTne
  have : T.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one T hXne
  exact ⟨hXne, by omega⟩

/-- The vertices of a face `K` of `X` correspond to those of `e K`, so the counts agree. -/
private theorem ncard_extremePoints_orderIso (e : Face X ≃o Face X')
    (ν : extremePoints ℝ X ≃ extremePoints ℝ X')
    (hν : ∀ (G : Face X) (v : extremePoints ℝ X), (v : E) ∈ (G : Set E) ↔
      (ν v : E') ∈ (e G : Set E')) (K : Face X) :
    (extremePoints ℝ (K : Set E)).ncard = (extremePoints ℝ (e K : Set E')).ncard := by
  have h1 : extremePoints ℝ (K : Set E) =
      Subtype.val '' {a : extremePoints ℝ X | (a : E) ∈ (K : Set E)} := by
    rw [show extremePoints ℝ (K : Set E) = _ from K.isFaceOf.extremePoints_eq]
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨ha, a.property⟩⟩
  have h2 : extremePoints ℝ (e K : Set E') =
      Subtype.val '' {a : extremePoints ℝ X' | (a : E') ∈ (e K : Set E')} := by
    rw [show extremePoints ℝ (e K : Set E') = _ from (e K).isFaceOf.extremePoints_eq]
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hx.2⟩, hx.1, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨ha, a.property⟩⟩
  have h3 : ν '' {a : extremePoints ℝ X | (a : E) ∈ (K : Set E)} =
      {a : extremePoints ℝ X' | (a : E') ∈ (e K : Set E')} := by
    ext a'
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hν K a).1 ha
    · intro ha'
      obtain ⟨a, rfl⟩ := ν.surjective a'
      exact ⟨a, (hν K a).2 ha', rfl⟩
  rw [h1, h2, ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective, ← h3, ncard_image_of_injective _ ν.injective]

end Vertices

section Stacking

variable {X Y G : Set E} {w : E} {X' Y' G' : Set E'} {w' : E'}

/-- The vertices of `Y` are the vertices of `X` other than `w`. -/
private theorem mem_extremePoints_iff (h : IsStacking X Y G w)
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) {v : E} :
    v ∈ extremePoints ℝ Y ↔ v ∈ extremePoints ℝ X ∧ v ≠ w := by
  rw [h.extremePoints_eq hd]
  constructor
  · intro hv
    refine ⟨mem_insert_of_mem _ hv, ?_⟩
    rintro rfl
    exact h.notMem (extremePoints_subset hv)
  · rintro ⟨rfl | hv, hne⟩
    · exact absurd rfl hne
    · exact hv

private theorem apply_mem_extremePoints (h : IsStacking X Y G w) (h' : IsStacking X' Y' G' w')
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) (hd' : 2 ≤ finrank ℝ (vectorSpan ℝ Y'))
    (ν : extremePoints ℝ X ≃ extremePoints ℝ X')
    (hνw : ν ⟨w, h.mem_extremePoints⟩ = ⟨w', h'.mem_extremePoints⟩) (v : extremePoints ℝ Y) :
    (ν ⟨v, ((mem_extremePoints_iff h hd).1 v.property).1⟩ : E') ∈ extremePoints ℝ Y' := by
  refine (mem_extremePoints_iff h' hd').2 ⟨(ν _).property, fun heq ↦ ?_⟩
  have : ν ⟨v, ((mem_extremePoints_iff h hd).1 v.property).1⟩ = ν ⟨w, h.mem_extremePoints⟩ := by
    rw [hνw]
    exact Subtype.ext heq
  exact ((mem_extremePoints_iff h hd).1 v.property).2 (congrArg Subtype.val (ν.injective this))

/-- The vertex bijection `V(X) ≃ V(X')` matching `w` with `w'` restricts to `V(Y) ≃ V(Y')`. -/
private theorem exists_vertexEquiv_stacking (h : IsStacking X Y G w) (h' : IsStacking X' Y' G' w')
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) (hd' : 2 ≤ finrank ℝ (vectorSpan ℝ Y'))
    (ν : extremePoints ℝ X ≃ extremePoints ℝ X')
    (hνw : ν ⟨w, h.mem_extremePoints⟩ = ⟨w', h'.mem_extremePoints⟩) :
    ∃ ev : extremePoints ℝ Y ≃ extremePoints ℝ Y',
      ∀ (v : extremePoints ℝ Y) (hv : (v : E) ∈ extremePoints ℝ X),
        (ev v : E') = ν ⟨v, hv⟩ := by
  have hνw' : ν.symm ⟨w', h'.mem_extremePoints⟩ = ⟨w, h.mem_extremePoints⟩ :=
    ν.symm_apply_eq.2 hνw.symm
  refine ⟨⟨fun v ↦ ⟨_, apply_mem_extremePoints h h' hd hd' ν hνw v⟩,
    fun v ↦ ⟨_, apply_mem_extremePoints h' h hd' hd ν.symm hνw' v⟩, fun v ↦ ?_, fun v ↦ ?_⟩,
    fun v hv ↦ rfl⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- `H'` corresponds to the facet `H` of `Y`: `G ↦ G'`, and a facet `H ≠ G` goes to the image
under `e` of the facet `H` of `X`. -/
private def FacetRel (G : Set E) (G' : Set E') (e : Face X ≃o Face X') (H : Face Y)
    (H' : Face Y') : Prop :=
  ((H : Set E) = G ∧ (H' : Set E') = G') ∨
    ((H : Set E) ≠ G ∧ (H' : Set E') ≠ G' ∧ ∃ F : Face X, (F : Set E) = H ∧ (e F : Set E') = H')

private theorem FacetRel.symm {e : Face X ≃o Face X'} {H : Face Y} {H' : Face Y'}
    (h : FacetRel G G' e H H') : FacetRel G' G e.symm H' H := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, F, hF, hF'⟩
  · exact Or.inl ⟨h2, h1⟩
  · refine Or.inr ⟨h2, h1, e F, hF', ?_⟩
    rw [e.symm_apply_apply]
    exact hF

private theorem FacetRel.unique {e : Face X ≃o Face X'} {H K : Face Y} {H' : Face Y'}
    (h : FacetRel G G' e H H') (h' : FacetRel G G' e K H') : (H : Set E) = K := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, F, hF, hF'⟩ <;>
    rcases h' with ⟨k1, k2⟩ | ⟨k1, k2, K', hK, hK'⟩
  · exact h1.trans k1.symm
  · exact absurd h2 k2
  · exact absurd k2 h2
  · have : F = K' := e.injective (SetLike.coe_injective (hF'.trans hK'.symm))
    rw [← hF, ← hK, this]

/-- Every facet of `Y` has a corresponding facet of `Y'`. -/
private theorem exists_facetRel (hX : PolytopeSet X) (hX' : PolytopeSet X')
    (h : IsStacking X Y G w) (h' : IsStacking X' Y' G' w') (e : Face X ≃o Face X')
    (hw : ∀ F : Face X, w ∈ (F : Set E) ↔ w' ∈ (e F : Set E'))
    (hdd : finrank ℝ (vectorSpan ℝ Y) = finrank ℝ (vectorSpan ℝ Y')) (H : Face Y)
    (hH : H.rank = finrank ℝ (vectorSpan ℝ Y)) :
    ∃ H' : Face Y', H'.rank = finrank ℝ (vectorSpan ℝ Y') ∧ FacetRel G G' e H H' := by
  by_cases hHG : (H : Set E) = G
  · obtain ⟨K', hK', hrk'⟩ := h'.isFacet
    exact ⟨K', hrk', Or.inl ⟨hHG, hK'⟩⟩
  set F : Face X := ⟨H, h.isFaceOf_of_rank_eq H hH hHG⟩
  have hwF : w' ∉ (e F : Set E') := fun hw' ↦
    h.notMem (H.isFaceOf.isExtreme.subset ((hw F).2 hw'))
  have hFY : IsFaceOf (e F : Set E') Y' := h'.isFaceOf_of_notMem (e F).isFaceOf hwF
  have hne : (e F : Set E') ≠ G' := fun hG ↦ h'.not_isFaceOf_facet (hG ▸ (e F).isFaceOf)
  refine ⟨⟨e F, hFY⟩, ?_, Or.inr ⟨hHG, hne, F, rfl, rfl⟩⟩
  have h1 : (⟨e F, hFY⟩ : Face Y').rank = (e F).rank := Face.rank_eq_of_coe_eq rfl
  have h2 : F.rank = H.rank := Face.rank_eq_of_coe_eq rfl
  rw [h1, Face.rank_orderIso_apply hX hX' e F, h2, hH, hdd]

/-- The facets of `Y` and `Y'` are in bijection, by `G ↦ G'` and `e`. -/
private theorem exists_facetEquiv (hX : PolytopeSet X) (hX' : PolytopeSet X')
    (h : IsStacking X Y G w) (h' : IsStacking X' Y' G' w') (e : Face X ≃o Face X')
    (hw : ∀ F : Face X, w ∈ (F : Set E) ↔ w' ∈ (e F : Set E'))
    (hdd : finrank ℝ (vectorSpan ℝ Y) = finrank ℝ (vectorSpan ℝ Y')) :
    ∃ ef : {H : Face Y // H.rank = finrank ℝ (vectorSpan ℝ Y)} ≃
        {H : Face Y' // H.rank = finrank ℝ (vectorSpan ℝ Y')},
      ∀ H, FacetRel G G' e H.val (ef H).val := by
  have hw' : ∀ F : Face X', w' ∈ (F : Set E') ↔ w ∈ (e.symm F : Set E) := fun F ↦ by
    rw [hw, e.apply_symm_apply]
  have hex : ∀ H : {H : Face Y // H.rank = finrank ℝ (vectorSpan ℝ Y)},
      ∃ H' : {H : Face Y' // H.rank = finrank ℝ (vectorSpan ℝ Y')}, FacetRel G G' e H.val H'.val :=
    fun H ↦ by
      obtain ⟨H', hH', hr⟩ := exists_facetRel hX hX' h h' e hw hdd H.val H.property
      exact ⟨⟨H', hH'⟩, hr⟩
  choose f hf using hex
  refine ⟨Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun H' ↦ ?_⟩, hf⟩
  · have h2 := hf b
    rw [← hab] at h2
    exact Subtype.ext (SetLike.coe_injective ((hf a).unique h2))
  · obtain ⟨H, hH, hr⟩ := exists_facetRel hX' hX h' h e.symm hw' hdd.symm H'.val H'.property
    refine ⟨⟨H, hH⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
    exact (hf ⟨H, hH⟩).symm.unique hr
/-- For a vertex `v ≠ w` of `X`, `v` lies in the facet `G` iff `[w, v]` is an edge: `N(w) = V(G)`
(`IsStacking.setOf_isEdge_eq`). -/
private theorem mem_facet_iff_isEdge (h : IsStacking X Y G w)
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) {v : E} (hv : v ∈ extremePoints ℝ Y) :
    v ∈ G ↔ IsEdge X w v := by
  have h2 : IsEdge X w v ↔ v ∈ extremePoints ℝ G := by
    have := h.setOf_isEdge_eq hd
    exact (Set.ext_iff.1 this v)
  rw [h2, show extremePoints ℝ G = G ∩ extremePoints ℝ Y from h.isFaceOf_facet.extremePoints_eq]
  exact ⟨fun hvG ↦ ⟨hvG, hv⟩, fun hvG ↦ hvG.1⟩

/-- **Step (4) of the corollary.** Let `X` be obtained from `Y` by stacking `w` on `G`,
and `X'` from `Y'` by stacking `w'` on `G'`, with `dim Y, dim Y' ≥ 2`. If an order isomorphism
`e : Face X ≃o Face X'` matches `w` with `w'`, then `Y` and `Y'` are combinatorially equivalent.
Vertices correspond through rank-`1` faces (`exists_vertexEquiv`); the facets of `Y` are `G` and
the facets of `X` missing `w`, matched by `G ↦ G'` and `e`; incidences with `G` are read off from
`N(w) = V(G)`, and `combEquiv_of_incidence` concludes. -/
theorem IsStacking.combEquiv_of_orderIso (h : IsStacking X Y G w) (h' : IsStacking X' Y' G' w')
    (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) (hd' : 2 ≤ finrank ℝ (vectorSpan ℝ Y'))
    (e : Face X ≃o Face X') (hw : ∀ F : Face X, w ∈ (F : Set E) ↔ w' ∈ (e F : Set E')) :
    CombEquiv Y Y' := by
  have hX := h.polytopeSet_self
  have hX' := h'.polytopeSet_self
  have hne' : X'.Nonempty := h'.nonempty_facet.mono (h'.facet_subset.trans h'.subset)
  obtain ⟨-, hfin⟩ := finrank_vectorSpan_eq_of_orderIso hX hX' hne' e
  have hdd : finrank ℝ (vectorSpan ℝ Y) = finrank ℝ (vectorSpan ℝ Y') := by
    rw [← h.finrank_vectorSpan_eq, ← h'.finrank_vectorSpan_eq, hfin]
  obtain ⟨ν, hν⟩ := exists_vertexEquiv hX hX' e
  have hνw : ν ⟨w, h.mem_extremePoints⟩ = ⟨w', h'.mem_extremePoints⟩ := by
    have h1 : w' ∈ (e (e.symm (Face.ofExtremePoint h'.mem_extremePoints)) : Set E') := by
      rw [e.apply_symm_apply]
      exact rfl
    have h2 := (hν _ ⟨w, h.mem_extremePoints⟩).1 ((hw _).2 h1)
    rw [e.apply_symm_apply] at h2
    exact Subtype.ext (mem_singleton_iff.1 h2)
  obtain ⟨ev, hev⟩ := exists_vertexEquiv_stacking h h' hd hd' ν hνw
  obtain ⟨ef, hef⟩ := exists_facetEquiv hX hX' h h' e hw hdd
  refine combEquiv_of_incidence h.polytopeSet h'.polytopeSet ev ef fun v H ↦ ?_
  have hvX := (mem_extremePoints_iff h hd).1 v.property
  have hevv := hev v hvX.1
  rw [hevv]
  rcases hef H with ⟨hHG, hH'G'⟩ | ⟨-, -, F, hFH, hFH'⟩
  · have e1 := mem_facet_iff_isEdge h' hd' (ev v).property
    rw [hevv] at e1
    have hab : (⟨w, h.mem_extremePoints⟩ : extremePoints ℝ X) ≠ ⟨v, hvX.1⟩ := fun hh ↦
      hvX.2 (congrArg Subtype.val hh).symm
    have e2 := isEdge_iff_of_vertexEquiv hX hX' e ν hν hab
    rw [hνw] at e2
    rw [hHG, hH'G']
    exact (mem_facet_iff_isEdge h hd v.property).trans (e2.trans e1.symm)
  · rw [← hFH, ← hFH']
    exact hν F ⟨v, hvX.1⟩

end Stacking

/-- An affine simplex has `dim + 1` vertices. -/
private theorem ncard_extremePoints_closedInterior {m : ℕ} (s : Affine.Simplex ℝ E m) :
    (extremePoints ℝ s.closedInterior).ncard =
      finrank ℝ (vectorSpan ℝ s.closedInterior) + 1 := by
  have hfr : finrank ℝ (vectorSpan ℝ s.closedInterior) = m := by
    rw [← s.convexHull_eq_closedInterior, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact s.independent.finrank_vectorSpan (by simp)
  have hne : s.closedInterior.Nonempty := by
    rw [← s.convexHull_eq_closedInterior]
    exact ⟨s.points 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  refine le_antisymm ?_ ((polytopeSet_closedInterior s).finrank_vectorSpan_add_one_le_ncard hne)
  calc (extremePoints ℝ s.closedInterior).ncard ≤ (range s.points).ncard :=
        ncard_le_ncard (s.convexHull_eq_closedInterior ▸ extremePoints_convexHull_subset)
          (finite_range _)
    _ = m + 1 := by rw [ncard_range_of_injective s.independent.injective]; simp
    _ = finrank ℝ (vectorSpan ℝ s.closedInterior) + 1 := by rw [hfr]

/-- **Corollary.** Let `X` be a polytope combinatorially equivalent to a
stacking `X'` of `w'` on `G'` over `Y'`, with `dim X' ≥ 3`, where `Y'` has type `M`. Then `X` is a
stacking of some `w` on some `G` over some `Y`, and `Y` has type `M`. Steps (1)-(3): the vertex `w`
of `X` corresponding to `w'` satisfies the hypotheses of `isStacking_of_simple_vertex`: `X` has the
vertex count of `X'`, so is not a simplex; `w` lies in as many edges as `w'`; and a facet `K ∋ w`
has `e K` a simplex, with as many vertices as `K`, so `K` is a simplex. Step (4) is
`IsStacking.combEquiv_of_orderIso`. -/
theorem CombEquiv.exists_isStacking {X : Set E} {X' Y' G' : Set E'} {w' : E'} {M : Set F}
    (hX : PolytopeSet X) (h : CombEquiv X X') (hs : IsStacking X' Y' G' w') (hM : CombEquiv Y' M)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ X')) :
    ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧ CombEquiv Y M := by
  obtain ⟨e⟩ := h
  have hX' := hs.polytopeSet_self
  have hne' : X'.Nonempty := hs.nonempty_facet.mono (hs.facet_subset.trans hs.subset)
  obtain ⟨-, hfin⟩ := finrank_vectorSpan_eq_of_orderIso hX hX' hne' e
  have hd' : 2 ≤ finrank ℝ (vectorSpan ℝ Y') := by
    rw [← hs.finrank_vectorSpan_eq]
    omega
  obtain ⟨ν, hν⟩ := exists_vertexEquiv hX hX' e
  set a : extremePoints ℝ X := ν.symm ⟨w', hs.mem_extremePoints⟩ with ha
  have hνa : ν a = ⟨w', hs.mem_extremePoints⟩ := ν.apply_symm_apply _
  have hw : ∀ F : Face X, (a : E) ∈ (F : Set E) ↔ w' ∈ (e F : Set E') := fun F ↦ by
    rw [hν F a, hνa]
  have hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1 := by
    have h1 := CombEquiv.natCard_rank_eq hX hX' ⟨e⟩ 1
    rw [hX.natCard_rank_eq_one, hX'.natCard_rank_eq_one] at h1
    rw [h1, hfin]
    exact hs.ncard_extremePoints_ne hd'
  have hsimple : Nat.card {K : Face X // K.rank = 2 ∧ (a : E) ∈ (K : Set E)} =
      finrank ℝ (vectorSpan ℝ X) := by
    have : Nat.card {K : Face X // K.rank = 2 ∧ (a : E) ∈ (K : Set E)} =
        Nat.card {K : Face X' // K.rank = 2 ∧ w' ∈ (K : Set E')} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun F ↦ by
        change F.rank = 2 ∧ _ ↔ (e F).rank = 2 ∧ _
        rw [hw F, Face.rank_orderIso_apply hX hX' e F]
        exact Iff.rfl)
    rw [this, hs.natCard_edges_mem hd', hfin]
  have hstar : ∀ K : Face X, K.rank = finrank ℝ (vectorSpan ℝ X) → (a : E) ∈ (K : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (K : Set E) = s.closedInterior := by
    intro K hK haK
    have hrk : (e K).rank = finrank ℝ (vectorSpan ℝ X') := by
      rw [Face.rank_orderIso_apply hX hX' e K, hK, hfin]
    obtain ⟨m, s, hs'⟩ := hs.exists_simplex_of_facet_mem (e K) hrk ((hw K).1 haK)
    have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
    have hn1 : (extremePoints ℝ (e K : Set E')).ncard =
        finrank ℝ (vectorSpan ℝ (e K : Set E')) + 1 := by
      rw [hs']
      exact ncard_extremePoints_closedInterior s
    have hr1 := Face.rank_eq_finrank_vectorSpan_add_one K ⟨a, haK⟩
    have hr2 := Face.rank_eq_finrank_vectorSpan_add_one (e K)
      ⟨w', (hw K).1 haK⟩
    rw [Face.rank_orderIso_apply hX hX' e K] at hr2
    have hn : (extremePoints ℝ (K : Set E)).ncard = finrank ℝ (vectorSpan ℝ (K : Set E)) + 1 := by
      rw [ncard_extremePoints_orderIso e ν hν K, hn1]
      omega
    obtain ⟨s2, -, hs2⟩ := hKP.exists_affineSimplex_of_ncard_extremePoints_eq hn
    exact ⟨_, s2, hs2.symm⟩
  have hst := isStacking_of_simple_vertex hX hns a.property hsimple hstar
  refine ⟨_, _, a, hst, ?_⟩
  have hdY : 2 ≤ finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ X \ {(a : E)}))) := by
    rw [← hst.finrank_vectorSpan_eq, hfin]
    omega
  exact (hst.combEquiv_of_orderIso hs hdY hd' e hw).trans hM

end KalaiD5
