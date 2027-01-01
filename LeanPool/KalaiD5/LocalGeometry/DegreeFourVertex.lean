/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Simplicial
public import LeanPool.KalaiD5.LocalGeometry.CoverMoment
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# A vertex of degree four in a four-polytope

Let `X` be a polytope of dimension `4` and `v` a vertex lying in exactly four edges.
* `natCard_facets_mem_eq_four_of_degree_four`: `v` lies in exactly four facets, and each such facet
  contains exactly three of the four neighbours of `v`.
* `existsUnique_facet_inter_neighbours_eq`: every three-element set `T` of neighbours of `v` is
  `N(v) ∩ V(G)` for exactly one facet `G ∋ v`.

Route. Four facets through `v` by `natCard_facets_mem_eq`; the excess sum `Q_v = 0`
(`finsum_natCard_edges_mem_facets_sub_three`) with `deg_G v ≥ 3` on every facet gives
`deg_G v = 3`. Two distinct facets through `v` meet in a face of rank at most `3`, which has at
most two vertices if its rank is at most `2`, and at most two neighbours of `v` if it is a polygon;
so `G ↦ N(v) ∩ V(G)` is injective into the three-subsets of the four neighbours, and by counting it
is bijective. There is no (TZ) hypothesis and no dimension-five content.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

private theorem setOf_isEdge_face_eq (G : Face X) {v : E} (hvG : v ∈ (G : Set E)) :
    {w | IsEdge (G : Set E) v w} = {w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E) := by
  ext w
  constructor
  · intro h
    have hw : w ∈ extremePoints ℝ (G : Set E) := IsEdge.mem_extremePoints_right h
    exact ⟨(isEdge_face_iff G hvG (extremePoints_subset hw)).1 h, hw⟩
  · rintro ⟨h, hw⟩
    exact (isEdge_face_iff G hvG (extremePoints_subset hw)).2 h

private theorem mem_extremePoints_face (G : Face X) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hvG : v ∈ (G : Set E)) : v ∈ extremePoints ℝ (G : Set E) := by
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [hV]
  exact ⟨hvG, hv⟩

/-- Part (a)(v), first part, for every four-polytope: a vertex of degree
four lies in exactly four facets, each containing exactly three of its neighbours. -/
theorem natCard_facets_mem_eq_four_of_degree_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = 4) :
    Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} = 4 ∧
      ∀ G : Face X, G.rank = 4 → v ∈ (G : Set E) →
        ({w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E)).ncard = 3 := by
  classical
  have hk := natCard_facets_mem_eq hX (n := 3) h4 hv hdeg
  refine ⟨hk, fun G hG hvG ↦ ?_⟩
  have := hX.finite_face
  have : Fintype {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} := Fintype.ofFinite _
  have hQ := hX.finsum_natCard_edges_mem_facets_sub_three h4 hv
  rw [degreeExcess, facetExcess, hdeg, hk, finsum_eq_sum_of_fintype] at hQ
  have hnn : ∀ G' : {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)},
      0 ≤ ((Nat.card {K : Face (G'.val : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} : ℤ) - 3) := by
    intro G'
    have hGp : PolytopeSet (G'.val : Set E) := G'.val.isFaceOf.polytopeSet hX
    have h3 : finrank ℝ (vectorSpan ℝ (G'.val : Set E)) = 3 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one G'.val G'.property.1
    have := hGp.finrank_le_natCard_edges_mem (mem_extremePoints_face G'.val hv G'.property.2)
    rw [h3] at this
    omega
  have hzero : (Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} : ℤ) - 3 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun G' _ ↦ hnn G').1 (by rw [hQ]; norm_num)
      ⟨G, hG, hvG⟩ (Finset.mem_univ _)
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  rw [← setOf_isEdge_face_eq G hvG,
    ← hGp.natCard_edges_mem_eq_ncard_isEdge (mem_extremePoints_face G hv hvG)]
  omega

/-- Two facets through `v` containing the same three neighbours of `v` coincide: otherwise their
intersection is a face of rank at most `3` containing three edges at `v`. -/
private theorem eq_of_inter_neighbours_eq (hX : PolytopeSet X) {v : E}
    (hv : v ∈ extremePoints ℝ X) {G G' : Face X} (hG : G.rank = 4) (hG' : G'.rank = 4)
    (hvG : v ∈ (G : Set E)) (hvG' : v ∈ (G' : Set E))
    (h3 : ({w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E)).ncard = 3)
    (heq : {w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E) =
      {w | IsEdge X v w} ∩ extremePoints ℝ (G' : Set E)) : G = G' := by
  by_contra hne
  set T₀ := {w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E) with hT₀
  let K : Face X := ⟨(G : Set E) ∩ G', G.isFaceOf.inter G'.isFaceOf⟩
  have hKG : K < G := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun h ↦ hne ?_
    have hle : G ≤ G' := fun x hx ↦ by
      have : x ∈ (K : Set E) := by rw [h]; exact hx
      exact this.2
    rcases eq_or_lt_of_le hle with h' | h'
    · exact h'
    · have := Face.rank_strictMono hX h'
      omega
  have hK3 : K.rank ≤ 3 := by
    have := Face.rank_strictMono hX hKG
    omega
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hVK : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
    K.isFaceOf.extremePoints_eq
  have hTK : T₀ ⊆ extremePoints ℝ (K : Set E) := by
    intro w hw
    have hw' : w ∈ {w | IsEdge X v w} ∩ extremePoints ℝ (G' : Set E) := heq ▸ hw
    rw [hVK]
    exact ⟨⟨extremePoints_subset hw.2, extremePoints_subset hw'.2⟩,
      IsEdge.mem_extremePoints_right hw.1⟩
  have hfinK := hKp.extremePoints_finite
  rcases (by omega : K.rank ≤ 2 ∨ K.rank = 3) with hK | hK
  · have h2 := Face.ncard_extremePoints_le_two hX K hK
    have := Set.ncard_le_ncard hTK hfinK
    omega
  · have hK2 : finrank ℝ (vectorSpan ℝ (K : Set E)) = 2 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one K hK
    have hvK : v ∈ extremePoints ℝ (K : Set E) := by rw [hVK]; exact ⟨⟨hvG, hvG'⟩, hv⟩
    have h2 := hKp.natCard_polygon_edges_mem hK2 hvK
    rw [hKp.natCard_edges_mem_eq_ncard_isEdge hvK] at h2
    have hsub : T₀ ⊆ {w | IsEdge (K : Set E) v w} := fun w hw ↦
      (isEdge_face_iff K (show v ∈ (K : Set E) from ⟨hvG, hvG'⟩)
        (extremePoints_subset (hTK hw))).2 hw.1
    have hfin : {w | IsEdge (K : Set E) v w}.Finite :=
      hfinK.subset fun w hw ↦ IsEdge.mem_extremePoints_right hw
    have := Set.ncard_le_ncard hsub hfin
    omega

/-- Part (a)(v), second part, for every four-polytope: at a vertex `v` of
degree four, every three-element set `T` of neighbours is `N(v) ∩ V(G)` for exactly one facet
`G ∋ v`. -/
theorem existsUnique_facet_inter_neighbours_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = 4)
    {T : Set E} (hT : T ⊆ {w | IsEdge X v w}) (hT3 : T.ncard = 3) :
    ∃! G : Face X, G.rank = 4 ∧ v ∈ (G : Set E) ∧
      {w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E) = T := by
  classical
  obtain ⟨hk, h3⟩ := natCard_facets_mem_eq_four_of_degree_four hX h4 hv hdeg
  have := hX.finite_face
  have hNfin : {w | IsEdge X v w}.Finite :=
    hX.extremePoints_finite.subset fun w hw ↦ IsEdge.mem_extremePoints_right hw
  set N := hNfin.toFinset with hNdef
  have hN4 : N.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card _ hNfin, ← hX.natCard_edges_mem_eq_ncard_isEdge hv, hdeg]
  let A : Face X → Set E := fun G ↦ {w | IsEdge X v w} ∩ extremePoints ℝ (G : Set E)
  have hAfin : ∀ G, (A G).Finite := fun G ↦ hNfin.subset inter_subset_left
  let f : {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} → {s : Finset E // s ∈ N.powersetCard 3} :=
    fun G ↦ ⟨(hAfin G.val).toFinset, Finset.mem_powersetCard.2 ⟨fun w hw ↦ by
      simp only [Set.Finite.mem_toFinset, hNdef, A] at hw ⊢; exact hw.1, by
      rw [← Set.ncard_eq_toFinset_card _ (hAfin G.val)]; exact h3 G.val G.property.1 G.property.2⟩⟩
  have hfA : ∀ G, ((f G).val : Set E) = A G.val := fun G ↦ Set.Finite.coe_toFinset _
  have hfinj : Function.Injective f := fun G G' h ↦ by
    have h' : A G.val = A G'.val := by rw [← hfA, ← hfA, h]
    exact Subtype.ext (eq_of_inter_neighbours_eq hX hv G.property.1 G'.property.1 G.property.2
        G'.property.2
      (h3 _ G.property.1 G.property.2) h')
  have hfbij : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩
    rw [hk, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, hN4]
    rfl
  have hTfin : T.Finite := hNfin.subset hT
  have hs : hTfin.toFinset ∈ N.powersetCard 3 := Finset.mem_powersetCard.2 ⟨fun w hw ↦ by
      simp only [Set.Finite.mem_toFinset, hNdef] at hw ⊢; exact hT hw, by
      rw [← Set.ncard_eq_toFinset_card _ hTfin]; exact hT3⟩
  obtain ⟨G, hG⟩ := hfbij.2 ⟨_, hs⟩
  have hGT : A G.val = T := by
    rw [← hfA, hG]
    exact Set.Finite.coe_toFinset _
  refine ⟨G.val, ⟨G.property.1, G.property.2, hGT⟩, fun G' ⟨hG'4, hvG', hG'T⟩ ↦ ?_⟩
  exact eq_of_inter_neighbours_eq hX hv hG'4 G.property.1 hvG' G.property.2
      (by rw [hG'T]; exact hT3)
    (hG'T.trans hGT.symm)

end KalaiD5.PolytopeSet
