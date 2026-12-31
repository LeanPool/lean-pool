/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.LocalGeometry.DegreeFourVertex
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareStructureAux
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# Small faces of a four-polytope with tetrahedral and bipyramidal facets

Let `X` be a polytope of dimension `4` satisfying (TZ): every facet has four vertices (kind T, a
tetrahedron) or five vertices and nine edges (kind Z, a triangular bipyramid). Write `V(F)` for
`extremePoints ℝ (F : Set E)`.
* (i) `ncard_extremePoints_le_three_of_rank_le_three`,
  `ncard_extremePoints_eq_three_of_rank_eq_three`: a face of rank at most `3` has at most three,
  pairwise adjacent, vertices; every `2`-face is a triangle.
* (ii) `ncard_extremePoints_inter_le_three_of_facets`: two distinct facets share at most three,
  pairwise adjacent, vertices.
* (iii) `exists_apexPair_of_bipyramid` (any polytope `X`): a face with five vertices and nine edges
  has exactly one nonedge between its vertices, its apex pair.
* (iv) `eq_of_le_of_forall_mem_of_bipyramid`: a face inside a facet of kind Z containing the three
  vertices off a nonedge is the facet.
* (v) `isEdge_of_isEdge_of_degree_four`: the neighbours of a vertex of degree four are pairwise
  adjacent.
* (vi) `natCard_facets_add_natCard_bipyramids_eq_eleven`: with `f₀ = 7` and `f₁ = 18`,
  `f₃ + ζ = 11`.

Route. (i) from `Face.exists_le_rank_eq_finrank`, `ncard_extremePoints_face_eq_rank` and
`ncard_extremePoints_twoFace_eq_three_of_nine`; (ii) from (i) and `IsFaceOf.extremePoints_inter`;
(iii) from `ncard_nonEdges_add` and `nonEdges_face` (`5² - 5 - 2 · 9 = 2` ordered nonedges); (iv)
from the vertex figure at an apex (`exists_vertexFigure_card`, `natCard_polygon_edges`) and `f₂ = 6`
(`five_vertex_counts`); (v) from `existsUnique_facet_inter_neighbours_eq` and (iii); (vi) from
`natCard_tetrahedra_add_two_mul_bipyramids` with `g = 0` by the triangle clause.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- A vertex of `X` lying in a face `G` is a vertex of `G`. -/
private theorem mem_extremePoints_face_of_mem (G : Face X) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hvG : v ∈ (G : Set E)) : v ∈ extremePoints ℝ (G : Set E) := by
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [hV]
  exact ⟨hvG, hv⟩

/-- Two distinct vertices of a face of rank at most `2` span an edge of `X`: the face has at most
two vertices (`Face.ncard_extremePoints_le_two`), so it is the segment between them. -/
private theorem isEdge_of_mem_face_of_rank_le_two (hX : PolytopeSet X) {K : Face X}
    (hK : K.rank ≤ 2) {x y : E} (hx : x ∈ extremePoints ℝ (K : Set E))
    (hy : y ∈ extremePoints ℝ (K : Set E)) (hxy : x ≠ y) : IsEdge X x y := by
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hV : ({x, y} : Set E) = extremePoints ℝ (K : Set E) :=
    eq_of_subset_of_ncard_le (insert_subset hx (singleton_subset_iff.2 hy))
      (by rw [ncard_pair hxy]; exact Face.ncard_extremePoints_le_two hX K hK)
      hKp.extremePoints_finite
  have hseg : (K : Set E) = segment ℝ x y := by
    rw [← hKp.convexHull_extremePoints, ← hV, convexHull_pair]
  exact ⟨K, (K.rank_eq_two_iff_of_coe_eq_segment hseg).2 hxy, hseg⟩

/-! ### (i): faces of rank at most three -/

/-- The triangle clause of part (a)(i): under (TZ) every `2`-face (a face
of rank `3`) of `X` has three vertices. It lies in a facet `G` (`Face.exists_le_rank_eq_finrank`);
a tetrahedral `G` is a simplex (`ncard_extremePoints_face_eq_rank`), and the `2`-faces of a facet of
kind Z are triangles (`ncard_extremePoints_twoFace_eq_three_of_nine`). -/
theorem ncard_extremePoints_eq_three_of_rank_eq_three (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {K : Face X} (hK : K.rank = 3) : (extremePoints ℝ (K : Set E)).ncard = 3 := by
  have hKX : (K : Set E) ≠ X := fun h ↦ by
    have := Face.finrank_vectorSpan_of_rank_eq_add_one K (k := 2) hK
    rw [h, h4] at this
    omega
  obtain ⟨F, hKF, hF⟩ := Face.exists_le_rank_eq_finrank hX K hKX
  rw [h4] at hF
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F hF
  let K' : Face (F : Set E) := ⟨K, K.isFaceOf.of_subset F.isFaceOf hKF⟩
  have hK' : K'.rank = 3 := hK
  rcases hTZ F hF with h | ⟨h5, h9⟩
  · have := hFp.ncard_extremePoints_face_eq_rank (by rw [h, h3]) K'
    rw [hK'] at this
    exact this
  · exact ncard_extremePoints_twoFace_eq_three_of_nine hFp h3 h5 h9 hK'

/-- **(a)(i)**: under (TZ) a face of rank at most `3` has at most three
vertices, and any two of them span an edge of `X`. Rank at most `2`: at most two vertices, and two
only on an edge. Rank `3`: a triangle (`ncard_extremePoints_eq_three_of_rank_eq_three`), whose
vertices are pairwise adjacent (`isEdge_of_mem_face_of_ncard_eq_three`). -/
theorem ncard_extremePoints_le_three_of_rank_le_three (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {K : Face X} (hK : K.rank ≤ 3) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 3 ∧ ∀ x ∈ extremePoints ℝ (K : Set E),
      ∀ y ∈ extremePoints ℝ (K : Set E), x ≠ y → IsEdge X x y := by
  rcases (by omega : K.rank ≤ 2 ∨ K.rank = 3) with hK2 | hK3
  · exact ⟨(Face.ncard_extremePoints_le_two hX K hK2).trans (by norm_num),
      fun x hx y hy hxy ↦ isEdge_of_mem_face_of_rank_le_two hX hK2 hx hy hxy⟩
  · have h3 := ncard_extremePoints_eq_three_of_rank_eq_three hX h4 hTZ hK3
    exact ⟨h3.le, fun x hx y hy hxy ↦ isEdge_of_mem_face_of_ncard_eq_three hX hK h3 hx hy hxy⟩

/-! ### (ii): two facets -/

/-- **(a)(ii)**: under (TZ) two distinct facets share at most three
vertices, and any two of them span an edge of `X`. The intersection `R ∩ S` is a face
(`IsFaceOf.inter`) with vertices `V(R) ∩ V(S)` (`IsFaceOf.extremePoints_inter`); it is not `R`, so
its rank is at most `3`; apply (i). -/
theorem ncard_extremePoints_inter_le_three_of_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {R S : Face X} (hR : R.rank = 4) (hS : S.rank = 4) (hRS : R ≠ S) :
    (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E)).ncard ≤ 3 ∧
      ∀ x ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E),
        ∀ y ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E), x ≠ y → IsEdge X x y := by
  let K : Face X := ⟨(R : Set E) ∩ S, R.isFaceOf.inter S.isFaceOf⟩
  have hKR : K < R := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun h ↦ hRS ?_
    have hle : R ≤ S := fun x hx ↦ by
      have : x ∈ (K : Set E) := by rw [h]; exact hx
      exact this.2
    rcases eq_or_lt_of_le hle with h' | h'
    · exact h'
    · have := Face.rank_strictMono hX h'
      omega
  have hK3 : K.rank ≤ 3 := by
    have := Face.rank_strictMono hX hKR
    omega
  have hV : extremePoints ℝ (K : Set E) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E) :=
    R.isFaceOf.extremePoints_inter S.isFaceOf
  rw [← hV]
  exact ncard_extremePoints_le_three_of_rank_le_three hX h4 hTZ hK3

/-! ### (iii): the apex pair of a bipyramid -/

/-- In a face `G` with five vertices and nine edges, the ordered nonedges between vertices of `G`
are `(x, y)` and `(y, x)` for any one nonedge `{x, y}`: there are `5² - 5 - 2 · 9 = 2` of them
(`ncard_nonEdges_add`, `nonEdges_face`). -/
private theorem eq_or_eq_of_not_isEdge_of_bipyramid (hX : PolytopeSet X) {G : Face X}
    (h5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) {x y : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y)
    (hn : ¬ IsEdge X x y) {u w : E} (hu : u ∈ extremePoints ℝ (G : Set E))
    (hw : w ∈ extremePoints ℝ (G : Set E)) (huw : u ≠ w) (hn' : ¬ IsEdge X u w) :
    (u = x ∧ w = y) ∨ (u = y ∧ w = x) := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hcount := hGp.ncard_nonEdges_add
  rw [nonEdges_face G, h5, h9] at hcount
  have hsub : ({(x, y), (y, x)} : Set (E × E)) ⊆ nonEdges X (extremePoints ℝ (G : Set E)) := by
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨hx, hy, hxy, hn⟩
    · exact ⟨hy, hx, hxy.symm, fun h ↦ hn h.symm⟩
  have hfin : (nonEdges X (extremePoints ℝ (G : Set E))).Finite :=
    (hGp.extremePoints_finite.prod hGp.extremePoints_finite).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have heq := eq_of_subset_of_ncard_le hsub
    (by rw [ncard_pair fun h ↦ hxy (Prod.ext_iff.1 h).1]; omega) hfin
  have hmem : (u, w) ∈ nonEdges X (extremePoints ℝ (G : Set E)) := ⟨hu, hw, huw, hn'⟩
  rw [← heq] at hmem
  simpa [Prod.ext_iff] using hmem

/-- **(a)(iii)**, kind Z, for any polytope `X`: a face `G` with five
vertices and nine edges has a nonedge `{x, y}` between its vertices, its apex pair, and it is the
only one. Of the `20` ordered pairs of distinct vertices, `18` are edges of `G`
(`ncard_nonEdges_add`), and the edges of `G` are the edges of `X` between its vertices
(`nonEdges_face`). -/
theorem exists_apexPair_of_bipyramid (hX : PolytopeSet X) {G : Face X}
    (h5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) :
    ∃ x ∈ extremePoints ℝ (G : Set E), ∃ y ∈ extremePoints ℝ (G : Set E), x ≠ y ∧
      ¬ IsEdge X x y ∧ ∀ u ∈ extremePoints ℝ (G : Set E), ∀ w ∈ extremePoints ℝ (G : Set E),
        u ≠ w → ¬ IsEdge X u w → (u = x ∧ w = y) ∨ (u = y ∧ w = x) := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hcount := hGp.ncard_nonEdges_add
  rw [nonEdges_face G, h5, h9] at hcount
  obtain ⟨p, hx, hy, hxy, hn⟩ :=
    nonempty_of_ncard_ne_zero (s := nonEdges X (extremePoints ℝ (G : Set E))) (by omega)
  exact ⟨p.1, hx, p.2, hy, hxy, hn, fun u hu w hw huw hn' ↦
    eq_or_eq_of_not_isEdge_of_bipyramid hX h5 h9 hx hy hxy hn hu hw huw hn'⟩

/-! ### (iv): the equator of a bipyramid -/

/-- In a facet `R` with five vertices and nine edges, a vertex `x` of a nonedge `{x, y}` lies in
exactly three `2`-faces of `R`: its neighbours in `R` are the three vertices other than `x, y`
(by the uniqueness of the nonedge), and the vertex figure of `R` at `x` is a polygon with as
many edges as vertices (`exists_vertexFigure_card`, `natCard_polygon_edges`). -/
private theorem natCard_twoFaces_mem_eq_three (hX : PolytopeSet X) {R : Face X}
    (hR : R.rank = 4) (h5 : (extremePoints ℝ (R : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9) {x y : E}
    (hx : x ∈ extremePoints ℝ (R : Set E)) (hy : y ∈ extremePoints ℝ (R : Set E)) (hxy : x ≠ y)
    (hn : ¬ IsEdge X x y) :
    Nat.card {C : Face (R : Set E) // C.rank = 3 ∧ x ∈ (C : Set E)} = 3 := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 2 + 1 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one R hR
  obtain ⟨Y, hY, hY2, hcard⟩ := hRp.exists_vertexFigure_card hx hR3
  have hN : {w | IsEdge (R : Set E) x w} = extremePoints ℝ (R : Set E) \ {x, y} := by
    ext w
    simp only [mem_ofPred_eq, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h
      have hw := h.mem_extremePoints_right
      have h' := (isEdge_face_iff R (extremePoints_subset hx) (extremePoints_subset hw)).1 h
      refine ⟨hw, fun hwx ↦ (isEdge_iff_isFaceOf_segment.1 h).1 hwx.symm, fun hwy ↦ hn ?_⟩
      rw [← hwy]
      exact h'
    · rintro ⟨hw, hwx, hwy⟩
      refine (isEdge_face_iff R (extremePoints_subset hx) (extremePoints_subset hw)).2 ?_
      by_contra h
      rcases eq_or_eq_of_not_isEdge_of_bipyramid hX h5 h9 hx hy hxy hn hx hw (Ne.symm hwx) h with
        ⟨-, h'⟩ | ⟨h', -⟩
      · exact hwy h'
      · exact hxy h'
  have hdeg : Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} = 3 := by
    have := ncard_sdiff_add_ncard_of_subset (insert_subset hx (singleton_subset_iff.2 hy))
      hRp.extremePoints_finite
    rw [h5, ncard_pair hxy] at this
    rw [hRp.natCard_edges_mem_eq_ncard_isEdge hx, hN]
    omega
  have h1 : Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} =
      Nat.card {H : Face Y // H.rank = 1} := hcard 1
  have h2 : Nat.card {K : Face (R : Set E) // K.rank = 3 ∧ x ∈ (K : Set E)} =
      Nat.card {H : Face Y // H.rank = 2} := hcard 2
  rw [h2, hY.natCard_polygon_edges hY2, ← hY.natCard_rank_eq_one, ← h1, hdeg]

/-- **(a)(iv)**: under (TZ), let `R` be a facet with five vertices and
`{x, y}` a nonedge between its vertices. A face `K ≤ R` containing the three other vertices of `R`
is `R`. Otherwise `K` has rank at most `3`, so by (i) `V(K)` is exactly those three vertices and `K`
is a `2`-face of `R` avoiding `x` and `y`. But `x` and `y` each lie in three `2`-faces of `R`, no
`2`-face contains both (i), and `R` has only six `2`-faces (`five_vertex_counts`). -/
theorem eq_of_le_of_forall_mem_of_bipyramid (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {R : Face X} (hR : R.rank = 4) (hR5 : (extremePoints ℝ (R : Set E)).ncard = 5) {x y : E}
    (hx : x ∈ extremePoints ℝ (R : Set E)) (hy : y ∈ extremePoints ℝ (R : Set E)) (hxy : x ≠ y)
    (hn : ¬ IsEdge X x y) {K : Face X} (hKR : K ≤ R)
    (hK : ∀ w ∈ extremePoints ℝ (R : Set E), w ≠ x → w ≠ y → w ∈ (K : Set E)) : K = R := by
  have h9 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 := by
    rcases hTZ R hR with h | ⟨-, h⟩
    · omega
    · exact h
  by_contra hne
  have hK3 : K.rank ≤ 3 := by
    have := Face.rank_strictMono hX (lt_of_le_of_ne hKR hne)
    omega
  have hKle := (ncard_extremePoints_le_three_of_rank_le_three hX h4 hTZ hK3).1
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hVR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
    R.isFaceOf.extremePoints_eq
  have hKfin := (K.isFaceOf.polytopeSet hX).extremePoints_finite
  -- the three vertices of `R` other than `x, y` are vertices of `K`
  have hsub : extremePoints ℝ (R : Set E) \ {x, y} ⊆ extremePoints ℝ (K : Set E) := by
    rintro w ⟨hw, hw'⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw'
    exact mem_extremePoints_face_of_mem K (hVR ▸ hw).2 (hK w hw hw'.1 hw'.2)
  have hEq : (extremePoints ℝ (R : Set E) \ {x, y}).ncard = 3 := by
    have := ncard_sdiff_add_ncard_of_subset (insert_subset hx (singleton_subset_iff.2 hy))
      hRp.extremePoints_finite
    rw [hR5, ncard_pair hxy] at this
    omega
  have hnotK : ∀ z ∈ ({x, y} : Set E), z ∈ extremePoints ℝ (R : Set E) → z ∉ (K : Set E) := by
    intro z hz hzR hzK
    have hz' : z ∉ extremePoints ℝ (R : Set E) \ {x, y} := fun h ↦ h.2 hz
    have := ncard_le_ncard (insert_subset (mem_extremePoints_face_of_mem K (hVR ▸ hzR).2 hzK)
      hsub) hKfin
    rw [ncard_insert_of_notMem hz' (hRp.extremePoints_finite.subset sdiff_subset), hEq] at this
    omega
  have hxK : x ∉ (K : Set E) := hnotK x (mem_insert x _) hx
  have hyK : y ∉ (K : Set E) := hnotK y (mem_insert_of_mem x rfl) hy
  have hKrk : K.rank = 3 := by
    by_contra h
    have := Face.ncard_extremePoints_le_two hX K (by omega)
    have := ncard_le_ncard hsub hKfin
    omega
  -- count the `2`-faces of `R`
  have := hRp.finite_face
  let K' : Face (R : Set E) := ⟨K, K.isFaceOf.of_subset R.isFaceOf hKR⟩
  set A : Set (Face (R : Set E)) := {C | C.rank = 3 ∧ x ∈ (C : Set E)} with hA
  set B : Set (Face (R : Set E)) := {C | C.rank = 3 ∧ y ∈ (C : Set E)} with hB
  have hA3 : A.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_twoFaces_mem_eq_three hX hR hR5 h9 hx hy hxy hn
  have hB3 : B.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_twoFaces_mem_eq_three hX hR hR5 h9 hy hx hxy.symm fun h ↦ hn h.symm
  have hf2 : {C : Face (R : Set E) | C.rank = 3}.ncard = 6 := by
    rw [← Nat.card_coe_set_eq]
    rcases (five_vertex_counts hRp (Face.finrank_vectorSpan_of_rank_eq_add_one R hR) hR5).1 with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · omega
    · exact h2
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun C hCA hCB ↦ by
    have hC : (R.ofFace C).rank ≤ 3 := hCA.1.le
    have hxC := mem_extremePoints_face_of_mem (R.ofFace C) (hVR ▸ hx).2 hCA.2
    have hyC := mem_extremePoints_face_of_mem (R.ofFace C) (hVR ▸ hy).2 hCB.2
    exact hn ((ncard_extremePoints_le_three_of_rank_le_three hX h4 hTZ hC).2 x hxC y hyC hxy)
  have hK'AB : K' ∉ A ∪ B := by
    rintro (h | h)
    · exact hxK h.2
    · exact hyK h.2
  have hsub3 : insert K' (A ∪ B) ⊆ {C : Face (R : Set E) | C.rank = 3} := by
    rintro C (rfl | h | h)
    · exact hKrk
    · exact h.1
    · exact h.1
  have := ncard_le_ncard hsub3 (Set.toFinite _)
  rw [ncard_insert_of_notMem hK'AB (Set.toFinite _),
    ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA3, hB3, hf2] at this
  omega

/-! ### (v): a vertex of degree four -/

/-- **(a)(v)**, under (TZ): the neighbours of a vertex `v` of degree
four are pairwise adjacent. For neighbours `x ≠ y` choose a third neighbour `z`; the facet `G ∋ v`
with `N(v) ∩ V(G) = {x, y, z}` (`existsUnique_facet_inter_neighbours_eq`) is a tetrahedron,
whose vertices are pairwise adjacent, or of kind Z; then a fifth vertex `w` of `G` is not adjacent
to `v`,
and `{v, w}` would be a second nonedge of `G` besides `{x, y}`, against (iii). -/
theorem isEdge_of_isEdge_of_degree_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    {v : E} (hv : v ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = 4) {x y : E}
    (hx : IsEdge X v x) (hy : IsEdge X v y) (hxy : x ≠ y) : IsEdge X x y := by
  have hNfin : {w | IsEdge X v w}.Finite :=
    hX.extremePoints_finite.subset fun w hw ↦ IsEdge.mem_extremePoints_right hw
  have hN4 : {w | IsEdge X v w}.ncard = 4 := by
    rw [← hX.natCard_edges_mem_eq_ncard_isEdge hv, hdeg]
  obtain ⟨z, hz, hzxy⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := ({x, y} : Set E))
    (t := {w | IsEdge X v w}) (by rw [ncard_pair hxy, hN4]; norm_num)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzxy
  set T : Set E := {x, y, z} with hTdef
  have hT : T ⊆ {w | IsEdge X v w} := by
    intro w hw
    simp only [hTdef, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hT3 : T.ncard = 3 := ncard_eq_three.2 ⟨x, y, z, hxy, Ne.symm hzxy.1, Ne.symm hzxy.2, rfl⟩
  obtain ⟨G, ⟨hG, hvG, hGT⟩, -⟩ := existsUnique_facet_inter_neighbours_eq hX h4 hv hdeg hT hT3
  have hTG : T ⊆ extremePoints ℝ (G : Set E) := by
    rw [← hGT]
    exact inter_subset_right
  have hxG : x ∈ extremePoints ℝ (G : Set E) := hTG (by simp [hTdef])
  have hyG : y ∈ extremePoints ℝ (G : Set E) := hTG (by simp [hTdef])
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  by_contra hn
  rcases hTZ G hG with hG4 | ⟨hG5, hG9⟩
  · -- a tetrahedron: any two vertices span an edge
    have hG3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one G hG
    exact hn ((isEdge_face_iff G (extremePoints_subset hxG) (extremePoints_subset hyG)).1
      (hGp.isEdge_of_ncard_extremePoints_eq (by rw [hG4, hG3]) hxG hyG hxy))
  · -- kind Z: a fifth vertex `w ∉ {v} ∪ T` gives a second nonedge `{v, w}`
    have hvG' : v ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face_of_mem G hv hvG
    have hvT : v ∉ T := fun h ↦ (isEdge_iff_isFaceOf_segment.1 (hT h)).1 rfl
    obtain ⟨w, hw, hwT⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := insert v T)
      (t := extremePoints ℝ (G : Set E))
      (by rw [ncard_insert_of_notMem hvT (hNfin.subset hT), hT3, hG5]; norm_num)
      ((hNfin.subset hT).insert v)
    rw [mem_insert_iff, not_or] at hwT
    have hvw : ¬ IsEdge X v w := fun h ↦ hwT.2 (by rw [← hGT]; exact ⟨h, hw⟩)
    rcases eq_or_eq_of_not_isEdge_of_bipyramid hX hG5 hG9 hxG hyG hxy hn hvG' hw
      (Ne.symm hwT.1) hvw with ⟨h, -⟩ | ⟨h, -⟩
    · exact (isEdge_iff_isFaceOf_segment.1 hx).1 h
    · exact (isEdge_iff_isFaceOf_segment.1 hy).1 h

/-! ### (vi): `f₃ + ζ = 11` -/

/-- **(a)(vi)**: under (TZ), with `f₀ = 7` and `f₁ = 18`, the number of
facets plus the number `ζ` of facets of kind Z is `11`. By
(`natCard_tetrahedra_add_two_mul_bipyramids`), `#T + 2ζ = 5 + 4u - 5v - 3g` with `u = 4`, `v = 2`,
and `g = 0` since every `2`-face is a triangle (the triangle clause of (i)); and `f₃ = #T + ζ`. -/
theorem natCard_facets_add_natCard_bipyramids_eq_eleven (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    (h7 : (extremePoints ℝ X).ncard = 7) (h18 : Nat.card {K : Face X // K.rank = 2} = 18) :
    Nat.card {G : Face X // G.rank = 4} + Nat.card {G : Face X // G.rank = 4 ∧
      (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9}
      = 11 := by
  classical
  have := hX.finite_face
  have : Fintype {R : Face X // R.rank = 4} := Fintype.ofFinite _
  have hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 := fun G hG ↦ by
    rcases hTZ G hG with h | h <;> omega
  -- `g = 0`: every `2`-face is a triangle, so `g = f₁ - 4 f₀ + 10 = 0`
  have hg : toricG2 X = 0 := by
    have htri : ∀ C : {C : Face X // C.rank = 3},
        (((extremePoints ℝ ((C : Face X) : Set E)).ncard : ℤ) - 3) = 0 := fun C ↦ by
      rw [ncard_extremePoints_eq_three_of_rank_eq_three hX h4 hTZ C.property]
      norm_num
    rw [toricG2, finsum_eq_zero_of_forall_eq_zero htri, h4, h7, h18]
    norm_num [Nat.choose]
  -- `f₃ = #T + ζ` under (TZ)
  have hcnt : ∀ P : Face X → Prop, Nat.card {G : Face X // G.rank = 4 ∧ P G} =
      ∑ R : {R : Face X // R.rank = 4}, if P R then 1 else 0 := fun P ↦ by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face X ↦ G.rank = 4) P),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hf3 : Nat.card {G : Face X // G.rank = 4} =
      Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} +
        Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} := by
    rw [hcnt, hcnt, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rcases hTZ R.val R.property with h | h
    · simp [h]
    · simp [h]
  have ha := hX.natCard_tetrahedra_add_two_mul_bipyramids h4 hcap
  simp only [charge, vertexSurplus, hg, h7] at ha
  have h18' : ((Nat.card {K : Face X // K.rank = 2} : ℕ) : ℤ) = 18 := by exact_mod_cast h18
  push_cast at ha
  omega

end KalaiD5.PolytopeSet
