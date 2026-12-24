/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarFacets

/-!
# Disjoint-facet matchings, disjoint facets with eight vertices, and bipyramid apices

Write `V(F)` for `extremePoints ℝ F`.
* `IsDisjointFacetMatching`, `disjointFacetMatchingNumber`: ordered pairs of disjoint faces of rank
  `4`, no face used by two pairs, and the largest size of such a family
  (`exists_isDisjointFacetMatching_card_eq`, `card_le_disjointFacetMatchingNumber`).
* the disjoint facets lemma (a) `ncard_extremePoints_eq_four_of_disjoint`: in a polytope with eight
  vertices, two disjoint faces of rank `4` are tetrahedra whose vertex sets cover `V(X)`;
  (b) `eq_of_disjoint_of_disjoint`: a face of rank `4` is disjoint from at most one such face.
  (c) is `PolytopeSet.eq_of_extremePoints_subset` (`UnitFacetPolar.lean`).
* the bipyramid apices lemma (b) `natCard_edges_mem_eq_three_iff_of_not_isEdge`,
  `apices_eq_pair_of_not_isEdge`: in a face with five vertices and nine edges, the vertices of
  degree `3` are exactly the two ends of a nonedge.

The private `ncard_extremePoints_eq_four_of_disjoint` of `ComplementaryTetrahedra.lean` duplicates
(a).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Disjoint-facet matchings -/

/-- **The disjoint facet matching definition**: a disjoint-facet matching of `X` is a finite set
`M` of
ordered pairs `(G, G')` of disjoint faces of `X` of rank `4` (the facets of `X` when
`finrank ℝ (vectorSpan ℝ X) = 4`), such that two different pairs of `M` share no entry. The first
conjunct says that every pair lies in the subtype
`{p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)}`
whose cardinality is `disjointFacetPairs X` (`Packing.lean`). -/
def IsDisjointFacetMatching (X : Set E) (M : Finset (Face X × Face X)) : Prop :=
  (∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- **The disjoint facet matching definition**: the matching number `ν(X)`, the largest size of a
disjoint-facet matching of `X` (`IsDisjointFacetMatching`): of a finite set of ordered pairs of
disjoint faces of rank `4` (the facets when `finrank ℝ (vectorSpan ℝ X) = 4`), no face used by two
pairs. The first conjunct of `IsDisjointFacetMatching` is membership of each pair in the subtype
`{p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)}`
counted by `disjointFacetPairs X` (`Packing.lean`). -/
noncomputable def disjointFacetMatchingNumber (X : Set E) : ℕ :=
  sSup {k | ∃ M, IsDisjointFacetMatching X M ∧ M.card = k}

/-- The sizes of the disjoint-facet matchings of a polytope are bounded by the number of ordered
pairs of faces (finite by `PolytopeSet.finite_face`). -/
private theorem PolytopeSet.bddAbove_disjointFacetMatching (hX : PolytopeSet X) :
    BddAbove {k | ∃ M, IsDisjointFacetMatching X M ∧ M.card = k} := by
  have := hX.finite_face
  have : Fintype (Face X) := Fintype.ofFinite _
  refine ⟨Fintype.card (Face X × Face X), ?_⟩
  rintro k ⟨M, -, rfl⟩
  exact M.card_le_univ

/-- **The disjoint facet matching definition**: a polytope has a disjoint-facet matching of size the
matching number. -/
theorem PolytopeSet.exists_isDisjointFacetMatching_card_eq (hX : PolytopeSet X) :
    ∃ M, IsDisjointFacetMatching X M ∧ M.card = disjointFacetMatchingNumber X :=
  Nat.sSup_mem (s := {k | ∃ M, IsDisjointFacetMatching X M ∧ M.card = k})
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩ hX.bddAbove_disjointFacetMatching

/-- **The disjoint facet matching definition**: every disjoint-facet matching of a polytope has
size at most
the matching number. -/
theorem PolytopeSet.card_le_disjointFacetMatchingNumber (hX : PolytopeSet X)
    {M : Finset (Face X × Face X)} (hM : IsDisjointFacetMatching X M) :
    M.card ≤ disjointFacetMatchingNumber X :=
  le_csSup hX.bddAbove_disjointFacetMatching ⟨M, hM, rfl⟩

/-! ### The disjoint facets lemma -/

/-- **Part (a)**: in a polytope `X` with eight vertices, two disjoint faces `G`,
`G'` of rank `4` have four vertices each, and `V(G) ∪ V(G') = V(X)`. Each has at least
`3 + 1` vertices (`finrank_vectorSpan_add_one_le_ncard`), and `V(G)`, `V(G')` are disjoint subsets
of `V(X)` (`IsFaceOf.extremePoints_eq`). -/
theorem PolytopeSet.ncard_extremePoints_eq_four_of_disjoint (hX : PolytopeSet X)
    (hn8 : (extremePoints ℝ X).ncard = 8) {G G' : Face X} (hG : G.rank = 4) (hG' : G'.rank = 4)
    (hGG' : Disjoint (G : Set E) (G' : Set E)) :
    (extremePoints ℝ (G : Set E)).ncard = 4 ∧ (extremePoints ℝ (G' : Set E)).ncard = 4 ∧
      extremePoints ℝ (G : Set E) ∪ extremePoints ℝ (G' : Set E) = extremePoints ℝ X := by
  have hfin := hX.extremePoints_finite
  have hsub : ∀ K : Face X, extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ X := fun K x hx ↦
    ((Set.ext_iff.1 K.isFaceOf.extremePoints_eq x).1 hx).2
  have hge : ∀ K : Face X, K.rank = 4 → 4 ≤ (extremePoints ℝ (K : Set E)).ncard := fun K hK ↦ by
    have hne := Face.nonempty_of_rank_eq_add_one K (k := 3) hK
    have h1 : finrank ℝ (vectorSpan ℝ (K : Set E)) + 1 ≤ (extremePoints ℝ (K : Set E)).ncard :=
      (K.isFaceOf.polytopeSet hX).finrank_vectorSpan_add_one_le_ncard hne
    have h2 := Face.rank_eq_finrank_vectorSpan_add_one K hne
    omega
  have hdisj : Disjoint (extremePoints ℝ (G : Set E)) (extremePoints ℝ (G' : Set E)) :=
    hGG'.mono extremePoints_subset extremePoints_subset
  have hu := Set.ncard_union_eq hdisj (hfin.subset (hsub G)) (hfin.subset (hsub G'))
  have hle : (extremePoints ℝ (G : Set E) ∪ extremePoints ℝ (G' : Set E)).ncard ≤ 8 :=
    hn8 ▸ Set.ncard_le_ncard (Set.union_subset (hsub G) (hsub G')) hfin
  have h1 := hge G hG
  have h2 := hge G' hG'
  exact ⟨by omega, by omega, Set.eq_of_subset_of_ncard_le
    (Set.union_subset (hsub G) (hsub G')) (by omega) hfin⟩

/-- **Part (b)**: in a polytope `X` with eight vertices, a face `G` of rank `4` is
disjoint from at most one face of rank `4`: by (a), `V(G') = V(X) \ V(G) = V(G'')`, and a polytope
is the convex hull of its vertices (`PolytopeSet.eq_of_extremePoints_eq`). -/
theorem PolytopeSet.eq_of_disjoint_of_disjoint (hX : PolytopeSet X)
    (hn8 : (extremePoints ℝ X).ncard = 8) {G G' G'' : Face X} (hG : G.rank = 4)
    (hG' : G'.rank = 4) (hG'' : G''.rank = 4) (h' : Disjoint (G : Set E) (G' : Set E))
    (h'' : Disjoint (G : Set E) (G'' : Set E)) : G' = G'' := by
  have hV : ∀ K : Face X, K.rank = 4 → Disjoint (G : Set E) (K : Set E) →
      extremePoints ℝ (K : Set E) = extremePoints ℝ X \ extremePoints ℝ (G : Set E) := by
    intro K hK hd
    rw [← (hX.ncard_extremePoints_eq_four_of_disjoint hn8 hG hK hd).2.2, union_sdiff_left,
      (hd.mono extremePoints_subset extremePoints_subset).symm.sdiff_eq_left]
  exact SetLike.coe_injective ((G'.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
    (G''.isFaceOf.polytopeSet hX) ((hV G' hG' h').trans (hV G'' hG'' h'').symm))

/-! ### The bipyramid apices lemma (b) -/

/-- **Part (b)**: let `G` be a face of rank `4` of a polytope `X`, with five
vertices and nine edges, and `{x, y}` a nonedge of `X` between vertices of `G`. A vertex `w` of
`G` has degree `3` in `G` iff `w ∈ {x, y}`. Every vertex has degree `3` or `4`
(`five_vertex_counts`); degree `4` means adjacency to all other vertices
(`natCard_edges_mem_add_one_eq_iff`), and `{x, y}` is the only nonedge
(`exists_apexPair_of_bipyramid`, `isEdge_face_iff`). -/
theorem PolytopeSet.natCard_edges_mem_eq_three_iff_of_not_isEdge (hX : PolytopeSet X)
    {G : Face X} (hG : G.rank = 4) (h5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) {x y w : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y)
    (hn : ¬ IsEdge X x y) (hw : w ∈ extremePoints ℝ (G : Set E)) :
    Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3 ↔ w = x ∨ w = y := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G hG
  have hdeg := (five_vertex_counts hGp h3 h5).2.1 w hw
  have h4 := hGp.natCard_edges_mem_add_one_eq_iff hw
  rw [h5] at h4
  obtain ⟨a, ha, b, hb, hab, hnab, huniq⟩ := hX.exists_apexPair_of_bipyramid h5 h9
  have hedge : ∀ {u v : E}, u ∈ extremePoints ℝ (G : Set E) → v ∈ extremePoints ℝ (G : Set E) →
      (IsEdge (G : Set E) u v ↔ IsEdge X u v) := fun hu hv ↦
    isEdge_face_iff G (extremePoints_subset hu) (extremePoints_subset hv)
  -- the given nonedge is the apex pair `{a, b}`
  have hxy' := huniq x hx y hy hxy hn
  constructor
  · intro h3w
    by_contra hwxy
    push Not at hwxy
    have hall : ∀ v ∈ extremePoints ℝ (G : Set E), v ≠ w → IsEdge (G : Set E) w v := by
      intro v hv hvw
      refine (hedge hw hv).2 ?_
      by_contra hnwv
      rcases huniq w hw v hv hvw.symm hnwv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    have := h4.2 hall
    omega
  · intro hwxy
    have hnot : ¬ ∀ v ∈ extremePoints ℝ (G : Set E), v ≠ w → IsEdge (G : Set E) w v := by
      intro hall
      rcases hwxy with rfl | rfl
      · exact hn ((hedge hw hy).1 (hall y hy hxy.symm))
      · exact hn ((hedge hx hw).1 (hall x hx hxy).symm)
    rcases hdeg with h | h
    · exact h
    · exact absurd (h4.1 (by omega)) hnot

/-- **Part (b)**: in a face `G` of rank `4` with five vertices and nine edges,
the vertices of degree `3` (the apices) are exactly the ends of a nonedge `{x, y}` of `X` between
vertices of `G`. -/
theorem PolytopeSet.apices_eq_pair_of_not_isEdge (hX : PolytopeSet X) {G : Face X}
    (hG : G.rank = 4) (h5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (h9 : Nat.card {K : Face (G : Set E) // K.rank = 2} = 9) {x y : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E)) (hxy : x ≠ y)
    (hn : ¬ IsEdge X x y) :
    {w ∈ extremePoints ℝ (G : Set E) |
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} = {x, y} := by
  ext w
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hw, h⟩
    exact (hX.natCard_edges_mem_eq_three_iff_of_not_isEdge hG h5 h9 hx hy hxy hn hw).1 h
  · rintro (rfl | rfl)
    · exact ⟨hx, (hX.natCard_edges_mem_eq_three_iff_of_not_isEdge hG h5 h9 hx hy hxy hn hx).2
        (Or.inl rfl)⟩
    · exact ⟨hy, (hX.natCard_edges_mem_eq_three_iff_of_not_isEdge hG h5 h9 hx hy hxy hn hy).2
        (Or.inr rfl)⟩

end KalaiD5
