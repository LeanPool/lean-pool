/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# The cover moment of a four-polytope: pairs of facets and the facets at a vertex

For a four-polytope `X` (`hX : PolytopeSet X`, `h4 : finrank ℝ (vectorSpan ℝ X) = 4`), whose
facets are its faces of rank `4`, and `V(S) = extremePoints ℝ S`:
* `coverFacetPairs X`: the number of ordered pairs of facets that cover `V(X)`, that is `2 N`.
* (a) `five_le_ncard_extremePoints_union`, `ncard_extremePoints_union_eq_five_iff`: two distinct
  facets `R ≠ S` have `|V(R) ∪ V(S)| ≥ 5`, with equality iff both are tetrahedra and `R ∩ S` is a
  `2`-face. `V(S) ⊄ V(R)` since `S = conv V(S)` and faces of equal rank are equal; for the equality
  case `V(R ∩ S) = V(R) ∩ V(S)` has three vertices, and a proper face of `R` with three vertices
  is a `2`-face; conversely a `2`-face of a tetrahedron has three vertices.
* (b) `finsum_natCard_edges_mem_facets_sub_three`: `Q_w = ∑_{G ∋ w} (deg_G w - 3) = 2 α_w - β_w`,
  from (P1) `∑_{G ∋ w} deg_G w = 2 t(w)` and `t(w) = α_w + β_w + 6`.
  `natCard_facets_mem_eq_of_cap`: under (cap), `deg_G w ∈ {3, 4}`, so `k_w = 2 deg w - 4 - Q_w`
  with `Q_w` the number of facets `G ∋ w` with `deg_G w = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The ordered covering pairs of facets** `(R, S)` of `X`: pairs of faces of rank `4` such
that every vertex of `X` lies in `R` or in `S`. Like `disjointFacetPairs` it counts ordered pairs.
For a polytope of dimension `4` a single facet never covers `V(X)`, so this is `2 N`, where `N` is
the number of unordered pairs of distinct facets covering `V(X)`. -/
noncomputable def coverFacetPairs (X : Set E) : ℕ :=
  Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧
    ∀ w ∈ extremePoints ℝ X, w ∈ (p.1 : Set E) ∨ w ∈ (p.2 : Set E)}

namespace PolytopeSet

variable {w : E}

/-! ### (a) Pairs of facets -/

/-- A facet of a four-polytope has at least four vertices. -/
private theorem four_le_ncard_extremePoints (hX : PolytopeSet X) {R : Face X} (hR : R.rank = 4) :
    4 ≤ (extremePoints ℝ (R : Set E)).ncard := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h := hRp.finrank_vectorSpan_add_one_le_ncard
    (R.nonempty_of_rank_eq_add_one (k := 3) hR)
  rw [R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR] at h
  exact h

/-- For distinct faces `R ≠ S` of equal rank, `V(R) ∪ V(S)` is larger than `V(R)`: otherwise
`S = conv V(S) ⊆ conv V(R) = R`, and the ranks force `S = R`. -/
private theorem ncard_extremePoints_lt_union (hX : PolytopeSet X) {R S : Face X}
    (hRS' : R.rank = S.rank) (hRS : R ≠ S) :
    (extremePoints ℝ (R : Set E)).ncard <
      (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (S : Set E)).ncard := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hSp : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet hX
  refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h ↦ hRS ?_⟩)
    (hRp.extremePoints_finite.union hSp.extremePoints_finite)
  have hsub : extremePoints ℝ (S : Set E) ⊆ extremePoints ℝ (R : Set E) := by
    rw [h]; exact subset_union_right
  have hSR : S ≤ R := by
    change (S : Set E) ⊆ R
    rw [← hSp.convexHull_extremePoints, ← hRp.convexHull_extremePoints]
    exact convexHull_mono hsub
  by_contra hne
  have := Face.rank_strictMono hX (lt_of_le_of_ne hSR (Ne.symm hne))
  omega

/-- **Part (a)**, the bound: two distinct facets `R ≠ S` of a four-polytope
have at least five vertices together. -/
theorem five_le_ncard_extremePoints_union (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R S : Face X} (hR : R.rank = 4) (hS : S.rank = 4)
    (hRS : R ≠ S) :
    5 ≤ (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (S : Set E)).ncard := by
  have h1 := four_le_ncard_extremePoints hX hR
  have h2 := ncard_extremePoints_lt_union hX (hR.trans hS.symm) hRS
  omega

/-- **Part (a)**, the equality case: two distinct facets `R ≠ S` of a
four-polytope have exactly five vertices together iff both are tetrahedra and `R ∩ S` is a
`2`-face (a face of rank `3`). -/
theorem ncard_extremePoints_union_eq_five_iff (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R S : Face X} (hR : R.rank = 4) (hS : S.rank = 4)
    (hRS : R ≠ S) :
    (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (S : Set E)).ncard = 5 ↔
      (extremePoints ℝ (R : Set E)).ncard = 4 ∧ (extremePoints ℝ (S : Set E)).ncard = 4 ∧
        ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (R : Set E) ∩ (S : Set E) := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hSp : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet hX
  have hcard := ncard_union_add_ncard_inter (extremePoints ℝ (R : Set E))
    (extremePoints ℝ (S : Set E)) hRp.extremePoints_finite hSp.extremePoints_finite
  have hV : extremePoints ℝ ((R : Set E) ∩ S) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E) :=
    R.isFaceOf.extremePoints_inter S.isFaceOf
  refine ⟨fun h ↦ ?_, fun ⟨hR4, hS4, K, hK, hKRS⟩ ↦ ?_⟩
  · have h1 := four_le_ncard_extremePoints hX hR
    have h2 := four_le_ncard_extremePoints hX hS
    have h3 := ncard_extremePoints_lt_union hX (hR.trans hS.symm) hRS
    have h4' := ncard_extremePoints_lt_union hX (hS.trans hR.symm) hRS.symm
    rw [union_comm] at h4'
    refine ⟨by omega, by omega, ⟨R ∩ S, R.isFaceOf.inter S.isFaceOf⟩, ?_, rfl⟩
    set K : Face X := ⟨R ∩ S, R.isFaceOf.inter S.isFaceOf⟩
    have hK3 : (extremePoints ℝ (K : Set E)).ncard = 3 := by
      change (extremePoints ℝ ((R : Set E) ∩ S)).ncard = 3
      rw [hV]; omega
    -- `K` is a proper face of `R`, with three vertices
    have hKR : K < R := lt_of_le_of_ne inter_subset_left fun e ↦ by
      rw [e] at hK3; omega
    have hlt := Face.rank_strictMono hX hKR
    by_contra hne
    have := Face.ncard_extremePoints_le_two hX K (by omega)
    omega
  · -- `K` is a `2`-face of the tetrahedron `R`, so it has three vertices
    have hfin : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
      R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
    let K' : Face (R : Set E) :=
      ⟨K, K.isFaceOf.of_subset R.isFaceOf (show (K : Set E) ⊆ R by rw [hKRS]; exact
        inter_subset_left)⟩
    have hK' := hRp.ncard_extremePoints_face_eq_rank (by rw [hR4, hfin]) K'
    change (extremePoints ℝ (K : Set E)).ncard = K.rank at hK'
    rw [hKRS, hV, hK] at hK'
    omega

/-! ### (b) Facets at a vertex -/

/-- **Part (b)**: at a vertex `w` of a four-polytope,
`Q_w = ∑_{G ∋ w} (deg_G w - 3) = 2 α_w - β_w`, the sum over the facets `G` containing `w`. -/
theorem finsum_natCard_edges_mem_facets_sub_three (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    ∑ᶠ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
        ((Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} : ℤ) - 3) =
      2 * degreeExcess X w - facetExcess X w := by
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)}
  have hP1 := hX.finsum_natCard_edges_mem_facets h4 hw
  have h2 := hX.natCard_twoFaces_mem_eq h4 hw
  rw [finsum_eq_sum_of_fintype] at hP1 ⊢
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hP1, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  unfold degreeExcess facetExcess at *
  rw [nsmul_eq_mul]
  push_cast
  linarith

/-- **Part (b)** under (cap): if every facet of the four-polytope `X` has at
most five vertices, then every facet `G ∋ w` has `deg_G w ∈ {3, 4}`, and the number `k_w` of facets
through the vertex `w` is `2 deg w - 4 - Q_w`, with `Q_w` the number of facets `G ∋ w` with
`deg_G w = 4`. -/
theorem natCard_facets_mem_eq_of_cap (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5)
    (hw : w ∈ extremePoints ℝ X) :
    (Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} : ℤ) =
      2 * Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} - 4 -
        Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)}
  have hb := hX.finsum_natCard_edges_mem_facets_sub_three h4 hw
  -- each summand is the indicator of `deg_G w = 4`
  have hterm : ∀ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
      ((Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} : ℤ) - 3) =
        if Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 then 1
        else 0 := fun G ↦ by
    have hGp : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have hwG : w ∈ extremePoints ℝ (G.val : Set E) := by
      have h : extremePoints ℝ (G.val : Set E) = (G.val : Set E) ∩ extremePoints ℝ X :=
        G.val.isFaceOf.extremePoints_eq
      rw [h]; exact ⟨G.property.2, hw⟩
    have hlo := hGp.finrank_le_natCard_edges_mem hwG
    rw [G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) G.property.1] at hlo
    have hhi := hGp.natCard_edges_mem_add_one_le hwG
    have := hcap G.val G.property.1
    split_ifs with h <;> omega
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun G _ ↦ hterm G] at hb
  have hQ : (∑ G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)},
      (if Nat.card {K : Face (G.val : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 then 1 else 0 :
        ℤ)) = Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4} := by
    rw [Finset.sum_boole, ← Finset.card_subtype, Finset.subtype_univ, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    congr 1
    exact Nat.card_congr
      { toFun := fun G ↦ ⟨G.val.val, G.val.property.1, G.val.property.2, G.property⟩
        invFun := fun G ↦ ⟨⟨G.val, G.property.1, G.property.2.1⟩, G.property.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hQ] at hb
  unfold degreeExcess facetExcess at hb
  linarith

end PolytopeSet

end KalaiD5
