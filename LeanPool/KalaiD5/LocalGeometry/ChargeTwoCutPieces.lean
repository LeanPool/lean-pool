/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ChargeTwoCut

/-!
# The charge-two cut: the two simple pieces and their common facet

Let `X` be a four-polytope with `(u, z) = (2, 6)`, `N` its set of nonsimple vertices (written
inline), and `g`, `δ` with `g = δ` on `N` and `g` not constant on `X`. Write
`X₁ = X ∩ {δ ≤ g}`; the statements for `X₂ = X ∩ {g ≤ δ}` are those at `(-g, -δ)`.
* (c) `polytopeSet_cut_of_flagDefect_eq_six`, `finrank_cut_of_flagDefect_eq_six`,
  `extremePoints_cut_of_flagDefect_eq_six`: `X₁` is a four-polytope with `V(X₁) = V(X) ∩ {δ ≤ g}`.
  The section `X ∩ {g = δ} = conv N` has no new vertices, so the halfspace lemmas apply.
* (d) `charge_cut_of_flagDefect_eq_six`, `flagDefect_cut_of_flagDefect_eq_six`: every vertex `w` of
  `X₁` lies in exactly four edges of `X₁`, so `u(X₁) = 0`, all labels of `X₁` are `(0, 0)` and
  `z(X₁) = 0`. The edges of `X₁` at `w` are the traces of the edges of `X` at `w` above `{g = δ}`
  and the edges of `conv N` at `w` (`natCard_rank_mem_inter_halfSpace`). If `δ < g w`, `w` is a
  simple vertex of `X`; if `g w = δ`, then `w ∈ N` has five neighbours in `X`: the three points of
  `N \ {w}` and at least one below `{g = δ}` (`exists_isEdge_lt` for `-g`), so at most one above,
  while `conv N` has at most three edges at `w`. The lower bound four is
  `finrank_le_natCard_edges_mem`.
* (e) `exists_facet_cut_eq_convexHull`, `inter_cut_of_flagDefect_eq_six`: `conv N = X ∩ {g = δ}` is
  a face of rank `4` (a facet) of `X₁`, and `X₁ ∩ X₂ = conv N`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

namespace PolytopeSet

/-! ### (c): no new vertices -/

/-- The section `X ∩ {g = δ}` has no new vertices, the hypothesis of the halfspace lemmas: both
sides are `conv N` by (b). -/
private theorem inter_hyperplane_eq_convexHull_extremePoints (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ}) := by
  rw [extremePoints_inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX,
    inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]

/-- **Part (c)**: at `(u, z) = (2, 6)`, the piece `X ∩ {δ ≤ g}` cut by a hyperplane
through the nonsimple vertices is a polytope. -/
theorem polytopeSet_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : PolytopeSet (X ∩ {x | δ ≤ g x}) :=
  hX.polytopeSet_inter_halfSpace (inter_hyperplane_eq_convexHull_extremePoints hX h4 hu hz hgN hgX)

/-- **Part (c)**: at `(u, z) = (2, 6)`, the piece `X ∩ {δ ≤ g}` has dimension `4`:
it has the affine span of `X`, since `X` has a vertex strictly above `{g = δ}`. -/
theorem finrank_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : finrank ℝ (vectorSpan ℝ (X ∩ {x | δ ≤ g x})) = 4 := by
  obtain ⟨w, hw, hgw⟩ := exists_extremePoints_lt_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  rw [← direction_affineSpan,
    affineSpan_inter_halfSpace hX.convex ⟨w, extremePoints_subset hw, hgw⟩, direction_affineSpan,
    h4]

/-- **Part (c)**: at `(u, z) = (2, 6)`, the vertices of the piece `X ∩ {δ ≤ g}` are
the vertices of `X` in `{δ ≤ g}`: there are no new vertices. -/
theorem extremePoints_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    extremePoints ℝ (X ∩ {x | δ ≤ g x}) = extremePoints ℝ X ∩ {x | δ ≤ g x} :=
  hX.extremePoints_inter_halfSpace
    (inter_hyperplane_eq_convexHull_extremePoints hX h4 hu hz hgN hgX)

/-! ### (d): the pieces are simple -/

/-- A face of rank `2` of a polytope through a vertex `w` is a segment `[w, y]` with
`IsEdge X w y`. -/
private theorem exists_isEdge_of_rank_eq_two (hX : PolytopeSet X) {w : E}
    (hw : w ∈ extremePoints ℝ X) (K : Face X) (hK : K.rank = 2) (hwK : w ∈ (K : Set E)) :
    ∃ y, IsEdge X w y ∧ (K : Set E) = segment ℝ w y := by
  obtain ⟨a, -, b, -, -, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
  have hw' : w ∈ extremePoints ℝ (K : Set E) := by
    have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [h]
    exact ⟨hwK, hw⟩
  rw [hG, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw'
  rcases hw' with rfl | rfl
  · exact ⟨b, ⟨K, hK, hG⟩, hG⟩
  · exact ⟨a, ⟨K, hK, hG.trans (segment_symm ℝ a w)⟩, hG.trans (segment_symm ℝ a w)⟩

/-- At a nonsimple vertex `w`, at most one neighbour of `w` in `X` lies strictly above `{g = δ}`:
`w` has five neighbours, three of them in `N \ {w}` (on the hyperplane) and one strictly below
(`exists_isEdge_lt` for `-g`, towards a vertex below). -/
private theorem ncard_isEdge_lt_le_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E}
    (hw : w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) :
    {y | IsEdge X w y ∧ δ < g y}.ncard ≤ 1 := by
  set N := {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} with hNdef
  obtain ⟨hα, -, hEw⟩ := label_of_mem_nonsimple hX h4 hu hz hw
  have hgw : g w = δ := hgN w hw
  -- the five neighbours
  have hdeg : {y | IsEdge X w y}.ncard = 5 := by
    have h := hX.natCard_edges_mem_eq_ncard_isEdge hw.1
    rw [degreeExcess] at hα
    omega
  have hfin : {y | IsEdge X w y}.Finite :=
    hX.extremePoints_finite.subset fun y hy ↦ hy.mem_extremePoints_right
  -- a neighbour strictly below
  have hgN' : ∀ v ∈ N, (-g) v = -δ := fun v hv ↦ by simp [hgN v hv]
  have hgX' : ∃ x ∈ X, (-g) x ≠ -δ := by
    obtain ⟨x, hx, hgx⟩ := hgX
    exact ⟨x, hx, by simpa using hgx⟩
  obtain ⟨v, hv, hgv⟩ := exists_extremePoints_lt_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  obtain ⟨y₀, hy₀, hgy₀⟩ := exists_isEdge_lt hX hw.1 (-g) hv
    (by rw [LinearMap.neg_apply, hgw]; exact hgv)
  simp only [LinearMap.neg_apply, neg_lt_neg_iff, hgw] at hgy₀
  -- the three kinds of neighbours are disjoint
  have hN3 : (N \ {w}).ncard = 3 := by
    rw [Set.ncard_sdiff_singleton_of_mem hw, ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
  have hNsub : N \ {w} ⊆ {y | IsEdge X w y} := fun y hy ↦ by
    rw [← hEw] at hy
    exact hy.1
  have hdisj : Disjoint (N \ {w}) {y | IsEdge X w y ∧ δ < g y} :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy'.2.ne' (hgN y hy.1)
  have hy₀n : y₀ ∉ N \ {w} ∪ {y | IsEdge X w y ∧ δ < g y} := by
    rintro (hy | hy)
    · exact hgy₀.ne (hgN y₀ hy.1)
    · exact absurd hy.2 (not_lt.2 hgy₀.le)
  have hsub : insert y₀ (N \ {w} ∪ {y | IsEdge X w y ∧ δ < g y}) ⊆ {y | IsEdge X w y} :=
    insert_subset hy₀ (union_subset hNsub fun y hy ↦ hy.1)
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_insert_of_notMem hy₀n ((hfin.subset hNsub).union (hfin.subset fun y hy ↦ hy.1)),
    Set.ncard_union_eq hdisj (hfin.subset hNsub) (hfin.subset fun y hy ↦ hy.1), hN3, hdeg] at hle
  omega

/-- The edges through a vertex `w` with `g w = δ` lying above `{g = δ}` are at most as many as the
neighbours of `w` strictly above: an edge `K ∋ w` above `{g = δ}` is `[w, y]` with `δ < g y`. -/
private theorem natCard_edges_mem_above_le (hX : PolytopeSet X) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hgw : g w = δ) :
    Nat.card {K : Face X // K.rank = 2 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ w ∈ (K : Set E)} ≤
      {y | IsEdge X w y ∧ δ < g y}.ncard := by
  rw [← Nat.card_coe_set_eq]
  have finiteNeighbours : {y | IsEdge X w y ∧ δ < g y}.Finite :=
    hX.extremePoints_finite.subset fun _ hy ↦ hy.1.mem_extremePoints_right
  have : Finite {y | IsEdge X w y ∧ δ < g y} := finiteNeighbours.to_subtype
  refine Nat.card_le_card_of_surjective (fun y ↦ ⟨⟨segment ℝ w y,
    (isEdge_iff_isFaceOf_segment.1 y.property.1).2⟩,
    (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 y.property.1).1,
    ⟨y, right_mem_segment ℝ w y, y.property.2⟩, left_mem_segment ℝ w y⟩) ?_
  rintro ⟨K, hK, ⟨z, hzK, hgz⟩, hwK⟩
  obtain ⟨y, hy, hKy⟩ := exists_isEdge_of_rank_eq_two hX hw K hK hwK
  refine ⟨⟨y, hy, ?_⟩, Subtype.ext (SetLike.coe_injective hKy.symm)⟩
  by_contra hle
  push Not at hle
  rw [hKy] at hzK
  have h : g z ≤ δ :=
    (convex_halfSpace_le g.isLinear δ).segment_subset (show g w ≤ δ from hgw.le) hle hzK
  exact absurd h (not_le.2 hgz)

/-- (d) of the charge two cut theorem, the edge count: every vertex `w` of the piece `X ∩ {δ ≤ g}`
lies
in exactly four of its edges. The edges at `w` are the edges of `X` at `w` above `{g = δ}` and the
edges of the section `conv N` at `w`: at most four and none if `δ < g w` (`w` is simple in `X`), at
most one and at most three if `g w = δ`; and there are at least four since the piece has
dimension `4`. -/
private theorem natCard_edges_mem_cut (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E} (hw : w ∈ extremePoints ℝ (X ∩ {x | δ ≤ g x})) :
    Nat.card {K : Face (X ∩ {x | δ ≤ g x}) // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 := by
  set N := {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} with hNdef
  have h0 := inter_hyperplane_eq_convexHull_extremePoints hX h4 hu hz hgN hgX
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hge := hX1.finrank_le_natCard_edges_mem hw
  rw [finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX] at hge
  refine le_antisymm ?_ hge
  rw [extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX] at hw
  obtain ⟨hwX, hgw⟩ := hw
  have := hX.finite_face
  rw [hX.natCard_rank_mem_inter_halfSpace h0 hgw 2]
  have hA : Nat.card {K : Face X // K.rank = 2 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧
      w ∈ (K : Set E)} ≤ Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} :=
    Nat.card_le_card_of_injective (fun K ↦ ⟨K.val, K.property.1, K.property.2.2⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  rcases (show δ ≤ g w from hgw).lt_or_eq with hlt | heq
  · -- `w` is above the hyperplane: a simple vertex of `X`, and in no face of the section
    have hB : Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = 2 ∧ w ∈ (Q : Set E)} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun Q ↦ hlt.ne' (Q.val.isFaceOf.isExtreme.subset Q.property.2).2⟩
    have hα : degreeExcess X w = 0 := by
      by_contra h
      exact hlt.ne' (hgN w ⟨hwX, h⟩)
    rw [degreeExcess] at hα
    omega
  · -- `w` is a nonsimple vertex
    have hwN : w ∈ N :=
      (extremePoints_inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX).subset
        ⟨hwX, heq.symm⟩
    have hA1 := (natCard_edges_mem_above_le hX hwX heq.symm).trans
      (ncard_isEdge_lt_le_one hX h4 hu hz hgN hgX hwN)
    -- the section `conv N` has at most three edges at `w`
    have hY : PolytopeSet (X ∩ {x | g x = δ}) :=
      (isFaceOf_inter_hyperplane_inter_halfSpace hX.convex).polytopeSet hX1
    have hVY : extremePoints ℝ (X ∩ {x | g x = δ}) ⊆ N := by
      rw [inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
      exact extremePoints_convexHull_subset
    have hwY : w ∈ extremePoints ℝ (X ∩ {x | g x = δ}) :=
      inter_extremePoints_subset_extremePoints_of_subset inter_subset_left
        ⟨⟨extremePoints_subset hwX, heq.symm⟩, hwX⟩
    have hNfin : N.Finite := hX.extremePoints_finite.subset fun v hv ↦ hv.1
    have hB : Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = 2 ∧ w ∈ (Q : Set E)} ≤ 3 := by
      rw [hY.natCard_edges_mem_eq_ncard_isEdge hwY]
      calc {y | IsEdge (X ∩ {x | g x = δ}) w y}.ncard ≤ (N \ {w}).ncard :=
            Set.ncard_le_ncard (fun y hy ↦ ⟨hVY hy.mem_extremePoints_right,
              fun h ↦ (isEdge_iff_isFaceOf_segment.1 hy).1 (mem_singleton_iff.1 h).symm⟩)
              (hNfin.subset sdiff_subset)
        _ = 3 := by
            rw [Set.ncard_sdiff_singleton_of_mem hwN,
              ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
    omega

/-- **Part (d)**: at `(u, z) = (2, 6)`, the piece `X ∩ {δ ≤ g}` cut by a hyperplane
through the nonsimple vertices has charge `0`: each of its vertices lies in exactly four edges, so
`2 f_1 = 4 f_0`. -/
theorem charge_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : charge (X ∩ {x | δ ≤ g x}) = 0 := by
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h := hX1.two_mul_natCard_eq_iff.2 fun v hv ↦ by
    rw [h41]
    exact natCard_edges_mem_cut hX h4 hu hz hgN hgX hv
  rw [h41] at h
  rw [charge]
  omega

/-- **Part (d)**: at `(u, z) = (2, 6)`, the piece `X ∩ {δ ≤ g}` cut by a hyperplane
through the nonsimple vertices has flag defect `0`: every vertex has degree excess `0`, hence facet
excess `0`, and `u + z = ∑ β_w = 0`. -/
theorem flagDefect_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : flagDefect (X ∩ {x | δ ≤ g x}) = 0 := by
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hzero : ∀ v ∈ hX1.extremePoints_finite.toFinset,
      facetExcess (X ∩ {x | δ ≤ g x}) v = 0 := fun v hv ↦ by
    have hv' := hX1.extremePoints_finite.mem_toFinset.1 hv
    refine hX1.facetExcess_eq_zero_of_degreeExcess_eq_zero h41 hv' ?_
    rw [degreeExcess, natCard_edges_mem_cut hX h4 hu hz hgN hgX hv']
    norm_num
  have hsum := hX1.sum_facetExcess h41
  rw [Finset.sum_eq_zero hzero, charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX] at hsum
  omega

/-! ### (e): the common facet -/

/-- **Part (e)**: at `(u, z) = (2, 6)`, the tetrahedron `conv N` of nonsimple
vertices is a face of rank `4` (a facet) of the piece `X ∩ {δ ≤ g}`: it is the section
`X ∩ {g = δ}`, a face of the piece, and `aff N` has dimension `3`. -/
theorem exists_facet_cut_eq_convexHull (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    ∃ K : Face (X ∩ {x | δ ≤ g x}), K.rank = 4 ∧
      (K : Set E) = convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  set N := {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} with hNdef
  set K : Face (X ∩ {x | δ ≤ g x}) :=
    ⟨X ∩ {x | g x = δ}, isFaceOf_inter_hyperplane_inter_halfSpace hX.convex⟩ with hKdef
  have hK : (K : Set E) = convexHull ℝ N :=
    inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hne : (K : Set E).Nonempty := by
    obtain ⟨p, hp⟩ : N.Nonempty := Set.nonempty_of_ncard_ne_zero (by
      rw [ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
      norm_num)
    exact hK ▸ ⟨p, subset_convexHull ℝ N hp⟩
  refine ⟨K, ?_, hK⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one K hne, hK, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan, finrank_vectorSpan_nonsimple hX h4 hu hz]

/-- **Part (e)**: at `(u, z) = (2, 6)`, the two pieces `X ∩ {δ ≤ g}` and
`X ∩ {g ≤ δ}` cut by a hyperplane through the nonsimple vertices meet in the tetrahedron
`conv N`. -/
theorem inter_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    (X ∩ {x | δ ≤ g x}) ∩ (X ∩ {x | g x ≤ δ}) =
      convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  rw [← inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
  ext x
  constructor
  · rintro ⟨⟨hx, h1⟩, -, h2⟩
    exact ⟨hx, le_antisymm h2 h1⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, (show g x = δ from h).ge⟩, hx, (show g x = δ from h).le⟩

end PolytopeSet

end KalaiD5
