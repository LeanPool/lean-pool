/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FigureEdge
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.PolygonEdges

/-!
# Edge defects and five-vertex three-polytopes

Write `deg w = Nat.card {G : Face X // G.rank = 2 ∧ w ∈ G}` and, for an edge `[v, w]` of a
four-polytope `X`, `φ(e) = Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ v w ⊆ G}` for the
number of facets through `e` and `α_w = deg w - 4`, `δ_e = φ(e) - 3` (in `ℤ`).
* `PolytopeSet.three_le_natCard_facets_supset_edge` and `natCard_facets_supset_edge_eq` (clause
(a)):
  `φ(e) ≥ 3`, and `φ(e)` is the number of `2`-faces through `e`. The interval `[e, X]` is a polygon
  (`PolytopeSet.exists_orderIso_Icc`) with as many edges as vertices (`natCard_polygon_edges`).
* `PolytopeSet.natCard_facets_supset_edge_add_one_le` (clause (b)): `φ(e) + 1 ≤ deg v`, from (a)
  and `natCard_twoFaces_supset_edge_add_one_le`; hence `0 ≤ δ_e ≤ min (α_v, α_w)`.
* `PolytopeSet.flagDefect_eq_finsum_edges` (clause (c)): `z = ∑_e δ_e`, from
  `natCard_flag_one_three_eq_of_finrank_eq_four` and the fibre count of the flags `(e, G)` over `e`.
* `PolytopeSet.finsum_degree_sub_four_eq_two_mul_charge` (clause (d)): `∑_w α_w = 2 u`.
* `PolytopeSet.flagDefect_le_one_of_charge_eq_one` (clause (e)): at `u = 1`, `z ≤ 1`. The excesses
  `α_w ≥ 0` sum to `2`; an edge with `δ_e > 0` has two distinct endpoints with `α ≥ 1`, so it is
  the only such edge and `δ_e ≤ 1`.
* `PolytopeSet.five_vertex_counts`: a three-polytope with five vertices
  has `(f_1, f_2) ∈ {(8, 5), (9, 6)}`, all degrees in `{3, 4}`, and `2 f_1 - 15` vertices of degree
  `4`; written without subtraction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### The figure of an edge -/

/-- **The edge figure as an interval**: for an edge `[v, w]` of a
polytope `X` of dimension `d + 2` there is a polytope `Y` of dimension `d` whose faces of rank `k`
correspond to the faces of `X` of rank `k + 2` containing `[v, w]`. -/
theorem exists_edgeFigure_card (hX : PolytopeSet X) {v w : E} (hvw : IsEdge X v w) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d + 2) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = d ∧
      ∀ k : ℕ, Nat.card {K : Face X // K.rank = k + 2 ∧ segment ℝ v w ⊆ (K : Set E)} =
        Nat.card {H : Face Y // H.rank = k} := by
  obtain ⟨hne, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hvw
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let e : Face X := ⟨segment ℝ v w, hseg⟩
  have het : e ≤ top := hseg.isExtreme.subset
  have hert : e.rank = 2 := (Face.rank_eq_two_iff_of_coe_eq_segment e rfl).2 hne
  have htop : top.rank = d + 3 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one top
      ⟨v, hseg.isExtreme.subset (left_mem_segment ℝ v w)⟩
    change top.rank = finrank ℝ (vectorSpan ℝ X) + 1 at this
    omega
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc het
  have hrk := hΨ ⟨top, het, le_rfl⟩
  set Ytop : Face Y := Ψ ⟨top, het, le_rfl⟩
  have hYtop : Ytop.rank = d + 1 := by
    change Ytop.rank + e.rank = top.rank at hrk
    omega
  have hYne : (Ytop : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, het, le_rfl⟩ := (Ψ.symm topY).property.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  refine ⟨Y, hY, by omega, fun k ↦ ?_⟩
  let e₁ : {K : Face X // K.rank = k + 2 ∧ segment ℝ v w ⊆ (K : Set E)} ≃
      {H : Set.Icc e top // H.val.rank = k + 2} :=
    { toFun := fun K ↦ ⟨⟨K.val, K.property.2, K.val.isFaceOf.isExtreme.subset⟩, K.property.1⟩
      invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Nat.card_congr (e₁.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ ?_))
  have := hΨ H
  change (Ψ H).rank + e.rank = H.val.rank at this
  change H.val.rank = k + 2 ↔ (Ψ H).rank = k
  omega

/-! ### (a), (b) -/

/-- **Part (a)**, first part: an edge of a four-polytope lies in at least three
facets. -/
theorem three_le_natCard_facets_supset_edge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {v w : E} (hvw : IsEdge X v w) :
    3 ≤ Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ v w ⊆ (G : Set E)} := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hX.exists_edgeFigure_card hvw (d := 2) h4
  rw [hcard 2, hY.natCard_polygon_edges hdY]
  have hYne : Y.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [h0, vectorSpan_empty, finrank_bot] at hdY
    omega
  have := hY.finrank_vectorSpan_add_one_le_ncard hYne
  omega

/-- **Part (a)**, second part: the number of facets of a four-polytope through an edge
equals the number of `2`-faces through it. -/
theorem natCard_facets_supset_edge_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {v w : E} (hvw : IsEdge X v w) :
    Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ v w ⊆ (G : Set E)} =
      Nat.card {G : Face X // G.rank = 3 ∧ segment ℝ v w ⊆ (G : Set E)} := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hX.exists_edgeFigure_card hvw (d := 2) h4
  rw [hcard 2, hcard 1, hY.natCard_polygon_edges hdY, hY.natCard_rank_eq_one]

/-- **Part (b)**: an edge `[v, w]` of a four-polytope lies in at most `deg v - 1`
facets (stated without subtraction). -/
theorem natCard_facets_supset_edge_add_one_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {v w : E} (hvw : IsEdge X v w) :
    Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ v w ⊆ (G : Set E)} + 1 ≤
      Nat.card {G : Face X // G.rank = 2 ∧ v ∈ (G : Set E)} := by
  rw [hX.natCard_facets_supset_edge_eq h4 hvw]
  exact hX.natCard_twoFaces_supset_edge_add_one_le hvw

/-! ### (c) The flag defect as a sum over edges -/

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of a map. -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- The flags `K ≤ G` of ranks `(2, 4)`, grouped by the edge `K`. -/
private theorem natCard_flag_two_four_eq_finsum (hX : PolytopeSet X) :
    (Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ᶠ K : {K : Face X // K.rank = 2}, (Nat.card {G : Face X // G.rank = 4 ∧ K.val ≤ G} : ℤ) := by
  have := hX.finite_face
  let f : {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} →
      {K : Face X // K.rank = 2} := fun p ↦ ⟨p.val.1, p.property.1⟩
  rw [natCard_eq_finsum_fiber f, Nat.cast_finsum]
  refine finsum_congr fun K ↦ congrArg _ (Nat.card_congr ?_)
  exact
    { toFun := fun p ↦ ⟨p.val.val.2, p.val.property.2.1,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2⟩
      invFun := fun G ↦ ⟨⟨(K.val, G.val), K.property, G.property.1, G.property.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨K', G⟩, hp⟩, hK⟩ ↦ by subst hK; rfl
      right_inv := fun _ ↦ rfl }

/-- **Part (c)**: the flag defect of a four-polytope is the sum over its edges `K` of
the defects `δ_K = φ(K) - 3`, with `φ(K)` the number of facets through `K`. -/
theorem flagDefect_eq_finsum_edges (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    flagDefect X = ∑ᶠ K : {K : Face X // K.rank = 2},
      ((Nat.card {G : Face X // G.rank = 4 ∧ K.val ≤ G} : ℤ) - 3) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  have h13 := hX.natCard_flag_one_three_eq_of_finrank_eq_four h4
  have h1 : (Nat.card {K : Face X // K.rank = 1} : ℤ) = (extremePoints ℝ X).ncard := by
    exact_mod_cast hX.natCard_rank_eq_one
  rw [hX.natCard_flag_two_four_eq_finsum, finsum_eq_sum_of_fintype] at h13
  rw [flagDefect, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [h1] at h13
  linarith

/-! ### (d) The degree excesses sum to twice the charge -/

/-- **Part (d)**: `∑_w (deg w - 4) = 2 u`, over the vertices of a four-polytope. The
dimension hypothesis is not used by the identity itself; it fixes the intended reading. -/
theorem finsum_degree_sub_four_eq_two_mul_charge (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4) = 2 * charge X := by
  have hsum : ((∑ w ∈ hX.extremePoints_finite.toFinset,
      Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℕ) : ℤ) =
        2 * Nat.card {K : Face X // K.rank = 2} := by
    exact_mod_cast hX.sum_natCard_edges_mem
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum, hsum,
    ← Set.ncard_eq_toFinset_card _ hX.extremePoints_finite, charge]
  simp only [nsmul_eq_mul]
  ring

/-! ### (e) The flag defect at charge one -/

/-- The defect of an edge `K = [a, b]` is nonnegative and at most the excess of each endpoint:
`0 ≤ δ_K ≤ min (α_a, α_b)`. -/
private theorem edge_defect_bounds (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {K : Face X} (hK2 : K.rank = 2) {a b : E} (hK : (K : Set E) = segment ℝ a b) :
    3 ≤ Nat.card {G : Face X // G.rank = 4 ∧ K ≤ G} ∧
      Nat.card {G : Face X // G.rank = 4 ∧ K ≤ G} + 1 ≤
        Nat.card {G : Face X // G.rank = 2 ∧ a ∈ (G : Set E)} ∧
      Nat.card {G : Face X // G.rank = 4 ∧ K ≤ G} + 1 ≤
        Nat.card {G : Face X // G.rank = 2 ∧ b ∈ (G : Set E)} := by
  have hedge : IsEdge X a b := ⟨K, hK2, hK⟩
  have hn : Nat.card {G : Face X // G.rank = 4 ∧ K ≤ G} =
      Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ a b ⊆ (G : Set E)} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
      fun G ↦ and_congr_right fun _ ↦ by rw [← hK]; rfl)
  have h1 := hX.three_le_natCard_facets_supset_edge h4 hedge
  have h2 := hX.natCard_facets_supset_edge_add_one_le h4 hedge
  have h3 := hX.natCard_facets_supset_edge_add_one_le h4 hedge.symm
  rw [segment_symm] at h3
  rw [hn]
  exact ⟨h1, h2, h3⟩

/-- **Part (e)**: a four-polytope of charge `1` has flag defect at most `1`. -/
theorem flagDefect_le_one_of_charge_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1) : flagDefect X ≤ 1 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  set V := hX.extremePoints_finite.toFinset with hV
  -- the excesses `α_w = deg w - 4` are nonnegative and sum to `2`
  set α : E → ℤ := fun w ↦ (Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4
    with hα
  have hα0 : ∀ w ∈ V, 0 ≤ α w := fun w hw ↦ by
    have := hX.finrank_le_natCard_edges_mem (hX.extremePoints_finite.mem_toFinset.1 hw)
    rw [h4] at this
    simp only [hα]
    omega
  have hsum : ∑ w ∈ V, α w = 2 := by
    rw [hα, hV, hX.finsum_degree_sub_four_eq_two_mul_charge h4, hu]
    norm_num
  -- the defect `δ_K` of an edge
  set δ : {K : Face X // K.rank = 2} → ℤ := fun K ↦
    (Nat.card {G : Face X // G.rank = 4 ∧ K.val ≤ G} : ℤ) - 3 with hδ
  have hends : ∀ K : {K : Face X // K.rank = 2}, ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧
      (K.val : Set E) = segment ℝ a b := fun K ↦ by
    obtain ⟨a, ha, b, hb, hab, hK⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
    exact ⟨a, hX.extremePoints_finite.mem_toFinset.2 ha, b,
      hX.extremePoints_finite.mem_toFinset.2 hb, hab, hK⟩
  have hbound : ∀ (K : {K : Face X // K.rank = 2}) (a b : E), a ≠ b →
      (K.val : Set E) = segment ℝ a b → 0 ≤ δ K ∧ δ K ≤ α a ∧ δ K ≤ α b := fun K a b hab hK ↦ by
    obtain ⟨h1, h2, h3⟩ := hX.edge_defect_bounds h4 K.property hK
    simp only [hδ, hα]
    omega
  rw [hX.flagDefect_eq_finsum_edges h4]
  by_cases hpos : ∃ K, 0 < δ K
  · obtain ⟨K₀, hK₀⟩ := hpos
    obtain ⟨a, ha, b, hb, hab, hK₀ab⟩ := hends K₀
    obtain ⟨-, hδa, hδb⟩ := hbound K₀ a b hab hK₀ab
    -- `a` and `b` carry all the excess
    have hthird : ∀ w ∈ V, w ≠ a → w ≠ b → α w = 0 := fun w hw hwa hwb ↦ by
      have hsub : ({a, b, w} : Finset E) ⊆ V := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hα0 x hx
      rw [Finset.sum_insert (by simp [hab, hwa.symm]), Finset.sum_insert (by simp [hwb.symm]),
        Finset.sum_singleton, hsum] at this
      have := hα0 w hw
      omega
    have hab2 : α a = 1 ∧ α b = 1 := by
      have hsub : ({a, b} : Finset E) ⊆ V := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hα0 x hx
      rw [Finset.sum_pair hab, hsum] at this
      omega
    -- no other edge has positive defect
    have hother : ∀ K : {K : Face X // K.rank = 2}, K ≠ K₀ → δ K = 0 := fun K hK ↦ by
      obtain ⟨c, hc, d, hd, hcd, hKcd⟩ := hends K
      obtain ⟨hδ0, hδc, hδd⟩ := hbound K c d hcd hKcd
      by_contra hne
      have hKpos : 0 < δ K := lt_of_le_of_ne hδ0 (Ne.symm hne)
      have hc' : c = a ∨ c = b := by
        by_contra h
        push Not at h
        have := hthird c hc h.1 h.2
        omega
      have hd' : d = a ∨ d = b := by
        by_contra h
        push Not at h
        have := hthird d hd h.1 h.2
        omega
      apply hK
      refine Subtype.ext (SetLike.coe_injective ?_)
      rw [hKcd, hK₀ab]
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd rfl hcd
      · rfl
      · exact segment_symm ℝ _ _
      · exact absurd rfl hcd
    rw [finsum_eq_single _ K₀ fun K hK ↦ hother K hK]
    omega
  · push Not at hpos
    rw [finsum_eq_sum_of_fintype]
    exact (Fintype.sum_nonpos hpos).trans zero_le_one

/-! ### Five-vertex three-polytopes -/

/-- **The five vertex counts lemma**: a three-polytope `Y` with five vertices has `(f_1, f_2) = (8,
5)`
or `(9, 6)`, every vertex of degree `3` or `4`, and the number of vertices of degree `4` is
`2 f_1 - 15` (written as `k + 15 = 2 f_1`). Here `f_1` and `f_2` count the faces of rank `2` and
`3`, and the degree of `w` is the number of faces of rank `2` through `w`. -/
theorem five_vertex_counts {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (extremePoints ℝ Y).ncard = 5) :
    (Nat.card {G : Face Y // G.rank = 2} = 8 ∧ Nat.card {G : Face Y // G.rank = 3} = 5 ∨
        Nat.card {G : Face Y // G.rank = 2} = 9 ∧ Nat.card {G : Face Y // G.rank = 3} = 6) ∧
      (∀ w ∈ extremePoints ℝ Y,
        Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 3 ∨
          Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4) ∧
      {w ∈ extremePoints ℝ Y |
          Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4}.ncard + 15 =
        2 * Nat.card {G : Face Y // G.rank = 2} := by
  classical
  have hdeg : ∀ w ∈ extremePoints ℝ Y,
      Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 3 ∨
        Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4 := fun w hw ↦ by
    have h1 := hY.finrank_le_natCard_edges_mem hw
    have h2 := hY.natCard_edges_mem_add_one_le hw
    rw [h3] at h1
    omega
  set V := hY.extremePoints_finite.toFinset with hV
  have hVcard : V.card = 5 := by
    rw [← h5, Set.ncard_eq_toFinset_card _ hY.extremePoints_finite]
  -- the number of vertices of degree `4` is `2 f_1 - 15`
  have hcount : {w ∈ extremePoints ℝ Y |
      Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4}.ncard + 15 =
        2 * Nat.card {G : Face Y // G.rank = 2} := by
    have hNe : {w ∈ extremePoints ℝ Y |
        Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4} =
          ↑(V.filter fun w ↦ Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4) := by
      ext w
      simp [hV]
    have hsplit : ∀ w ∈ V, Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} =
        3 + if Nat.card {G : Face Y // G.rank = 2 ∧ w ∈ (G : Set E)} = 4 then 1 else 0 :=
      fun w hw ↦ by
        have := hdeg w (hY.extremePoints_finite.mem_toFinset.1 hw)
        split_ifs <;> omega
    have hsum := hY.sum_natCard_edges_mem
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, hVcard,
      ← Finset.card_filter] at hsum
    rw [hNe, Set.ncard_coe_finset]
    simp only [smul_eq_mul] at hsum
    omega
  refine ⟨?_, hdeg, hcount⟩
  -- `f_1 ≥ 8` from the degrees, `f_1 ≤ 9` from the two-face excess, `f_2` from Euler's relation
  have hexc := hY.edges_add_finsum_excess_twoFaces h3
  have hnn : 0 ≤ ∑ᶠ C : {C : Face Y // C.rank = 3},
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
    refine finsum_nonneg fun C ↦ ?_
    have := three_le_ncard_extremePoints_twoFace hY C.val C.property
    omega
  have heul := hY.euler_three h3
  rw [hY.natCard_rank_eq_one, h5] at heul
  rw [h5] at hexc
  omega

end PolytopeSet

end KalaiD5
