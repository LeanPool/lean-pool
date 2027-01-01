/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect

/-!
# Incidence labels of a four-polytope

For a four-polytope `X` and a vertex `w`, write `α_w = deg w - 4` (`degreeExcess`), `β_w` for the
number of facets through `w` minus `4` (`facetExcess`) and, for an edge `K`, `δ_K` for the number of
facets through `K` minus `3` (`edgeDefect`). All three are integers; the definitions carry no
hypotheses.
* `PolytopeSet.exists_vertexFigure_labels`: the vertex figure `Y` at `w` has `α_w + 4` vertices,
  as many edges as `X` has `2`-faces through `w`, and `β_w + 4` facets.
* (a) `degreeExcess_nonneg`, `facetExcess_nonneg`, `edgeDefect_nonneg`,
`edgeDefect_le_degreeExcess`.
* (b) `natCard_twoFaces_mem_eq`: `w` lies in `α_w + β_w + 6` faces of rank `3` (Euler's relation in
  the vertex figure).
* (c) `two_mul_facetExcess_sub_degreeExcess`: `2 β_w - α_w = ∑_{K ∋ w} δ_K`. The vertices of the
  vertex figure `Y` are the edges `K` at `w` (`exists_orderIso_Icc` for `{w} ≤ X`), the degree of
  the vertex of `K` is the number of `2`-faces through `K` (`natCard_rank_ge_orderIso_Icc`), which
  is the number of facets through `K` (`natCard_facets_supset_edge_eq`), and the degrees in `Y` sum
  to twice its number of edges (`sum_natCard_edges_mem`).
* (d) `sum_degreeExcess`, `finsum_edgeDefect`, `sum_facetExcess`: `∑ α = 2 u`, `∑ δ = z`,
  `∑ β = u + z`; the last counts the vertex-facet flags by their vertex.
* (e) `finsum_edgeDefect_mul_sum_degreeExcess`: `∑_K δ_K (∑_{x ∈ K} α_x) = ∑_w α_w (2 β_w - α_w)`,
  by exchanging the order of summation over the pairs (vertex, edge through it) and (c).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The labels -/

/-- **The degree excess** `α_w = deg w - 4`, in `ℤ`, with `deg w` the
number of faces of rank `2` (edges) through `w`. The intended reading needs `X` to be a polytope of
dimension `4` and `w` a vertex. -/
noncomputable def degreeExcess (X : Set E) (w : E) : ℤ :=
  (Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4

/-- **The facet excess** `β_w`, in `ℤ`: the number of faces of rank `4`
through `w`, minus `4`. The intended reading needs `X` to be a polytope of dimension `4`, where the
faces of rank `4` are its facets, and `w` a vertex. -/
noncomputable def facetExcess (X : Set E) (w : E) : ℤ :=
  (Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} : ℤ) - 4

/-- **The edge defect** `δ_K = φ_X(K) - 3`, in `ℤ`: the number of faces
of rank `4` containing the set `K`, minus `3`. The intended reading needs `X` to be a polytope of
dimension `4` and `K` an edge of `X`, given either as `segment ℝ w w'` or as a face of rank `2`. -/
noncomputable def edgeDefect (X K : Set E) : ℤ :=
  (Nat.card {G : Face X // G.rank = 4 ∧ K ⊆ (G : Set E)} : ℤ) - 3

namespace PolytopeSet

variable {w : E}

/-! ### Helpers -/

/-- A sum over the vertices of a polytope as a sum over its faces of rank `1`. -/
private theorem sum_toFinset_eq_finsum_rankOne {Z : Set E} (hZ : PolytopeSet Z) (g : E → ℤ)
    (f : {H : Face Z // H.rank = 1} → ℤ) (hfg : ∀ v, f (hZ.extremePointsEquivRankOne v) = g v) :
    ∑ v ∈ hZ.extremePoints_finite.toFinset, g v = ∑ᶠ H, f H := by
  rw [← finsum_comp_equiv hZ.extremePointsEquivRankOne,← finsum_mem_eq_finite_toFinset_sum,
    ← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun v ↦ (hfg v).symm

/-- The flags `H ≤ G` of ranks `(i, j)`, grouped by the smaller face `H`. -/
private theorem natCard_flag_eq_finsum_lower {Z : Set E} (hZ : PolytopeSet Z) (i j : ℕ) :
    (Nat.card {p : Face Z × Face Z // p.1.rank = i ∧ p.2.rank = j ∧ p.1 ≤ p.2} : ℤ) =
      ∑ᶠ H : {H : Face Z // H.rank = i}, (Nat.card {G : Face Z // G.rank = j ∧ H.val ≤ G} : ℤ) := by
  have := hZ.finite_face
  have := Fintype.ofFinite {H : Face Z // H.rank = i}
  let f : {p : Face Z × Face Z // p.1.rank = i ∧ p.2.rank = j ∧ p.1 ≤ p.2} →
      {H : Face Z // H.rank = i} := fun p ↦ ⟨p.val.1, p.property.1⟩
  have hfib : Nat.card {p : Face Z × Face Z // p.1.rank = i ∧ p.2.rank = j ∧ p.1 ≤ p.2} =
      ∑ᶠ H : {H : Face Z // H.rank = i}, Nat.card {p // f p = H} := by
    rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hfib, Nat.cast_finsum]
  refine finsum_congr fun H ↦ congrArg _ (Nat.card_congr ?_)
  exact
    { toFun := fun p ↦ ⟨p.val.val.2, p.val.property.2.1,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2⟩
      invFun := fun G ↦ ⟨⟨(H.val, G.val), H.property, G.property.1, G.property.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨H', G⟩, hp⟩, hH⟩ ↦ by subst hH; rfl
      right_inv := fun _ ↦ rfl }

/-- A finite sum over a subtype as a sum with an indicator. -/
private theorem finsum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℤ) :
    ∑ᶠ a : Subtype p, f a = ∑ a, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ]

/-- A face of rank `2` through a vertex `w` is an edge `[w, w']`. -/
private theorem exists_isEdge_of_mem (hX : PolytopeSet X) {K : Face X} (hK : K.rank = 2)
    (hw : w ∈ extremePoints ℝ X) (hwK : w ∈ (K : Set E)) :
    ∃ w', IsEdge X w w' ∧ (K : Set E) = segment ℝ w w' := by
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

/-- **The vertex figure at `w`, edge by edge**:
there is a polytope `Y` whose vertices correspond to the edges `K` of `X` through `w`, such that
the degree of the vertex of `K` is the number of faces of rank `3` of `X` containing `K`, and
whose edges correspond to the faces of rank `3` of `X` through `w`. -/
private theorem exists_vertexFigure_edges (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X) :
    ∃ Y : Set E, PolytopeSet Y ∧
      ∃ Φ : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ≃ {H : Face Y // H.rank = 1},
        (∀ K, Nat.card {L : Face Y // L.rank = 2 ∧ (Φ K).val ≤ L} =
          Nat.card {G : Face X // G.rank = 3 ∧ (K.val : Set E) ⊆ G}) ∧
        Nat.card {L : Face Y // L.rank = 2} =
          Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hw⟩
  have hvf : vf ≤ top := singleton_subset_iff.2 (extremePoints_subset hw)
  have hvfrk : vf.rank = 1 := (Face.rank_eq_one_iff hX vf).2 ⟨w, hw, rfl⟩
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  -- the faces of rank `k + 1` through `w` are the faces of rank `k` of `Y`
  let hcorr : ∀ k : ℕ, {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
      {H : Face Y // H.rank = k} := fun k ↦
    let e₀ : {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
        {H : Set.Icc vf top // H.val.rank = k + 1} :=
      { toFun := fun K ↦
          ⟨⟨K.val, singleton_subset_iff.2 K.property.2, K.val.isFaceOf.isExtreme.subset⟩,
              K.property.1⟩
        invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    e₀.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ by
      have := hΨ H
      change (Ψ H).rank + vf.rank = H.val.rank at this
      change H.val.rank = k + 1 ↔ (Ψ H).rank = k
      omega)
  refine ⟨Y, hY, hcorr 1, fun K ↦ ?_, Nat.card_congr (hcorr 2).symm⟩
  have h := natCard_rank_ge_orderIso_Icc Ψ hΨ
    ⟨K.val, singleton_subset_iff.2 K.property.2, K.val.isFaceOf.isExtreme.subset⟩ 2
  refine h.trans (Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ?_))
  change G.rank = 2 + vf.rank ∧ (K.val : Set E) ⊆ G ∧ (G : Set E) ⊆ X ↔
    G.rank = 3 ∧ (K.val : Set E) ⊆ G
  rw [hvfrk]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, G.isFaceOf.isExtreme.subset⟩⟩

/-! ### The vertex-figure reading -/

/-- **The incidence labels definition, the vertex-figure reading**: the vertex figure `Y` at a
vertex `w`
of a four-polytope `X` is a three-polytope with `f_0(Y) = α_w + 4`, `f_1(Y)` the number of
`2`-faces of `X` through `w`, and `f_2(Y) = β_w + 4`. -/
theorem exists_vertexFigure_labels (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      ((extremePoints ℝ Y).ncard : ℤ) = degreeExcess X w + 4 ∧
      (Nat.card {H : Face Y // H.rank = 2} : ℤ) =
        Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} ∧
      (Nat.card {H : Face Y // H.rank = 3} : ℤ) = facetExcess X w + 4 := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hX.exists_vertexFigure_card hw (d := 3) h4
  refine ⟨Y, hY, hdY, ?_, ?_, ?_⟩
  · rw [degreeExcess, ← hY.natCard_rank_eq_one, ← hcard 1]
    ring
  · rw [← hcard 2]
  · rw [facetExcess, ← hcard 3]
    ring

/-! ### (a) Signs -/

/-- **Part (a)**: `α_w ≥ 0` (a vertex of a four-polytope has degree at
least `4`). -/
theorem degreeExcess_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) : 0 ≤ degreeExcess X w := by
  have := hX.finrank_le_natCard_edges_mem hw
  rw [h4] at this
  rw [degreeExcess]
  omega

/-- **Part (a)**: `β_w ≥ 0` (a vertex of a four-polytope lies in at least
four facets). -/
theorem facetExcess_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) : 0 ≤ facetExcess X w := by
  have := hX.finrank_le_natCard_facets_mem hw
  rw [h4] at this
  rw [facetExcess]
  omega

/-- **Part (a)**: `δ_{ww'} ≥ 0` on every edge `[w, w']` of a
four-polytope. The vertex hypothesis `hw` is implied by `hww'`. -/
theorem edgeDefect_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (_hw : w ∈ extremePoints ℝ X) {w' : E} (hww' : IsEdge X w w') :
    0 ≤ edgeDefect X (segment ℝ w w') := by
  have := hX.three_le_natCard_facets_supset_edge h4 hww'
  rw [edgeDefect]
  omega

/-- **Part (a)**: `δ_{ww'} ≤ α_w` on every edge `[w, w']` of a
four-polytope; the bound at `w'` follows by `IsEdge.symm` and
`segment_symm`. The vertex hypothesis `hw` is implied by `hww'`. -/
theorem edgeDefect_le_degreeExcess (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (_hw : w ∈ extremePoints ℝ X) {w' : E} (hww' : IsEdge X w w') :
    edgeDefect X (segment ℝ w w') ≤ degreeExcess X w := by
  have := hX.natCard_facets_supset_edge_add_one_le h4 hww'
  rw [edgeDefect, degreeExcess]
  omega

/-! ### (b) The `2`-faces at a vertex -/

/-- **Part (b)**: a vertex `w` of a four-polytope lies in `α_w + β_w + 6`
faces of rank `3`, by Euler's relation `f_0 - f_1 + f_2 = 2` for the vertex figure. -/
theorem natCard_twoFaces_mem_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) :
    (Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} : ℤ) =
      degreeExcess X w + facetExcess X w + 6 := by
  obtain ⟨Y, hY, hdY, h0, h1, h2⟩ := hX.exists_vertexFigure_labels h4 hw
  have heul := hY.euler_three hdY
  rw [hY.natCard_rank_eq_one, h0, h1, h2] at heul
  linarith

/-! ### (c) The corner identity -/

/-- **Part (c)**, the corner identity: `2 β_w - α_w = ∑_{K ∋ w} δ_K`, over
the edges `K` of the four-polytope `X` through the vertex `w`. -/
theorem two_mul_facetExcess_sub_degreeExcess (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    2 * facetExcess X w - degreeExcess X w =
      ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}, edgeDefect X (K.val : Set E) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}
  obtain ⟨Y, hY, Φ, hdeg, hedges⟩ := hX.exists_vertexFigure_edges hw
  -- the number of facets through an edge `K` at `w` is the degree of its vertex in `Y`
  have hφ : ∀ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)},
      (Nat.card {G : Face X // G.rank = 4 ∧ (K.val : Set E) ⊆ G} : ℤ) =
        Nat.card {L : Face Y // L.rank = 2 ∧ (Φ K).val ≤ L} := fun K ↦ by
    obtain ⟨w', hww', hK⟩ := exists_isEdge_of_mem hX K.property.1 hw K.property.2
    rw [hdeg, hK, hX.natCard_facets_supset_edge_eq h4 hww']
  -- the degrees in `Y` sum to `2 f_1(Y)`
  have hsum : (∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)},
      (Nat.card {G : Face X // G.rank = 4 ∧ (K.val : Set E) ⊆ G} : ℤ)) =
        2 * Nat.card {L : Face Y // L.rank = 2} := by
    rw [finsum_congr hφ, finsum_comp_equiv Φ (f := fun H : {H : Face Y // H.rank = 1} ↦
      (Nat.card {L : Face Y // L.rank = 2 ∧ H.val ≤ L} : ℤ))]
    rw [← hY.sum_toFinset_eq_finsum_rankOne
      (fun y ↦ (Nat.card {L : Face Y // L.rank = 2 ∧ y ∈ (L : Set E)} : ℤ)) _
      fun v ↦ congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun L ↦
        and_congr_right fun _ ↦ singleton_subset_iff))]
    exact_mod_cast hY.sum_natCard_edges_mem
  have hb := hX.natCard_twoFaces_mem_eq h4 hw
  rw [← hedges] at hb
  simp only [edgeDefect]
  rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype, hsum,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [degreeExcess] at hb ⊢
  linarith

/-- **Part (c)**: `α_w ≤ 2 β_w`. -/
theorem degreeExcess_le_two_mul_facetExcess (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    degreeExcess X w ≤ 2 * facetExcess X w := by
  have h := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
  have : 0 ≤ ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}, edgeDefect X (K.val : Set E) :=
    finsum_nonneg fun K ↦ by
      obtain ⟨w', hww', hK⟩ := exists_isEdge_of_mem hX K.property.1 hw K.property.2
      rw [hK]
      exact hX.edgeDefect_nonneg h4 hw hww'
  linarith

/-- **Part (c)**: at a simple vertex (`α_w = 0`) also `β_w = 0`. -/
theorem facetExcess_eq_zero_of_degreeExcess_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    degreeExcess X w = 0 → facetExcess X w = 0 := by
  intro h0
  have h := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}
  have : ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}, edgeDefect X (K.val : Set E) ≤ 0 := by
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_nonpos fun K _ ↦ ?_
    obtain ⟨w', hww', hK⟩ := exists_isEdge_of_mem hX K.property.1 hw K.property.2
    rw [hK, ← h0]
    exact hX.edgeDefect_le_degreeExcess h4 hw hww'
  have := hX.facetExcess_nonneg h4 hw
  linarith

/-! ### (d) Incidence sums -/

/-- **Part (d)**: `∑_w α_w = 2 u`. -/
theorem sum_degreeExcess (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w = 2 * charge X :=
  hX.finsum_degree_sub_four_eq_two_mul_charge h4

/-- **Part (d)**: `∑_K δ_K = z` over the edges `K`. -/
theorem finsum_edgeDefect (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) = flagDefect X :=
  (hX.flagDefect_eq_finsum_edges h4).symm

/-- **Part (d)**: `∑_w β_w = u + z`. The flags (vertex, facet), counted in
`flagDefect`, are grouped by the vertex: the fibre count of the flag-fibre counting lemma (a) with
the
counting map to the smaller face. The dimension hypothesis is not used by the identity itself; it
fixes the intended reading. -/
theorem sum_facetExcess (hX : PolytopeSet X) (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w = charge X + flagDefect X := by
  have hfl : ∑ w ∈ hX.extremePoints_finite.toFinset,
      (Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} : ℤ) =
        Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} := by
    rw [hX.natCard_flag_eq_finsum_lower 1 4]
    exact hX.sum_toFinset_eq_finsum_rankOne _ _ fun v ↦ congrArg _ (Nat.card_congr
      (Equiv.subtypeEquivRight fun G ↦ and_congr_right fun _ ↦ singleton_subset_iff))
  simp only [facetExcess]
  rw [Finset.sum_sub_distrib, hfl, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hX.extremePoints_finite, charge, flagDefect, nsmul_eq_mul]
  ring

/-! ### (e) The weighted defect sum -/

open scoped Classical in
/-- The extreme points of a face `K`, summed, as a sum over the vertices of `X` lying in `K`. -/
private theorem finsum_extremePoints_face (hX : PolytopeSet X) (K : Face X) (g : E → ℤ) :
    ∑ᶠ x ∈ extremePoints ℝ (K : Set E), g x =
      ∑ x ∈ hX.extremePoints_finite.toFinset, if x ∈ (K : Set E) then g x else 0 := by
  have hK : extremePoints ℝ (K : Set E) =
      ↑(hX.extremePoints_finite.toFinset.filter fun x ↦ x ∈ (K : Set E)) := by
    have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [h]
    ext x
    simp [and_comm]
  rw [hK, finsum_mem_coe_finset, Finset.sum_filter]

/-- **Part (e)**, the weighted defect sum:
`∑_K δ_K (∑_{x ∈ K} α_x) = ∑_w α_w (2 β_w - α_w)`, with `K` over the edges and the inner sum over
the two vertices of `K`. -/
theorem finsum_edgeDefect_mul_sum_degreeExcess (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ K : {K : Face X // K.rank = 2},
        edgeDefect X (K.val : Set E) * (∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        degreeExcess X w * (2 * facetExcess X w - degreeExcess X w) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set V := hX.extremePoints_finite.toFinset with hV
  -- both sides are sums over the pairs (edge `K`, vertex `x ∈ K`)
  have hL : ∀ K : Face X, (if K.rank = 2 then edgeDefect X (K : Set E) *
      ∑ᶠ x ∈ extremePoints ℝ (K : Set E), degreeExcess X x else 0) =
        ∑ x ∈ V, if K.rank = 2 ∧ x ∈ (K : Set E) then
          edgeDefect X (K : Set E) * degreeExcess X x else 0 := fun K ↦ by
    rw [hX.finsum_extremePoints_face K, Finset.mul_sum]
    split_ifs with h <;> simp [h, hV]
  have hR : ∀ w ∈ V, degreeExcess X w * (2 * facetExcess X w - degreeExcess X w) =
      ∑ K : Face X, if K.rank = 2 ∧ w ∈ (K : Set E) then
        edgeDefect X (K : Set E) * degreeExcess X w else 0 := fun w hw ↦ by
    rw [hX.two_mul_facetExcess_sub_degreeExcess h4 (hX.extremePoints_finite.mem_toFinset.1 hw),
      finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E))
        fun K ↦ edgeDefect X (K : Set E), Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    split_ifs <;> ring
  rw [finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2) fun K ↦
      edgeDefect X (K : Set E) * ∑ᶠ x ∈ extremePoints ℝ (K : Set E), degreeExcess X x,
    Finset.sum_congr rfl fun K _ ↦ hL K, Finset.sum_comm, Finset.sum_congr rfl hR]

end PolytopeSet

end KalaiD5
