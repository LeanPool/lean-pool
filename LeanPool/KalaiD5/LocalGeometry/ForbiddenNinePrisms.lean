/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.LocalGeometry.ForbiddenNineBounds
public import LeanPool.KalaiD5.LocalGeometry.NineVertexDegree
public import LeanPool.KalaiD5.LocalGeometry.PrismBelt

/-!
# The forbidden face vector `(9, 21, 21, 9)`: Step 7, exactly two prisms

Throughout, `X` is a polytope of dimension `4` with `9` vertices, `21` faces of rank `2` (edges) and
`9` faces of rank `4` (facets), as in `KalaiD5/LocalGeometry/ForbiddenNineBounds.lean` (Steps 1-6).
Write `Pr = simplexModel 2 ×ˢ simplexModel 1` (shorthand of this text only), `g = toricG2 X`, `f₀ G`
for `(extremePoints ℝ (G : Set E)).ncard` and `p` for the number of prism facets. Steps 5 and 6 give
`2 + g ≤ p`, `3 p ≤ 10 + 2 g` and `3 p ≤ 5 + g + b`, with `b` the number of squares lying in two
prisms.
* The prism graph: a square in two prisms `K ≠ K'` is `K ∩ K'`
  (`Face.coe_inter_eq_of_rank_eq_add_one`), so the ordered pairs of distinct prisms meeting
  in a square number at least `2 b`. As `b ≥ 2 p - 3` and `g ≤ 2`, at most one unordered pair of
  prisms fails to meet in a square when `p ∈ {3, 4}`; so three prisms pairwise meet in squares
  (`exists_belt_of_three_le`).
* Three such prisms `P i` have an eight-vertex core `S = ⋃ i, V(P i)`,
  so `V(X) = S ⊔ {w}`. (7a) Every `2`-face `C ∋ w` is a triangle: otherwise the polygon labelling of
  `C` (`PolytopeSet.exists_polygon_labelling`) gives an induced two-edge path `c₁ c₂ c₃` in
  `C \ {w}`, which lies in a prism `P m`; then `C ∩ P m` is a face of the
  polygon `C` with three vertices but without `w` (`PolytopeSet.polygon_face_cases`). (7b) The edges
  of `X` either contain `w` or have both vertices in `S`, and there are `16` of the second kind, so
  `deg w = 21 - 16 = 5`. But the nine triangle degree lemma gives
  `deg w ∈ {4, 8}`.
* Hence `PolytopeSet.natCard_prisms_eq_two_of_nine`: `p = 2`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem mem_extremePoints_face_iff (G : Face X) {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have hG : IsFaceOf (G : Set E) X := G.isFaceOf
  rw [hG.extremePoints_eq]
  rfl

/-- Index arithmetic in a polygon labelling with at least four vertices. -/
private theorem fin_add_ne (m : ℕ) (k : Fin (m + 1 + 3)) :
    k + 1 ≠ k ∧ k + 1 + 1 ≠ k ∧ k + 1 + 1 + 1 ≠ k ∧ k + 1 ≠ k + 1 + 1 + 1 ∧
      k + 1 + 1 + 1 ≠ k + 1 + 1 := by
  have h1 : (1 : Fin (m + 1 + 3)) ≠ 0 := by simp
  have h2 : (1 + 1 : Fin (m + 1 + 3)) ≠ 0 := by
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)]
  have h3 : (1 + 1 + 1 : Fin (m + 1 + 3)) ≠ 0 := by
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 3 < m + 1 + 3 by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [Ne, add_eq_left]
  · rwa [Ne, add_assoc k, add_eq_left]
  · rwa [Ne, add_assoc k, add_assoc k, add_eq_left]
  · rwa [Ne, add_assoc (k + 1), left_eq_add]
  · rwa [Ne, add_eq_left]

/-! ### Three prisms pairwise meeting in squares -/

section Belt

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (P : Fin 3 → Face X)
  (hP : ∀ i, (P i).rank = 4 ∧
    CombEquiv ((P i : Face X) : Set E) (simplexModel 2 ×ˢ simplexModel 1))
  (hQ : ∀ i j, i ≠ j → ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    (C : Set E) = (P i : Set E) ∩ P j)
  {w : E} (hw : w ∈ extremePoints ℝ X) (hwS : w ∉ ⋃ i, extremePoints ℝ (P i : Set E))
  (hV : ∀ v ∈ extremePoints ℝ X, v ≠ w → v ∈ ⋃ i, extremePoints ℝ (P i : Set E))

include hX h4 hP hQ hw hwS hV in
/-- **Step (7a)**: a `2`-face `C` through the vertex `w` outside the core is a triangle. Otherwise
label `C` as a polygon `x₀, …, x_{n+2}` with `w = x k` and `n ≥ 1`; then `x (k+1), x (k+2), x (k+3)`
are core vertices forming an induced two-edge path, so they lie in a prism `P m`
(`exists_prism_mem_of_not_isEdge`), and the face `C ∩ P m` of the polygon `C` has three vertices
but misses `w`. -/
private theorem ncard_twoFace_eq_three_of_belt (C : Face X) (hC : C.rank = 3)
    (hwC : w ∈ (C : Set E)) : (extremePoints ℝ (C : Set E)).ncard = 3 := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have hC2 : finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 :=
    C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC
  have h3 := three_le_ncard_extremePoints_twoFace hX C hC
  by_contra hne
  obtain ⟨n, x, hinj, hrange, hedge⟩ := hCpoly.exists_polygon_labelling hC2
  have hn : 1 ≤ n := by
    have h := Set.ncard_range_of_injective hinj
    rw [hrange, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hxC : ∀ j, x j ∈ extremePoints ℝ (C : Set E) := fun j ↦ hrange ▸ mem_range_self j
  have hxX : ∀ j, x j ∈ (C : Set E) ∧ x j ∈ extremePoints ℝ X := fun j ↦
    (mem_extremePoints_face_iff C).1 (hxC j)
  obtain ⟨k, hk⟩ : w ∈ range x := hrange ▸ (mem_extremePoints_face_iff C).2 ⟨hwC, hw⟩
  subst hk
  obtain ⟨d1, d2, d3, d13, d32⟩ := fin_add_ne m k
  have hS : ∀ j, j ≠ k → x j ∈ ⋃ i, extremePoints ℝ (P i : Set E) := fun j hj ↦
    hV _ (hxX j).2 (hinj.ne hj)
  have e12 : IsEdge X (x (k + 1)) (x (k + 1 + 1)) :=
    (isEdge_face_iff C (hxX _).1 (hxX _).1).1 ((hedge _ _).2 ⟨k + 1, Or.inl ⟨rfl, rfl⟩⟩)
  have e23 : IsEdge X (x (k + 1 + 1)) (x (k + 1 + 1 + 1)) :=
    (isEdge_face_iff C (hxX _).1 (hxX _).1).1 ((hedge _ _).2 ⟨k + 1 + 1, Or.inl ⟨rfl, rfl⟩⟩)
  have n13 : ¬ IsEdge X (x (k + 1)) (x (k + 1 + 1 + 1)) := by
    rw [← isEdge_face_iff C (hxX _).1 (hxX _).1, hedge]
    rintro ⟨i, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · rw [← hinj h] at h'
      exact d32 (hinj h')
    · rw [← add_right_cancel (hinj h)] at h'
      exact d3 (hinj h')
  obtain ⟨i, h1i, h2i, h3i⟩ := exists_prism_mem_of_not_isEdge hX h4 P hP hQ (hS _ d1) (hS _ d2)
    (hS _ d3) e12 e23 (hinj.ne d13) n13
  let G : Face (C : Set E) := ⟨(C : Set E) ∩ P i,
    (C.isFaceOf.inter (P i).isFaceOf).of_subset C.isFaceOf inter_subset_left⟩
  have hG : ∀ j, x j ∈ (P i : Set E) → x j ∈ extremePoints ℝ (G : Set E) := fun j hj ↦ by
    have hGC : IsFaceOf (G : Set E) C := G.isFaceOf
    rw [hGC.extremePoints_eq]
    exact ⟨⟨(hxX j).1, hj⟩, hxC j⟩
  rcases hCpoly.polygon_face_cases hC2 G with hG' | ⟨v, -, hG'⟩ | ⟨a, b, -, hG'⟩ | hG'
  · have h := (hG _ h1i).1
    rw [hG'] at h
    exact h
  · have ha := (hG _ h1i).1
    have hb := (hG _ h2i).1
    rw [hG', mem_singleton_iff] at ha hb
    exact (isEdge_iff_isFaceOf_segment.1 e12).1 (ha.trans hb.symm)
  · have ha := hG _ h1i
    have hb := hG _ h2i
    have hc := hG _ h3i
    rw [hG', extremePoints_segment] at ha hb hc
    have hab := (isEdge_iff_isFaceOf_segment.1 e12).1
    have hbc := (isEdge_iff_isFaceOf_segment.1 e23).1
    have hac := hinj.ne d13
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      simp_all
  · have h : x k ∈ (G : Set E) := by rw [hG']; exact hwC
    exact hwS (mem_iUnion.2 ⟨i, (mem_extremePoints_face_iff (P i)).2 ⟨h.2, hw⟩⟩)

include hX h4 hP hQ hw hwS hV in
/-- **Step (7b)**: an edge of `X` contains `w` or has both vertices in the core, and the core spans
`16` edges (`natCard_edges_subset_iUnion_prisms`); so `w` lies in `21 - 16 = 5` edges. -/
private theorem natCard_edges_mem_of_belt (h1 : Nat.card {K : Face X // K.rank = 2} = 21) :
    Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 5 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have h16 := natCard_edges_subset_iUnion_prisms hX h4 P hP hQ
  have hiff : ∀ K : Face X, ¬ w ∈ (K : Set E) ↔
      extremePoints ℝ (K : Set E) ⊆ ⋃ i, extremePoints ℝ (P i : Set E) := by
    intro K
    constructor
    · intro hwK v hv
      obtain ⟨hvK, hvX⟩ := (mem_extremePoints_face_iff K).1 hv
      exact hV v hvX fun h ↦ hwK (h ▸ hvK)
    · intro hKS hwK
      exact hwS (hKS ((mem_extremePoints_face_iff K).2 ⟨hwK, hw⟩))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h16 ⊢
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun K : Face X ↦
    K.rank = 2) (fun K ↦ w ∈ (K : Set E)), Finset.filter_filter, Finset.filter_filter] at h1
  have e : (Finset.univ.filter fun K : Face X ↦ K.rank = 2 ∧ ¬ w ∈ (K : Set E)) =
      Finset.univ.filter fun K : Face X ↦ K.rank = 2 ∧
        extremePoints ℝ (K : Set E) ⊆ ⋃ i, extremePoints ℝ (P i : Set E) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff K]
  rw [e, h16] at h1
  omega

end Belt

/-- **Step 7, the contradiction**: three prism facets pairwise meeting in squares cannot occur at
`(f₀, f₁) = (9, 21)`. Their core has `8` vertices (`ncard_iUnion_extremePoints_prisms`), so exactly
one vertex `w` lies outside it; every `2`-face at `w` is a triangle (7a) and `w` lies in `5` edges
(7b), against the nine triangle degree lemma (`natCard_edges_mem_eq_four_or_eight`). -/
private theorem false_of_belt (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (P : Fin 3 → Face X)
    (hP : ∀ i, (P i).rank = 4 ∧
      CombEquiv ((P i : Face X) : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hQ : ∀ i j, i ≠ j → ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      (C : Set E) = (P i : Set E) ∩ P j) : False := by
  have hS8 := ncard_iUnion_extremePoints_prisms hX h4 P hP hQ
  have hSX : ⋃ i, extremePoints ℝ (P i : Set E) ⊆ extremePoints ℝ X := fun v hv ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hv
    exact ((mem_extremePoints_face_iff (P m)).1 hm).2
  have hd := Set.ncard_sdiff hSX (hX.extremePoints_finite.subset hSX)
  rw [h0, hS8] at hd
  obtain ⟨w, hw1⟩ := ncard_eq_one.1 (show (extremePoints ℝ X \
    ⋃ i, extremePoints ℝ (P i : Set E)).ncard = 1 by omega)
  have hw : w ∈ extremePoints ℝ X \ ⋃ i, extremePoints ℝ (P i : Set E) := hw1 ▸ rfl
  have hV : ∀ v ∈ extremePoints ℝ X, v ≠ w → v ∈ ⋃ i, extremePoints ℝ (P i : Set E) :=
    fun v hv hvw ↦ by
      by_contra hvS
      have h : v ∈ extremePoints ℝ X \ ⋃ i, extremePoints ℝ (P i : Set E) := ⟨hv, hvS⟩
      rw [hw1] at h
      exact hvw h
  have h5 := natCard_edges_mem_of_belt hX h4 P hP hQ hw.1 hw.2 hV h1
  rcases natCard_edges_mem_eq_four_or_eight hX h4 h0 h1 hw.1
    (fun C hC hwC ↦ ncard_twoFace_eq_three_of_belt hX h4 P hP hQ hw.1 hw.2 hV C hC hwC)
    with h | h <;> omega

/-! ### The prism graph -/

/-- **Step 7, the prism graph**: if `p ≥ 3`, three prism facets pairwise meet in squares. Step 6
gives `b ≥ 3 p - 5 - g ≥ 2 p - 3` squares lying in two prisms, and such a square is the intersection
of its two prisms (`Face.coe_inter_eq_of_rank_eq_add_one`), so at least `2 b` ordered pairs of
distinct prisms meet in a square. As `g ≤ 2`, `p ≤ 4`; of the `p (p - 1)` ordered pairs, at most
`(p - 2) (p - 3) ≤ 2` do not meet in a square, that is, at most one unordered pair `{K, K'}`; three
prisms other than `K'` pairwise meet in squares. -/
private theorem exists_belt_of_three_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9)
    (hp : 3 ≤ Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}) :
    ∃ P : Fin 3 → Face X, (∀ i, (P i).rank = 4 ∧
      CombEquiv ((P i : Face X) : Set E) (simplexModel 2 ×ˢ simplexModel 1)) ∧
      ∀ i j, i ≠ j → ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        (C : Set E) = (P i : Set E) ∩ P j := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set Pr : Finset (Face X) := Finset.univ.filter fun K ↦
    K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1) with hPr
  set T : Finset (Face X) := Finset.univ.filter fun C ↦
    C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} with hT
  set good : Face X × Face X → Prop := fun q ↦ ∃ C : Face X, C.rank = 3 ∧
    (extremePoints ℝ (C : Set E)).ncard = 4 ∧ (C : Set E) = (q.1 : Set E) ∩ q.2 with hgood
  set Gd := Pr.offDiag.filter good with hGd
  set Bd := Pr.offDiag.filter fun q ↦ ¬ good q with hBd
  have hpc : Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = Pr.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hTc : Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hGB : Gd.card + Bd.card = Pr.card * Pr.card - Pr.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.offDiag_card]
  -- a square in two prisms gives two ordered pairs of prisms, and determines them
  set r : Face X → Face X × Face X → Prop := fun C q ↦ (C : Set E) = (q.1 : Set E) ∩ q.2 with hr
  have hl : ∀ C ∈ T, 2 ≤ (Gd.bipartiteAbove r C).card := by
    intro C hC
    obtain ⟨hC3, hC4, h2⟩ := (Finset.mem_filter.1 hC).2
    have : Nontrivial {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} :=
      Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨⟨K, hK4, hCK, hKP⟩, ⟨K', hK'4, hCK', hK'P⟩, hne⟩ := exists_pair_ne
      {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}
    have hne' : K ≠ K' := fun h ↦ hne (Subtype.ext h)
    have hKK' : (C : Set E) = (K : Set E) ∩ K' :=
      (Face.coe_inter_eq_of_rank_eq_add_one hX hCK hCK' (by omega) (by omega) hne').symm
    have hmem : ∀ L L' : Face X, L ≠ L' → L.rank = 4 ∧
        CombEquiv (L : Set E) (simplexModel 2 ×ˢ simplexModel 1) → L'.rank = 4 ∧
        CombEquiv (L' : Set E) (simplexModel 2 ×ˢ simplexModel 1) →
        (C : Set E) = (L : Set E) ∩ L' → (L, L') ∈ Gd.bipartiteAbove r C := by
      intro L L' hLL' hL hL' hC
      simp only [Finset.bipartiteAbove, hGd, Finset.mem_filter, Finset.mem_offDiag, hPr,
        Finset.mem_univ, true_and]
      exact ⟨⟨⟨hL, hL', hLL'⟩, C, hC3, hC4, hC⟩, hC⟩
    exact Finset.one_lt_card.2 ⟨_, hmem K K' hne' ⟨hK4, hKP⟩ ⟨hK'4, hK'P⟩ hKK', _,
      hmem K' K hne'.symm ⟨hK'4, hK'P⟩ ⟨hK4, hKP⟩ (hKK'.trans (inter_comm _ _)),
      fun h ↦ hne' (Prod.ext_iff.1 h).1⟩
  have hrr : ∀ q ∈ Gd, (T.bipartiteBelow r q).card ≤ 1 := by
    intro q _
    refine Finset.card_le_one.2 fun C hC D hD ↦ SetLike.coe_injective ?_
    exact (Finset.mem_filter.1 hC).2.trans (Finset.mem_filter.1 hD).2.symm
  have h2b : 2 * T.card ≤ Gd.card := by
    calc 2 * T.card = ∑ _C ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ T, (Gd.bipartiteAbove r C).card := Finset.sum_le_sum hl
      _ = ∑ q ∈ Gd, (T.bipartiteBelow r q).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
      _ ≤ ∑ _q ∈ Gd, 1 := Finset.sum_le_sum hrr
      _ = Gd.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  -- the numerical bounds of Steps 2, 5 and 6
  have hb := prism_bounds_of_nine hX h4 h0 h1 h3
  have h6 := three_mul_prisms_le_of_nine hX h4 h0 h1 h3
  have hg := toricG2_le_two_of_nine hX h4 h0 h1
  rw [hpc] at hb h6 hp
  rw [hTc] at h6
  have hp4 : Pr.card ≤ 4 := by
    have : (Pr.card : ℤ) ≤ 4 := by linarith [hb.2]
    exact_mod_cast this
  have hbT : 2 * Pr.card ≤ T.card + 3 := by
    have : 2 * (Pr.card : ℤ) ≤ T.card + 3 := by linarith [hb.1]
    exact_mod_cast this
  have hBd2 : Bd.card ≤ 2 ∧ (Pr.card = 3 → Bd.card = 0) := by
    generalize Pr.card = n at hp hp4 hbT hGB
    interval_cases n <;> omega
  -- a set of three prisms pairwise meeting in squares
  have hsymm : ∀ K K', good (K, K') → good (K', K) := by
    rintro K K' ⟨C, hC3, hC4, hC⟩
    exact ⟨C, hC3, hC4, hC.trans (inter_comm _ _)⟩
  obtain ⟨U, hUPr, hU3, hUg⟩ : ∃ U ⊆ Pr, U.card = 3 ∧
      ∀ L ∈ U, ∀ L' ∈ U, L ≠ L' → good (L, L') := by
    by_cases hB : Bd = ∅
    · obtain ⟨U, hUPr, hU3⟩ := Finset.exists_subset_card_eq hp
      refine ⟨U, hUPr, hU3, fun L hL L' hL' hLL' ↦ ?_⟩
      by_contra hn
      have : (L, L') ∈ Bd :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hUPr hL, hUPr hL', hLL'⟩, hn⟩
      rw [hB] at this
      exact Finset.notMem_empty _ this
    · obtain ⟨⟨K, K'⟩, hq⟩ := Finset.nonempty_iff_ne_empty.2 hB
      obtain ⟨hq1, hn⟩ := Finset.mem_filter.1 hq
      obtain ⟨hK, hK', hKK'⟩ := Finset.mem_offDiag.1 hq1
      have hq' : (K', K) ∈ Bd :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hK', hK, Ne.symm hKK'⟩, fun h ↦ hn (hsymm _ _ h)⟩
      have hne : (K, K') ≠ (K', K) := fun h ↦ hKK' (Prod.ext_iff.1 h).1
      have hp4' : Pr.card = 4 := by
        have := Finset.one_lt_card.2 ⟨_, hq, _, hq', hne⟩
        omega
      refine ⟨Pr.erase K', Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hK', hp4'],
        fun L hL L' hL' hLL' ↦ ?_⟩
      by_contra hn'
      have hq'' : (L, L') ∈ Bd := Finset.mem_filter.2
        ⟨Finset.mem_offDiag.2 ⟨Finset.mem_of_mem_erase hL, Finset.mem_of_mem_erase hL', hLL'⟩, hn'⟩
      have h3 : 2 < Bd.card := Finset.two_lt_card.2 ⟨_, hq, _, hq', _, hq'', hne,
        fun h ↦ Finset.ne_of_mem_erase hL' (Prod.ext_iff.1 h).2.symm,
        fun h ↦ Finset.ne_of_mem_erase hL (Prod.ext_iff.1 h).1.symm⟩
      omega
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hU3
  have hmem : ∀ i, ![a, b, c] i ∈ ({a, b, c} : Finset (Face X)) := by
    intro i
    fin_cases i <;> simp
  have hinj : ∀ i j, i ≠ j → ![a, b, c] i ≠ ![a, b, c] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simpa using hab
      | simpa using hac
      | simpa using hbc
      | simpa using hab.symm
      | simpa using hac.symm
      | simpa using hbc.symm
  refine ⟨![a, b, c], fun i ↦ (Finset.mem_filter.1 (hUPr (hmem i))).2, fun i j hij ↦ ?_⟩
  exact hUg _ (hmem i) _ (hmem j) (hinj i j hij)

/-- **The forbidden nine theorem, Step 7**: at `(f₀, f₁, f₃) = (9, 21, 9)` exactly two facets are
of the
type `Δ₂ × Δ₁` of a triangular prism. Step 5 gives `2 ≤ 2 + g ≤ p`; if `p ≥ 3`, three prisms
pairwise meet in squares (`exists_belt_of_three_le`), which is impossible (`false_of_belt`). -/
theorem natCard_prisms_eq_two_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = 2 := by
  have hb := (prism_bounds_of_nine hX h4 h0 h1 h3).1
  have hg := toricG2_nonneg hX (by omega)
  have h2 : 2 ≤ Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} := by
    have : (2 : ℤ) ≤ Nat.card {K : Face X // K.rank = 4 ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} := by linarith
    exact_mod_cast this
  by_contra hne
  obtain ⟨P, hP, hQ⟩ := exists_belt_of_three_le hX h4 h0 h1 h3 (by omega)
  exact false_of_belt hX h4 h0 h1 P hP hQ

end PolytopeSet

end KalaiD5
