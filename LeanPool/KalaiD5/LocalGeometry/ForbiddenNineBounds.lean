/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge
public import LeanPool.KalaiD5.Rigidity.FacetStress
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The forbidden face vector `(9, 21, 21, 9)`: Steps 1-6

Throughout, `X` is a polytope of dimension `4` with `9` vertices, `21` faces of rank `2` (edges) and
`9` faces of rank `4` (facets); there is no hypothesis on the faces of rank `3`. Write
`Pr = simplexModel 2 ×ˢ simplexModel 1` (shorthand of this text only), `g = toricG2 X`, `f₀ G` for
`(extremePoints ℝ (G : Set E)).ncard`, and `p` for the number of facets `K` with
`CombEquiv (K : Set E) Pr` (the *prisms*).
* Step 1, `PolytopeSet.twoFaceExcess_eq_of_nine`: `(v, u, e) = (4, 3, 4)` gives `Δ₂ = 5 + g`, by
  `twoFaceExcess_eq_of_finrank_eq_four` and `toricG2_eq_of_finrank_eq_four`.
* Step 2, `PolytopeSet.toricG2_le_two_of_nine`: `4 g ≤ 2 u + v² - 3 v = 10`
  (`four_mul_toricG2_le_of_finrank_eq_four`); `0 ≤ g` is `toricG2_nonneg`.
* Step 3, `PolytopeSet.ncard_extremePoints_facet_le_seven_of_nine`: a facet has fewer than `9`
  vertices, and `8` would make `X` a pyramid (`exists_isPyramid_of_ncard_add_one`), so
  `u = e` (`IsPyramid.charge_eq_facetSurplus`), against `u = 3 ≠ 4 = e`.
* Step 4, `PolytopeSet.natCard_twoFaces_facet_of_seven`: a seven-vertex facet `R` has exactly two
  exterior vertices, and the two exterior lemma gives `|U| = t = 13 - f₁(R)` and
  `t ≤ C(|U|, 2)`; with `f₁(R) ≥ 11` this forces `|U| = 0`, `f₁(R) = 13`, `f₂(R) = 8`.
* Step 5, `PolytopeSet.prism_bounds_of_nine`: the facet moments `θ(K) = f₂(K) - f₀(K)` sum to
  `-2 - g`, with `θ ≥ 1` at seven vertices (Step 4) and `θ ≥ -1`, with equality only for a
  prism, at most six; so `2 + g ≤ p`. Also `∑ Δ₂(K) = 2 Δ₂(X) = 10 + 2 g` and `Δ₂(K) = 3`
  for a prism, so `3 p ≤ 10 + 2 g`.
* Step 6, `PolytopeSet.three_mul_prisms_le_of_nine`: a prism contains three squares of `X`
  (`CombEquiv.prism_faces`, transported by `Face.ofFace`), a square lies in two facets
  (`natCard_facets_ge_ridge`), and the squares number at most `Δ₂(X) = 5 + g`; hence
  `3 p ≤ 5 + g + b`, with `b` the number of squares lying in two prisms.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Steps 1 and 2: the signature -/

/-- **The forbidden nine theorem, Step 1**: at `(f₀, f₁, f₃) = (9, 21, 9)` the two-face excess is
`Δ₂ = 5 + g`. -/
theorem twoFaceExcess_eq_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    twoFaceExcess X = 5 + toricG2 X := by
  have h := hX.twoFaceExcess_eq_of_finrank_eq_four h4
  have h' := hX.toricG2_eq_of_finrank_eq_four h4
  simp only [vertexSurplus, facetSurplus, charge, h0, h1, h3] at h h'
  push_cast at h h'
  linarith

/-- **The forbidden nine theorem, Step 2**: `g ≤ 2`, from the diagonal bound `4 g ≤ 2 u + v² - 3 v
= 10`.
The bound `0 ≤ g` is `toricG2_nonneg`. -/
theorem toricG2_le_two_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21) :
    toricG2 X ≤ 2 := by
  have h := hX.four_mul_toricG2_le_of_finrank_eq_four h4
  simp only [vertexSurplus, charge, h0, h1] at h
  push_cast at h
  linarith

/-! ### Step 3: facets have at most seven vertices -/

/-- **The forbidden nine theorem, Step 3**: a facet `G` has at most seven vertices. It has fewer
than the
nine of `X`, since a polytope is determined by its vertices; and eight vertices would make `X` a
pyramid, so `u = e`, but `u = 3` and `e = 4`. -/
theorem ncard_extremePoints_facet_le_seven_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) (G : Face X) (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard ≤ 7 := by
  have hGX : (G : Set E) ≠ X := G.coe_ne_of_rank_eq_finrank (hG.trans h4.symm) (by omega)
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := by
    have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
      G.isFaceOf.extremePoints_eq
    rw [h]
    exact inter_subset_right
  have hle := ncard_le_ncard hsub hX.extremePoints_finite
  have hne : extremePoints ℝ (G : Set E) ≠ extremePoints ℝ X := fun h ↦
    hGX (hGpoly.eq_of_extremePoints_eq hX h)
  have hlt : (extremePoints ℝ (G : Set E)).ncard < (extremePoints ℝ X).ncard := by
    refine lt_of_le_of_ne hle fun h ↦ hne ?_
    exact eq_of_subset_of_ncard_le hsub h.ge hX.extremePoints_finite
  by_contra! h8
  have h8' : (extremePoints ℝ (G : Set E)).ncard + 1 = (extremePoints ℝ X).ncard := by omega
  obtain ⟨a, -, -, R, hR⟩ := exists_isPyramid_of_ncard_add_one hX (hG.trans h4.symm) h8'
  have hc := hR.charge_eq_facetSurplus h4
  simp only [facetSurplus, charge, h0, h1, h3] at hc
  push_cast at hc

/-! ### Step 4: seven-vertex facets -/

/-- **The forbidden nine theorem, Step 4**: a facet `G` with seven vertices has `8` faces of rank
`3`,
that is, `f₂(G) = 8` and `θ(G) = 1`. The two vertices of `X` outside `G` satisfy the two exterior
lemma: `21 = f₁(G) + 7 + |U| + 1` and `t = |U|`, while `t ≤ C(|U|, 2)` and `2 f₁(G) ≥ 21`. So
`|U| ≤ 2`, whence `|U| = t = 0`, `f₁(G) = 13`, and Euler's relation gives `f₂(G) = 8`. -/
theorem natCard_twoFaces_facet_of_seven (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) (G : Face X) (hG : G.rank = 4)
    (h7 : (extremePoints ℝ (G : Set E)).ncard = 7) :
    Nat.card {K : Face (G : Set E) // K.rank = 3} = 8 := by
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hG3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  have hVG : extremePoints ℝ X ∩ (G : Set E) = extremePoints ℝ (G : Set E) := by
    have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
      G.isFaceOf.extremePoints_eq
    rw [h, inter_comm]
  have hd := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (G : Set E)
    hX.extremePoints_finite
  rw [hVG, h7, h0] at hd
  obtain ⟨x, y, hxy, hext⟩ := ncard_eq_two.1 (show (extremePoints ℝ X \ (G : Set E)).ncard = 2 by
    omega)
  have he := natCard_edges_two_exterior hX h4 hG hxy hext
  have ht := facetSurplus_sub_charge_two_exterior hX h4 hG hxy hext
  have hle := natCard_remote_le_choose hX h4 hG hxy hext
  have hdeg := hGpoly.finrank_mul_ncard_le_two_mul_natCard
  have heul := hGpoly.euler_three hG3
  rw [hGpoly.natCard_rank_eq_one, h7] at heul
  rw [hG3, h7] at hdeg
  simp only [facetSurplus, charge, h0, h1, h3] at ht
  rw [h1, h7] at he
  generalize {a ∈ extremePoints ℝ (G : Set E) | IsEdge X x a ∧ IsEdge X y a}.ncard = n at *
  generalize Nat.card {K : Face X // K.rank = 4 ∧ K ≠ G ∧
    ∀ C : Face X, C.rank = 3 → C ≤ G → ¬ C ≤ K} = t at *
  generalize Nat.card {K : Face (G : Set E) // K.rank = 2} = f₁ at *
  generalize Nat.card {K : Face (G : Set E) // K.rank = 3} = f₂ at *
  have hn : n ≤ 2 := by omega
  have ht' : (t : ℤ) = n := by push_cast at ht; linarith
  have ht'' : t = n := by exact_mod_cast ht'
  subst ht''
  interval_cases t <;> simp [Nat.choose] at hle
  omega

/-! ### Step 5: the facet moments and the prisms -/

/-- `f[K, k]` is the number of faces of rank `k` of `K`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- The flag defect at `(9, 21, 9)` is `z = 5 + g` (Step 1, `Δ₂ = z`). -/
theorem flagDefect_eq_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) : flagDefect X = 5 + toricG2 X := by
  have h := hX.twoFaceExcess_eq_of_finrank_eq_four h4
  have h' := hX.twoFaceExcess_eq_of_nine h4 h0 h1 h3
  simp only [vertexSurplus, facetSurplus, h0, h3] at h
  push_cast at h
  linarith

open Classical in
/-- The indicator `ι(K)` of the type of the triangular prism `Δ₂ × Δ₁`: `1` if `CombEquiv K Pr`,
`0` otherwise. -/
noncomputable def prismInd (K : Set E) : ℤ :=
  if CombEquiv K (simplexModel 2 ×ˢ simplexModel 1) then 1 else 0

private theorem prismInd_of_pos {K : Set E} (h : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) :
    prismInd K = 1 := by
  classical
  simp [prismInd, h]

/-- The prism indicator `ι(K)` vanishes off the type `Δ₂ × Δ₁`. -/
theorem prismInd_of_neg {K : Set E}
    (h : ¬ CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) : prismInd K = 0 := by
  classical
  simp [prismInd, h]

/-- **The two moment inequalities of one facet** (Steps 3-5): with `θ(K) = f₂(K) - f₀(K)` and
`ι(K) = 1` for a prism and `0` otherwise, `0 ≤ ι(K) + θ(K)` and `3 ι(K) ≤ Δ₂(K)`. A facet with
seven vertices has `θ = 1` (Step 4); one with at most six has `θ ≥ -1`, and `θ < 0` makes it a
prism; and `Δ₂ ≥ 0`, with `Δ₂ = 3` for a prism
(`CombEquiv.prism_faces`). -/
theorem facet_moment_bounds (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) (K : Face X) (hK : K.rank = 4) :
    0 ≤ prismInd (K : Set E) +
        ((f[(K : Set E), 3] : ℤ) - (extremePoints ℝ (K : Set E)).ncard) ∧
      3 * prismInd (K : Set E) ≤ twoFaceExcess (K : Set E) := by
  classical
  have hKpoly : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hK3 : finrank ℝ (vectorSpan ℝ (K : Set E)) = 3 :=
    K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have h7 := hX.ncard_extremePoints_facet_le_seven_of_nine h4 h0 h1 h3 K hK
  have hΔ := twoFaceExcess_nonneg hKpoly
  by_cases hP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)
  · obtain ⟨-, hv, -, hf, -, -, hΔ3⟩ := hP.prism_faces hKpoly
    rw [prismInd_of_pos hP]
    have hf' : f[(K : Set E), 3] = 5 := hf
    refine ⟨?_, by omega⟩
    rw [hv, hf']
    norm_num
  · rw [prismInd_of_neg hP]
    refine ⟨?_, by omega⟩
    rcases Nat.lt_or_ge (extremePoints ℝ (K : Set E)).ncard 7 with h6 | h6
    · have hlt : ¬ f[(K : Set E), 3] < (extremePoints ℝ (K : Set E)).ncard := fun hlt ↦
        hP (combEquiv_prism_of_natCard_facets_lt hKpoly hK3 (by omega) hlt)
      omega
    · have h := natCard_twoFaces_facet_of_seven hX h4 h0 h1 h3 K hK (by omega)
      have h' : f[(K : Set E), 3] = 8 := h
      omega

/-- The prisms among the facets, counted as the indicator sum over the facets. -/
theorem sum_ite_prism_eq [Fintype {R : Face X // R.rank = 4}] :
    ∑ R : {R : Face X // R.rank = 4}, prismInd ((R : Face X) : Set E) =
      (Nat.card {K : Face X // K.rank = 4 ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} : ℤ) := by
  classical
  simp only [prismInd]
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact_mod_cast Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun K : Face X ↦ K.rank = 4)
    fun K ↦ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1))

/-- **The forbidden nine theorem, Step 5**: the number `p` of prism facets satisfies `2 + g ≤ p` and
`3 p ≤ 10 + 2 g`. The facet moments sum to `∑ θ = (3 u - z) - (2 v - 2 e + 2 u) = -2 - g`
(`finsum_ridgeMoment_ridges` and `finsum_natCard_rank_three_ridges`) and `θ ≥ -1` with
equality only at a prism; and `∑ Δ₂(K) = 2 Δ₂(X) = 10 + 2 g` (`finsum_twoFaceExcess_ridges`) with
`Δ₂(K) ≥ 3` at a prism. -/
theorem prism_bounds_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    2 + toricG2 X ≤ (Nat.card {K : Face X // K.rank = 4 ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} : ℤ) ∧
      3 * (Nat.card {K : Face X // K.rank = 4 ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} : ℤ) ≤
          10 + 2 * toricG2 X := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  have hp := sum_ite_prism_eq (X := X)
  have hA : ∑ R : {R : Face X // R.rank = 4},
      (2 * ((f[((R : Face X) : Set E), 3] : ℤ) - 4) -
        (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) =
      3 * charge X - flagDefect X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_ridgeMoment_ridges h4
  have hB : ∑ R : {R : Face X // R.rank = 4}, ((f[((R : Face X) : Set E), 3] : ℤ) - 4) =
      2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_natCard_rank_three_ridges h4
  have hC : ∑ R : {R : Face X // R.rank = 4}, twoFaceExcess ((R : Face X) : Set E) =
      2 * twoFaceExcess X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_twoFaceExcess_ridges h4
  have hz := flagDefect_eq_of_nine hX h4 h0 h1 h3
  have hΔ := hX.twoFaceExcess_eq_of_nine h4 h0 h1 h3
  simp only [vertexSurplus, facetSurplus, charge, h0, h1, h3] at hA hB hz
  push_cast at hA hB
  have hs1 : 0 ≤ ∑ R : {R : Face X // R.rank = 4},
      (prismInd ((R : Face X) : Set E) +
        ((2 * ((f[((R : Face X) : Set E), 3] : ℤ) - 4) -
          (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) -
          ((f[((R : Face X) : Set E), 3] : ℤ) - 4))) := by
    refine Finset.sum_nonneg fun R _ ↦ ?_
    have := (facet_moment_bounds hX h4 h0 h1 h3 R.val R.property).1
    linarith
  have hs2 : 0 ≤ ∑ R : {R : Face X // R.rank = 4},
      (twoFaceExcess ((R : Face X) : Set E) -
        3 * prismInd ((R : Face X) : Set E)) :=
    Finset.sum_nonneg fun R _ ↦ sub_nonneg.2 (facet_moment_bounds hX h4 h0 h1 h3 R.val R.property).2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hA, hB] at hs1
  rw [Finset.sum_sub_distrib, hC, ← Finset.mul_sum, hp] at hs2
  constructor <;> push_cast at * <;> linarith

/-! ### Step 6: the squares and the prisms -/

/-- The faces of a face `K` of `X` with four vertices and rank `3` (the squares of `K`), as the
faces of `X` of the same kind below `K` (`Face.ofFace`). -/
private def squaresBelowEquiv (K : Face X) :
    {C : Face (K : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} ≃
      {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ C ≤ K} where
  toFun C := ⟨K.ofFace C.val, C.property.1, C.property.2, C.val.isFaceOf.isExtreme.subset⟩
  invFun C := ⟨⟨(C.val : Set E), C.val.isFaceOf.of_subset K.isFaceOf C.property.2.2⟩, C.property.1,
      C.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A prism facet `K` contains exactly three squares of `X` (`CombEquiv.prism_faces`). -/
theorem natCard_squares_below (hX : PolytopeSet X) (K : Face X)
    (hP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) :
    Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ C ≤ K} = 3 := by
  rw [← Nat.card_congr (squaresBelowEquiv K)]
  exact (hP.prism_faces (K.isFaceOf.polytopeSet hX)).2.2.2.2.2.1

/-- A face of rank `3` lies in at most two prism facets, since it lies in exactly two facets
(`natCard_facets_ge_ridge`). -/
private theorem natCard_prisms_above_le (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (C : Face X) (hC : C.rank = 3) :
    Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} ≤ 2 := by
  have := hX.finite_face
  have h := natCard_facets_ge_ridge hX (k := 2) (by omega) C hC
  rw [← h]
  exact Nat.card_le_card_of_injective (fun K ↦ ⟨K.val, K.property.2.1, K.property.1⟩)
    fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)

/-- The number of squares (faces of rank `3` with four vertices) is at most `Δ₂(X)`: every face of
rank `3` contributes `f₀ - 3 ≥ 0` and a square contributes `1`. -/
private theorem card_squares_le_twoFaceExcess (hX : PolytopeSet X) [Fintype (Face X)] :
    ((Finset.univ.filter fun C : Face X ↦
        C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4).card : ℤ) ≤ twoFaceExcess X := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hfs : twoFaceExcess X = ∑ C ∈ Finset.univ.filter fun C : Face X ↦ C.rank = 3,
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
    rw [twoFaceExcess, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (by simp) fun C : Face X ↦
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3)).symm
  rw [hfs]
  calc ((Finset.univ.filter fun C : Face X ↦
        C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4).card : ℤ)
      = ∑ C ∈ Finset.univ.filter fun C : Face X ↦
        C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4,
          (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun C hC ↦ ?_
        have := (Finset.mem_filter.1 hC).2.2
        rw [this]
        norm_num
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun C hC ↦ ?_) fun C hC _ ↦ ?_
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hC).2.1⟩
        · have := three_le_ncard_extremePoints_twoFace hX C (Finset.mem_filter.1 hC).2
          omega

/-- **The forbidden nine theorem, Step 6**: `3 p ≤ 5 + g + b`, where `b` is the number of squares
(faces
of rank `3` with four vertices) lying in at least two prism facets. Count the pairs (square, prism
containing it): there are `3 p` of them, as a prism contains three squares; a square lies in at
most two prisms, so the pairs number at most `n_sq + b`, and `n_sq ≤ Δ₂(X) = 5 + g`. -/
theorem three_mul_prisms_le_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    3 * (Nat.card {K : Face X // K.rank = 4 ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} : ℤ) ≤
      5 + toricG2 X + (Nat.card {C : Face X // C.rank = 3 ∧
        (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
          CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}} : ℤ) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set P : Finset (Face X) := Finset.univ.filter fun K ↦
    K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1) with hP
  set S : Finset (Face X) := Finset.univ.filter fun C ↦
    C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 with hS
  set T : Finset (Face X) := S.filter fun C ↦
    2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} with hT
  have hpc : Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hTc : Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext C
    simp [hT, hS, and_assoc]
  -- the pairs above a square and below a prism
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := P) (fun (C K : Face X) ↦ C ≤ K)
  have hbelow : ∀ K ∈ P, (S.bipartiteBelow (fun (C K : Face X) ↦ C ≤ K) K).card = 3 := by
    intro K hK
    obtain ⟨hK4, hKP⟩ := (Finset.mem_filter.1 hK).2
    rw [← natCard_squares_below hX K hKP, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext C
    simp [Finset.bipartiteBelow, hS, and_assoc]
  have habove : ∀ C ∈ S, (P.bipartiteAbove (fun (C K : Face X) ↦ C ≤ K) C).card ≤
      1 + if C ∈ T then 1 else 0 := by
    intro C hC
    have hC3 := (Finset.mem_filter.1 hC).2.1
    have hcard : (P.bipartiteAbove (fun (C K : Face X) ↦ C ≤ K) C).card =
        Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
          CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext K
      simp only [Finset.bipartiteAbove, hP, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hle := natCard_prisms_above_le hX h4 C hC3
    rw [hcard]
    split_ifs with hCT
    · omega
    · have : ¬ 2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
          CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} := fun h ↦
        hCT (Finset.mem_filter.2 ⟨hC, h⟩)
      omega
  have hsq := card_squares_le_twoFaceExcess hX
  have hΔ := hX.twoFaceExcess_eq_of_nine h4 h0 h1 h3
  have hlhs : ∑ C ∈ S, (P.bipartiteAbove (fun (C K : Face X) ↦ C ≤ K) C).card ≤
      S.card + T.card := by
    calc _ ≤ ∑ C ∈ S, (1 + if C ∈ T then 1 else 0) := Finset.sum_le_sum habove
      _ = S.card + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
          Nat.cast_id]
  have hrhs : ∑ K ∈ P, (S.bipartiteBelow (fun (C K : Face X) ↦ C ≤ K) K).card = 3 * P.card := by
    rw [Finset.sum_congr rfl hbelow, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hrhs] at hdc
  rw [hpc, hTc]
  have h3p : 3 * P.card ≤ S.card + T.card := hdc ▸ hlhs
  have : (3 * P.card : ℤ) ≤ S.card + T.card := by exact_mod_cast h3p
  linarith

end PolytopeSet

end KalaiD5
