/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.Geometry.PolygonLink
public import LeanPool.KalaiD5.LocalGeometry.FiveVertexSquare
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# Triangular interval support

Notation: `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. Let `C` be a face with exactly three facets
above it, and `R₁, R₂, R₃` ridges containing `C`.

* `PolytopeSet.exists_facet_le_le_of_natCard_facets_eq_three` (a): any two ridges `R, R'` above `C`
  lie in a common facet. Each ridge lies in exactly two facets
  (`Face.ncard_covers_eq_two_of_rank_add_two`), and both pairs sit inside the three facets above
  `C`, so they meet. The second clause of (a), that distinct ridges above `C` meet exactly in the
  vertices of `C`, is `Face.extremePoints_inter_eq_of_rank_eq_add_one`.
* `CentralAt.disjoint_neg_of_natCard_facets_eq_three` (b): for a five-polytope centred at `0`,
  `W = V(R₁) ∪ V(R₂) ∪ V(R₃)` contains no antipodal pair. A pair `w ∈ V(R_i)`, `-w ∈ V(R_j)` puts
  `w` and `-w` in the vertex set of a common proper facet, contradicting
  `CentralAt.disjoint_extremePoints_neg_of_isFaceOf`.
* `CentralAt.two_mul_sum_ncard_ridges_sub_le` (c): for distinct ridges,
  `2 (f₀ R₁ + f₀ R₂ + f₀ R₃ - 2 f₀ C) ≤ f₀ X`, by inclusion-exclusion with pairwise intersections
  `V(C)`, then `W ∪ -W ⊆ V(X)`. The comparison is in `ℤ`.
* `CentralAt.ncard_extremePoints_ridges_eq_five_of_square` (d): if `f₀ X = 16` and `f₀ C = 4`, two
  of three distinct ridges above `C` have five vertices. Each `V(C) ⊊ V(Rᵢ)` gives `f₀ Rᵢ ≥ 5`, and
  (c) bounds the sum by `16`.
* `CentralAt.exists_isQQSquare_of_natCard_facets_eq_three` (e): under the same two hypotheses, `C`
  is a QQ square of some facet `H`. `PolytopeSet.exists_polygonLink` gives exactly three ridges
  above `C`; (d) gives two five-vertex ones `Ra, Rb`, (a) a facet `H ⊇ Ra ∪ Rb`, and
  `Face.ncard_Ioo_eq_two` shows that `Ra, Rb` are the only faces strictly between `C` and `H`.
  Each is a square pyramid by `PolytopeSet.natCard_rank_three_eq_five_of_square`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **A common facet for two ridges** (triangle support (a)). If exactly three
facets contain a face `C` of corank three, any two ridges `R, R'` above `C` lie in a common
facet. -/
theorem exists_facet_le_le_of_natCard_facets_eq_three {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = d} = 3) {R R' : Face X} (hCR : C ≤ R)
    (hCR' : C ≤ R') (hR : R.rank + 1 = d) (hR' : R'.rank + 1 = d) :
    ∃ H : Face X, H.rank = d ∧ R ≤ H ∧ R' ≤ H := by
  have hXne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  have hT : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = d + 1 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hXne]
    exact congrArg (· + 1) hd
  set T : Set (Face X) := {H | C ≤ H ∧ H.rank = d} with hTdef
  have hTcard : T.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact hq
  have hTfin : T.Finite := Set.finite_of_ncard_pos (by omega)
  have hcov : ∀ {S : Face X}, C ≤ S → S.rank + 1 = d →
      {H : Face X | S < H ∧ H.rank = S.rank + 1}.ncard = 2 ∧
        {H : Face X | S < H ∧ H.rank = S.rank + 1} ⊆ T := fun {S} hCS hS ↦ by
    refine ⟨Face.ncard_covers_eq_two_of_rank_add_two hX S (by omega), fun H hH ↦ ?_⟩
    obtain ⟨hSH, hHr⟩ := hH
    exact ⟨hCS.trans hSH.le, by omega⟩
  obtain ⟨h2, hsub⟩ := hcov hCR hR
  obtain ⟨h2', hsub'⟩ := hcov hCR' hR'
  by_contra hno
  push Not at hno
  have hdisj : Disjoint {H : Face X | R < H ∧ H.rank = R.rank + 1}
      {H : Face X | R' < H ∧ H.rank = R'.rank + 1} := by
    rw [Set.disjoint_left]
    rintro H ⟨hRH, hr⟩ ⟨hRH', -⟩
    exact hno H (by omega) hRH.le hRH'.le
  have hfin : {H : Face X | R < H ∧ H.rank = R.rank + 1}.Finite :=
    hTfin.subset hsub
  have hfin' : {H : Face X | R' < H ∧ H.rank = R'.rank + 1}.Finite :=
    hTfin.subset hsub'
  have hun := Set.ncard_union_eq hdisj hfin hfin'
  have hle := Set.ncard_le_ncard (Set.union_subset hsub hsub') hTfin
  omega

end PolytopeSet

namespace CentralAt

private theorem finrank_vectorSpan_eq_five [FiniteDimensional ℝ E] {X : Set E} (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) : finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- **No antipodal pair in the support** (triangle support (b)). If exactly three
facets of a centred five-polytope contain a face `C` of rank `3`, the vertices `W` of any three
ridges `R₁, R₂, R₃ ⊇ C` contain no antipodal pair: `W` and `-W` are disjoint. -/
theorem disjoint_neg_of_natCard_facets_eq_three [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {C : Face X} (hC : C.rank = 3) (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} = 3)
    {R₁ R₂ R₃ : Face X} (h₁ : C ≤ R₁) (h₂ : C ≤ R₂) (h₃ : C ≤ R₃) (r₁ : R₁.rank = 4)
    (r₂ : R₂.rank = 4) (r₃ : R₃.rank = 4) :
    Disjoint (extremePoints ℝ (R₁ : Set E) ∪ extremePoints ℝ (R₂ : Set E) ∪
      extremePoints ℝ (R₃ : Set E))
      (-(extremePoints ℝ (R₁ : Set E) ∪ extremePoints ℝ (R₂ : Set E) ∪
        extremePoints ℝ (R₃ : Set E))) := by
  have hd := finrank_vectorSpan_eq_five hfull h5
  have hVe : ∀ K : Face X, extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
    fun K ↦ K.isFaceOf.extremePoints_eq
  have key : ∀ {R R' : Face X}, C ≤ R → C ≤ R' → R.rank = 4 → R'.rank = 4 →
      Disjoint (extremePoints ℝ (R : Set E)) (-extremePoints ℝ (R' : Set E)) := by
    intro R R' hCR hCR' hR hR'
    obtain ⟨H, hH, hRH, hR'H⟩ := hX.exists_facet_le_le_of_natCard_facets_eq_three hd
      (by omega) hq hCR hCR' (by omega) (by omega)
    have hne : (H : Set E) ≠ X :=
      H.coe_ne_of_rank_eq_finrank (by omega) (by omega)
    refine (hc.disjoint_extremePoints_neg_of_isFaceOf H.isFaceOf hne).mono ?_ ?_
    · change extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (H : Set E)
      rw [hVe H, hVe R]
      exact inter_subset_inter_left _ hRH
    · refine neg_subset_neg.2 ?_
      change extremePoints ℝ (R' : Set E) ⊆ extremePoints ℝ (H : Set E)
      rw [hVe H, hVe R']
      exact inter_subset_inter_left _ hR'H
  have row : ∀ {R : Face X}, C ≤ R → R.rank = 4 →
      Disjoint (extremePoints ℝ (R : Set E)) (-extremePoints ℝ (R₁ : Set E) ∪
        -extremePoints ℝ (R₂ : Set E) ∪ -extremePoints ℝ (R₃ : Set E)) := fun hCR hR ↦
    ((key hCR h₁ hR r₁).union_right (key hCR h₂ hR r₂)).union_right (key hCR h₃ hR r₃)
  rw [Set.union_neg, Set.union_neg]
  exact (((row h₁ r₁).union_left (row h₂ r₂))).union_left (row h₃ r₃)

/-- **The support bound** (triangle support (c)). In the situation of
`disjoint_neg_of_natCard_facets_eq_three`, for three distinct ridges `R₁, R₂, R₃` above `C`,
`2 (f₀ R₁ + f₀ R₂ + f₀ R₃ - 2 f₀ C) ≤ f₀ X`. -/
theorem two_mul_sum_ncard_ridges_sub_le [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {C : Face X} (hC : C.rank = 3) (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} = 3)
    {R₁ R₂ R₃ : Face X} (h₁ : C ≤ R₁) (h₂ : C ≤ R₂) (h₃ : C ≤ R₃) (r₁ : R₁.rank = 4)
    (r₂ : R₂.rank = 4) (r₃ : R₃.rank = 4) (h₁₂ : R₁ ≠ R₂) (h₁₃ : R₁ ≠ R₃) (h₂₃ : R₂ ≠ R₃) :
    2 * (((extremePoints ℝ (R₁ : Set E)).ncard : ℤ) + (extremePoints ℝ (R₂ : Set E)).ncard +
      (extremePoints ℝ (R₃ : Set E)).ncard - 2 * (extremePoints ℝ (C : Set E)).ncard) ≤
      (extremePoints ℝ X).ncard := by
  set W := extremePoints ℝ (R₁ : Set E) ∪ extremePoints ℝ (R₂ : Set E) ∪
    extremePoints ℝ (R₃ : Set E) with hW
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hV : ∀ K : Face X, extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ X := fun K ↦ by
    have : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [this]
    exact inter_subset_right
  have i12 := Face.extremePoints_inter_eq_of_rank_eq_add_one hX h₁ h₂ (by omega) (by omega) h₁₂
  have i13 := Face.extremePoints_inter_eq_of_rank_eq_add_one hX h₁ h₃ (by omega) (by omega) h₁₃
  have i23 := Face.extremePoints_inter_eq_of_rank_eq_add_one hX h₂ h₃ (by omega) (by omega) h₂₃
  have e12 := Set.ncard_union_add_ncard_inter _ _ (hfin R₁) (hfin R₂)
  have e3 := Set.ncard_union_add_ncard_inter _ _ ((hfin R₁).union (hfin R₂)) (hfin R₃)
  rw [Set.union_inter_distrib_right, i13, i23, union_self] at e3
  rw [i12] at e12
  rw [← hW] at e3
  have hWfin : W.Finite := ((hfin R₁).union (hfin R₂)).union (hfin R₃)
  have hdisj : Disjoint W (-W) :=
    disjoint_neg_of_natCard_facets_eq_three hX hfull hc h5 hC hq h₁ h₂ h₃ r₁ r₂ r₃
  have hun := Set.ncard_union_eq hdisj hWfin hWfin.neg
  rw [Set.ncard_neg] at hun
  have hsub : W ∪ -W ⊆ extremePoints ℝ X := by
    refine union_subset (union_subset (union_subset (hV R₁) (hV R₂)) (hV R₃)) ?_
    rw [← hc.neg_extremePoints]
    exact neg_subset_neg.2 (union_subset (union_subset (hV R₁) (hV R₂)) (hV R₃))
  have hle := Set.ncard_le_ncard hsub hX.extremePoints_finite
  omega

/-- A ridge `R ⊋ C` through a face `C` has strictly more vertices than `C`. -/
private theorem ncard_extremePoints_lt_of_lt {X : Set E} (hX : PolytopeSet X) {C R : Face X}
    (h : C < R) :
    (extremePoints ℝ (C : Set E)).ncard < (extremePoints ℝ (R : Set E)).ncard :=
  Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX h)
    ((R.isFaceOf.polytopeSet hX).extremePoints_finite)

/-- **Two five-vertex ridges** (triangle support (d)). In the situation of
`two_mul_sum_ncard_ridges_sub_le`, if `X` has sixteen vertices and `C` is a square, then two of the
three distinct ridges `R₁, R₂, R₃` above `C` have exactly five vertices. -/
theorem ncard_extremePoints_ridges_eq_five_of_square [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {C : Face X} (hC : C.rank = 3) (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} = 3)
    {R₁ R₂ R₃ : Face X} (h₁ : C ≤ R₁) (h₂ : C ≤ R₂) (h₃ : C ≤ R₃) (r₁ : R₁.rank = 4)
    (r₂ : R₂.rank = 4) (r₃ : R₃.rank = 4) (h16 : (extremePoints ℝ X).ncard = 16)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (h₁₂ : R₁ ≠ R₂) (h₁₃ : R₁ ≠ R₃)
    (h₂₃ : R₂ ≠ R₃) :
    ((extremePoints ℝ (R₁ : Set E)).ncard = 5 ∧ (extremePoints ℝ (R₂ : Set E)).ncard = 5) ∨
      ((extremePoints ℝ (R₁ : Set E)).ncard = 5 ∧ (extremePoints ℝ (R₃ : Set E)).ncard = 5) ∨
      ((extremePoints ℝ (R₂ : Set E)).ncard = 5 ∧ (extremePoints ℝ (R₃ : Set E)).ncard = 5) := by
  have hlt : ∀ {R : Face X}, C ≤ R → R.rank = 4 → 5 ≤ (extremePoints ℝ (R : Set E)).ncard :=
    fun {R} hCR hR ↦ by
      have hne : C ≠ R := fun h ↦ by rw [h] at hC; omega
      have := ncard_extremePoints_lt_of_lt hX (lt_of_le_of_ne hCR hne)
      omega
  have g₁ := hlt h₁ r₁
  have g₂ := hlt h₂ r₂
  have g₃ := hlt h₃ r₃
  have hsum := two_mul_sum_ncard_ridges_sub_le hX hfull hc h5 hC hq h₁ h₂ h₃ r₁ r₂ r₃ h₁₂ h₁₃ h₂₃
  rw [h16, hC4] at hsum
  omega

/-- A five-vertex ridge `G` through a square `C` has five `2`-faces, so is a square pyramid. -/
private theorem natCard_rank_three_eq_five_of_ridge {X : Set E} (hX : PolytopeSet X)
    {C G : Face X} (hC : C.rank = 3) (hCG : C ≤ G) (hG : G.rank = 4)
    (hG5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    Nat.card {K : Face (G : Set E) // K.rank = 3} = 5 := by
  obtain ⟨B, hB⟩ := Face.exists_ofFace_eq G C hCG
  have hBc : (B : Set E) = C := by rw [← hB]; rfl
  exact (G.isFaceOf.polytopeSet hX).natCard_rank_three_eq_five_of_square
    (Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG) hG5
    (B := B) (by rw [← hC, ← hB]; rfl) (by rw [hBc]; exact hC4)

/-- **A QQ square at a triangular link** (triangle support (e)). If exactly three
facets of a centred five-polytope `X` with sixteen vertices contain a square `C`, then `C` is a QQ
square of some facet `H` of `X`. -/
theorem exists_isQQSquare_of_natCard_facets_eq_three [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {C : Face X} (hC : C.rank = 3) (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} = 3)
    (h16 : (extremePoints ℝ X).ncard = 16) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) :
    ∃ H : Face X, H.rank = 5 ∧ ∃ C' : Face (H : Set E), (C' : Set E) = C ∧ C'.IsQQSquare := by
  have hd := finrank_vectorSpan_eq_five hfull h5
  -- the three ridges above `C`
  obtain ⟨-, hrc, -⟩ := hX.exists_polygonLink hd (C := C) (by omega)
  have hRcard : {R : Face X | C ≤ R ∧ R.rank + 1 = 5}.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact hrc.trans hq
  obtain ⟨R₁, R₂, R₃, h₁₂, h₁₃, h₂₃, hset⟩ := Set.ncard_eq_three.1 hRcard
  have hmem : ∀ R ∈ ({R₁, R₂, R₃} : Set (Face X)), C ≤ R ∧ R.rank = 4 := fun R hR ↦ by
    rw [← hset] at hR
    exact ⟨hR.1, by have := hR.2; omega⟩
  obtain ⟨c₁, r₁⟩ := hmem R₁ (by simp)
  obtain ⟨c₂, r₂⟩ := hmem R₂ (by simp)
  obtain ⟨c₃, r₃⟩ := hmem R₃ (by simp)
  have hd5 := ncard_extremePoints_ridges_eq_five_of_square hX hfull hc h5 hC hq c₁ c₂ c₃ r₁ r₂ r₃
    h16 hC4 h₁₂ h₁₃ h₂₃
  -- two distinct five-vertex ridges `Ra, Rb`
  obtain ⟨Ra, Rb, hRa, hRb, rRa, rRb, hRab, hfa, hfb⟩ : ∃ Ra Rb : Face X, C ≤ Ra ∧ C ≤ Rb ∧
      Ra.rank = 4 ∧ Rb.rank = 4 ∧ Ra ≠ Rb ∧ (extremePoints ℝ (Ra : Set E)).ncard = 5 ∧
      (extremePoints ℝ (Rb : Set E)).ncard = 5 := by
    rcases hd5 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨R₁, R₂, c₁, c₂, r₁, r₂, h₁₂, a, b⟩
    · exact ⟨R₁, R₃, c₁, c₃, r₁, r₃, h₁₃, a, b⟩
    · exact ⟨R₂, R₃, c₂, c₃, r₂, r₃, h₂₃, a, b⟩
  obtain ⟨H, hH, hRaH, hRbH⟩ := hX.exists_facet_le_le_of_natCard_facets_eq_three hd (by omega) hq
    hRa hRb (by omega) (by omega)
  have hCH : C ≤ H := hRa.trans hRaH
  have hIoo := Face.ncard_Ioo_eq_two hX hCH (by omega)
  have hmemI : ∀ {R : Face X}, C ≤ R → R ≤ H → R.rank = 4 → R ∈ Set.Ioo C H := fun {R} h1 h2 hr ↦
    ⟨lt_of_le_of_ne h1 fun h ↦ by rw [← h] at hr; omega,
      lt_of_le_of_ne h2 fun h ↦ by rw [h] at hr; omega⟩
  have hIoo2 : Set.Ioo C H = {Ra, Rb} := by
    have hsub : ({Ra, Rb} : Set (Face X)) ⊆ Set.Ioo C H := by
      intro z hz
      rcases hz with rfl | rfl
      exacts [hmemI hRa hRaH rRa, hmemI hRb hRbH rRb]
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_of_ncard_pos (by omega))).symm
    rw [hIoo.1, Set.ncard_pair hRab]
  refine ⟨H, hH, ?_⟩
  obtain ⟨C', hC'⟩ := Face.exists_ofFace_eq H C (fun p hp ↦ (hCH : (C : Set E) ⊆ H) hp)
  have hC'c : (C' : Set E) = C := by rw [← hC']; rfl
  refine ⟨C', hC'c, ?_, ?_, ?_⟩
  · rw [← hC, ← hC']; rfl
  · rw [hC'c]; exact hC4
  intro G hG hC'G
  have hCG : C ≤ H.ofFace G := by
    rw [← hC']; exact hC'G
  have hGH : H.ofFace G ≤ H := fun p hp ↦ G.isFaceOf.isExtreme.subset hp
  have hG' : H.ofFace G ∈ Set.Ioo C H := hmemI hCG hGH (by rw [Face.rank_ofFace]; exact hG)
  rw [hIoo2] at hG'
  have hfG : (extremePoints ℝ ((H.ofFace G : Face X) : Set E)).ncard = 5 := by
    rcases hG' with h | h
    · rw [h]; exact hfa
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact hfb
  exact ⟨hfG, natCard_rank_three_eq_five_of_ridge hX hC hCG (by simpa using hG) hfG hC4⟩

end CentralAt

end KalaiD5
