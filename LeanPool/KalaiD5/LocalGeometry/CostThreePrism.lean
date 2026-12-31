/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.Endpoints.WeightedLinks
public import LeanPool.KalaiD5.Geometry.Pyramid
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.LocalGeometry.SquareCostNonneg
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder

/-!
# Cost three: charges two and three

* `PolytopeSet.facetSurplus_le_three_of_charge_eq_two`: a nonpyramidal four-polytope with eight
  vertices, charge `2` and square cost `3` has facet surplus `e ≤ 3`.
* `CentralAt.facetSurplus_le_three_of_charge_eq_three`: the same for a nonpyramidal facet with
  eight vertices, charge `3` and square cost `3` of a centrally symmetric five-polytope with at
  most sixteen facets.

Charge two: `v = 3` and `κ = 3 (u + g - 2)` give `g = 1`, then `s = Δ₂ = g + 6 - u = 5`; at every
facet `K`, `3 (f₂(K) - f₀(K)) + s(K) ≥ 0` (a prism at `f₂ < f₀`); summing with
`∑_K (f₂(K) - f₀(K)) = 2u - v - e - g` and `∑_K s(K) = 2 s` gives `-3 e + 2 s ≥ 0`. Charge
three: `κ = 3 (1 + g)` gives
`g = 0`, then `f₁ = 19` and `s = 3`. A prism facet contains all three squares, and two prism
facets would meet in one square, so at most one facet `R` is a prism and `∑_K θ(K) = 3 - e ≥ -1`.
At `e = 4`, `CentralAt.exists_complementary_tetrahedra` gives two pairs of complementary tetrahedra
with no common member; each tetrahedron meets `R` in one of the two triangles of `R`, so both
vertices outside `R` are adjacent to all six vertices of `R`, and `f₁ ≥ 9 + 12 = 21`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- A polytope of dimension `4` has rank `5` as a face of itself. -/
private theorem rank_top_eq_five {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [vectorSpan_empty, finrank_bot] at h4
    omega
  · rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
    exact congrArg (· + 1) h4

/-- The cost three lemma, charge two, the local inequality: at every facet `K` of `X`,
`3 (f₂(K) - f₀(K)) + s(K) ≥ 0`. By the ridge moment `f₀(K) ≤ f₂(K) + 1` (as `f₀(K) ≤ 6`), and at
`f₂(K) < f₀(K)` the facet is a prism with `f₂ - f₀ = -1` and three squares. -/
private theorem three_mul_sub_add_squareCount_nonneg {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (extremePoints ℝ X).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) {K : Face X} (hK : K.rank = 4) :
    0 ≤ 3 * ((Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) -
      (extremePoints ℝ (K : Set E)).ncard) + squareCount (K : Set E) := by
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (K : Set E)) = 3 :=
    K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have h6 := ncard_extremePoints_facet_le_six hX h4 hn8 hnp hK
  have hsq : (0 : ℤ) ≤ squareCount (K : Set E) := Int.natCast_nonneg _
  by_cases hlt : Nat.card {G : Face (K : Set E) // G.rank = 3} <
      (extremePoints ℝ (K : Set E)).ncard
  · have hle := hKp.ncard_extremePoints_le_natCard_facets_add_one h3 h6
    obtain ⟨-, -, -, -, -, h3sq, -⟩ :=
      CombEquiv.prism_faces hKp (hKp.combEquiv_prism_of_natCard_facets_lt h3 h6 hlt)
    have : squareCount (K : Set E) = 3 := by rw [squareCount, h3sq]; rfl
    omega
  · omega

/-- The facets of `X` above a square `C` of `X` number two. -/
private theorem natCard_facets_above_eq_two {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (C : Face X) (hC : C.rank = 3) :
    Nat.card {F : Face X // C ≤ F ∧ F.rank = 4} = 2 := by
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [hC, rank_top_eq_five hX h4])
  rw [← h2, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ ?_)
  rw [hC]
  refine ⟨fun ⟨h, hr⟩ ↦ ⟨lt_of_le_of_ne h fun e ↦ ?_, hr⟩, fun ⟨h, hr⟩ ↦ ⟨h.le, hr⟩⟩
  rw [e] at hC
  omega

end PolytopeSet

/-- **The cost three lemma, charge two**: a four-polytope `X` with eight vertices that is not a
pyramid, with charge `u(X) = 2` and square cost `κ(X) = 3`, has facet surplus `e(X) ≤ 3`. -/
theorem PolytopeSet.facetSurplus_le_three_of_charge_eq_two {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (extremePoints ℝ X).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) (hu : charge X = 2)
    (hκ : squareCost X = 3) : facetSurplus X ≤ 3 := by
  have := hX.finite_face
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  have hg : toricG2 X = 1 := by
    have := hX.squareCost_eq_of_vertexSurplus_eq_three h4 hv (by omega) (by omega) hnp
    omega
  have hch : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * 8 := by
    rw [charge, hn8]
    rfl
  obtain ⟨-, -, -, hs, hΔ⟩ := hX.squareWeight_eq_of_eight h4 hn8 (by omega) hnp
  have hs5 : squareCount X = 5 := by omega
  have hθ := hX.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hsc := hX.finsum_squareCount_faces 4
  have hrhs : ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
      (Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 4} : ℤ) = 2 * squareCount X := by
    rw [finsum_congr fun C ↦ by rw [natCard_facets_above_eq_two hX h4 C.val C.property.1]]
    have := Fintype.ofFinite {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      squareCount]
    simp [mul_comm]
  have hnn : 0 ≤ ∑ᶠ K : {K : Face X // K.rank = 4},
      (3 * ((Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard) + squareCount (K.val : Set E)) :=
    finsum_nonneg fun K ↦ three_mul_sub_add_squareCount_nonneg hX h4 hn8 hnp K.property
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum, hθ,
    hsc, hrhs] at hnn
  simp only [facetSurplus] at *
  omega

/-! ### Charge three: the prism step -/

namespace PolytopeSet

/-- Of three triangles of a prism `R` (faces of rank `3` with three vertices), the third equals
one of the first two if those differ: `R` has five faces of rank `3`, three of them squares. -/
private theorem eq_or_eq_of_prism_triangles {R : Set E} (hR : PolytopeSet R)
    (hP : CombEquiv R (simplexModel 2 ×ˢ simplexModel 1)) {C₁ C₂ C₃ : Face R}
    (h₁ : C₁.rank = 3 ∧ (extremePoints ℝ (C₁ : Set E)).ncard = 3)
    (h₂ : C₂.rank = 3 ∧ (extremePoints ℝ (C₂ : Set E)).ncard = 3)
    (h₃ : C₃.rank = 3 ∧ (extremePoints ℝ (C₃ : Set E)).ncard = 3) (h₁₂ : C₁ ≠ C₂) :
    C₃ = C₁ ∨ C₃ = C₂ := by
  classical
  obtain ⟨-, -, -, h5, -, h3, -⟩ := hP.prism_faces hR
  have := hR.finite_face
  let _ : Fintype (Face R) := Fintype.ofFinite _
  by_contra h'
  have h := not_or.1 h'
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h5 h3
  have hsub : ({C₁, C₂, C₃} : Finset (Face R)) ∪
      Finset.univ.filter (fun C : Face R ↦ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4) ⊆
      Finset.univ.filter (fun C : Face R ↦ C.rank = 3) := by
    intro C hC
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hC ⊢
    rcases hC with (rfl | rfl | rfl) | hC
    exacts [h₁.1, h₂.1, h₃.1, hC.1]
  have hdisj : Disjoint ({C₁, C₂, C₃} : Finset (Face R))
      (Finset.univ.filter fun C : Face R ↦ C.rank = 3 ∧
        (extremePoints ℝ (C : Set E)).ncard = 4) := by
    rw [Finset.disjoint_left]
    intro C hC hCs
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hC hCs
    rcases hC with rfl | rfl | rfl <;> omega
  have hc3 : ({C₁, C₂, C₃} : Finset (Face R)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h.2)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h₁₂, Ne.symm h.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc3, h3, h5] at this
  omega

/-- With three squares, a prism facet `K` of `Y` contains every square of `Y`: its own three
squares are squares of `Y`. -/
private theorem le_of_combEquiv_prism {Y : Set E} (hY : PolytopeSet Y) (hs : squareCount Y = 3)
    {K : Face Y} (hK : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) {C : Face Y}
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) : C ≤ K := by
  have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hY
  obtain ⟨-, -, -, -, -, h3, -⟩ := hK.prism_faces hKP
  have := hY.finite_face
  let f : {D : Face (K : Set E) // D.rank = 3 ∧ (extremePoints ℝ (D : Set E)).ncard = 4} →
      {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} :=
    fun D ↦ ⟨K.ofFace D.val, D.property⟩
  have hf : Function.Injective f := fun D D' h ↦
    Subtype.ext (SetLike.coe_injective (congrArg (fun C ↦ ((Subtype.val C : Face Y) : Set E)) h))
  have hcard : Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} ≤
      Nat.card {D : Face (K : Set E) // D.rank = 3 ∧ (extremePoints ℝ (D : Set E)).ncard = 4} := by
    rw [h3]
    unfold squareCount at hs
    omega
  obtain ⟨D, hD⟩ := (hf.bijective_of_nat_card_le hcard).2 ⟨C, hC, hC4⟩
  have hCD : (C : Set E) = D.val := by
    rw [← congrArg (fun C ↦ ((Subtype.val C : Face Y) : Set E)) hD]
    rfl
  intro z hz
  rw [← SetLike.mem_coe, hCD] at hz
  exact D.val.isFaceOf.isExtreme.subset hz

/-- With three squares, `Y` has at most one prism facet (the cost three lemma, charge three): two
prism facets `K ≠ K'` would both contain all three squares, but meet in one of them (F1). -/
private theorem eq_of_combEquiv_prism {Y : Set E} (hY : PolytopeSet Y) (hs : squareCount Y = 3)
    {K K' : Face Y} (hK : K.rank = 4) (hK' : K'.rank = 4)
    (hKp : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hK'p : CombEquiv (K' : Set E) (simplexModel 2 ×ˢ simplexModel 1)) : K = K' := by
  by_contra hne
  have := hY.finite_face
  have h3 : 1 < Nat.card {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} := by
    unfold squareCount at hs
    omega
  have := Finite.one_lt_card_iff_nontrivial.1 h3
  obtain ⟨⟨C₀, hC₀⟩, ⟨C₁, hC₁⟩, h01⟩ := exists_pair_ne
    {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have hI := Face.coe_inter_eq_of_rank_eq_add_one hY (le_of_combEquiv_prism hY hs hKp hC₀.1 hC₀.2)
    (le_of_combEquiv_prism hY hs hK'p hC₀.1 hC₀.2) (by rw [hK, hC₀.1]) (by rw [hK', hC₀.1]) hne
  have hle : C₁ ≤ C₀ := fun z hz ↦ by
    rw [← SetLike.mem_coe, ← hI]
    exact ⟨le_of_combEquiv_prism hY hs hKp hC₁.1 hC₁.2 hz,
      le_of_combEquiv_prism hY hs hK'p hC₁.1 hC₁.2 hz⟩
  have heq := hle.lt_or_eq.resolve_left fun hlt ↦ by
    have := Face.rank_strictMono hY hlt
    omega
  exact h01 (Subtype.ext heq.symm)

/-- A pair `(A, A')` of complementary tetrahedra of `Y`: faces of rank `4` with four vertices
each, whose vertex sets partition `V(Y)` (the conjuncts of
`CentralAt.exists_complementary_tetrahedra` other than the neighbour). -/
private def IsTetraPair (Y : Set E) (A A' : Face Y) : Prop :=
  A.rank = 4 ∧ A'.rank = 4 ∧ (extremePoints ℝ (A : Set E)).ncard = 4 ∧
    (extremePoints ℝ (A' : Set E)).ncard = 4 ∧
    Disjoint (extremePoints ℝ (A : Set E)) (extremePoints ℝ (A' : Set E)) ∧
    extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (A' : Set E) = extremePoints ℝ Y

/-- The two members of a pair of complementary tetrahedra may be exchanged. -/
private theorem isTetraPair_symm {Y : Set E} {A A' : Face Y} (h : IsTetraPair Y A A') :
    IsTetraPair Y A' A := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h4, h3, h5.symm, by rw [union_comm]; exact h6⟩

/-- Two distinct vertices of a tetrahedral facet `A` of `Y` span an edge of `Y`
(the simplex face count corollary; the first tetrahedral lemma, Step 1 (T)). -/
private theorem isEdge_of_mem_tetrahedron {Y : Set E} (hY : PolytopeSet Y) {A : Face Y}
    (hA : A.rank = 4) (hA4 : (extremePoints ℝ (A : Set E)).ncard = 4) {x y : E}
    (hx : x ∈ extremePoints ℝ (A : Set E)) (hy : y ∈ extremePoints ℝ (A : Set E)) (hxy : x ≠ y) :
    IsEdge Y x y := by
  have hAP : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hY
  obtain ⟨G, hG, hseg⟩ := hAP.isEdge_of_ncard_extremePoints_eq
    (by rw [hA4, A.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hA]) hx hy hxy
  exact ⟨A.ofFace G, hG, hseg⟩

/-- A tetrahedral facet `B` of `Y` shares at most three vertices with a facet `R` with six
vertices: otherwise `V(B) ⊆ R`, so `B ⊆ R` and `B = R`, having the same rank. -/
private theorem ncard_inter_le_three {Y : Set E} (hY : PolytopeSet Y) {B R : Face Y}
    (hB : B.rank = 4) (hB4 : (extremePoints ℝ (B : Set E)).ncard = 4) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    (extremePoints ℝ (B : Set E) ∩ extremePoints ℝ (R : Set E)).ncard ≤ 3 := by
  by_contra h
  have hBP : PolytopeSet (B : Set E) := B.isFaceOf.polytopeSet hY
  have heq : extremePoints ℝ (B : Set E) ∩ extremePoints ℝ (R : Set E) =
      extremePoints ℝ (B : Set E) :=
    Set.eq_of_subset_of_ncard_le inter_subset_left (by omega) hBP.extremePoints_finite
  have hsub : extremePoints ℝ (B : Set E) ⊆ (R : Set E) := fun z hz ↦ by
    rw [← heq] at hz
    exact extremePoints_subset hz.2
  have hle : B ≤ R := by
    have := convexHull_min hsub R.isFaceOf.convex
    rw [hBP.convexHull_extremePoints] at this
    exact SetLike.coe_subset_coe.1 this
  rcases hle.lt_or_eq with hlt | rfl
  · have := Face.rank_strictMono hY hlt
    omega
  · omega

/-- The vertices of a face `R` of `Y` are vertices of `Y`. -/
private theorem extremePoints_face_subset {Y : Set E} (R : Face Y) :
    extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ Y := fun z hz ↦
  ((Set.ext_iff.1 R.isFaceOf.extremePoints_eq z).1 hz).2

/-- In a pair `(A, A')` of complementary tetrahedra, `A` shares exactly three vertices with a
facet `R` with six vertices: both share at most three, and together all six. -/
private theorem ncard_inter_eq_three {Y : Set E} (hY : PolytopeSet Y) {A A' R : Face Y}
    (h : IsTetraPair Y A A') (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    (extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E)).ncard = 3 := by
  obtain ⟨hA, hA', hA4, hA'4, hd, hu⟩ := h
  have h1 := ncard_inter_le_three hY hA hA4 hR hR6
  have h2 := ncard_inter_le_three hY hA' hA'4 hR hR6
  have hcov : extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E) ∪
      extremePoints ℝ (A' : Set E) ∩ extremePoints ℝ (R : Set E) =
      extremePoints ℝ (R : Set E) := by
    rw [← union_inter_distrib_right, hu, inter_eq_right.2 (extremePoints_face_subset R)]
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hY
  have hfin := hRP.extremePoints_finite
  have := Set.ncard_union_eq (hd.mono inter_subset_left inter_subset_left)
    (hfin.subset inter_subset_right) (hfin.subset inter_subset_right)
  rw [hcov, hR6] at this
  omega

/-- A tetrahedral facet `A` sharing three vertices with a facet `R` meets it in a triangle `C` of
`R` with `V(C) = V(A) ∩ V(R)`. -/
private theorem exists_triangle {Y : Set E} (hY : PolytopeSet Y) {A R : Face Y}
    (hA : A.rank = 4) (hA4 : (extremePoints ℝ (A : Set E)).ncard = 4)
    (h3 : (extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E)).ncard = 3) :
    ∃ C : Face (R : Set E), C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3 ∧
      extremePoints ℝ (C : Set E) = extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E) := by
  have hI : IsFaceOf ((A : Set E) ∩ R) Y := A.isFaceOf.inter R.isFaceOf
  have hV : extremePoints ℝ ((A : Set E) ∩ R) =
      extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E) :=
    A.isFaceOf.extremePoints_inter R.isFaceOf
  let G : Face (A : Set E) := ⟨(A : Set E) ∩ R, hI.of_subset A.isFaceOf inter_subset_left⟩
  have hAP : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hY
  have hG := hAP.ncard_extremePoints_face_eq_rank
    (by rw [hA4, A.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hA]) G
  have hG3 : (extremePoints ℝ ((A : Set E) ∩ R)).ncard = 3 := by rw [hV, h3]
  refine ⟨⟨(A : Set E) ∩ R, hI.of_subset R.isFaceOf inter_subset_right⟩, ?_, hG3, hV⟩
  change G.rank = 3
  rw [← hG]
  exact hG3

/-- In a pair `(A, A')` of complementary tetrahedra, a vertex `x ∈ A` outside a facet `R` with six
vertices is the only vertex of `A` outside `R`. -/
private theorem diff_eq_singleton {Y : Set E} (hY : PolytopeSet Y) {A A' R : Face Y}
    (h : IsTetraPair Y A A') (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    {x : E} (hxA : x ∈ extremePoints ℝ (A : Set E)) (hxR : x ∉ (R : Set E)) :
    extremePoints ℝ (A : Set E) \ extremePoints ℝ (R : Set E) = {x} := by
  have h3 := ncard_inter_eq_three hY h hR hR6
  have hA4 := h.2.2.1
  have hAP : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hY
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (A : Set E))
    (extremePoints ℝ (R : Set E)) hAP.extremePoints_finite
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1
    (show (extremePoints ℝ (A : Set E) \ extremePoints ℝ (R : Set E)).ncard = 1 by omega)
  have hx : x ∈ extremePoints ℝ (A : Set E) \ extremePoints ℝ (R : Set E) :=
    ⟨hxA, fun h ↦ hxR (extremePoints_subset h)⟩
  rw [ha] at hx ⊢
  rw [mem_singleton_iff.1 hx]

/-- The cost three lemma, charge three, (i)-(iii): let `R` be a prism facet of `Y` and `(A, A')`,
`(B, B')` pairs of complementary tetrahedra with `A ≠ B`. A vertex `x ∈ A ∩ B` outside `R` is
adjacent to every vertex `w` of `R`. Otherwise `w ∈ A' ∩ B'`; then `A ∩ R`, `A' ∩ R` and `B ∩ R`
are triangles of `R`, the first two different, so `B ∩ R = A ∩ R`, and `V(A) = V(B)`. -/
private theorem isEdge_of_isTetraPair {Y : Set E} (hY : PolytopeSet Y) {R A A' B B' : Face Y}
    (hR : R.rank = 4) (hRp : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hA : IsTetraPair Y A A') (hB : IsTetraPair Y B B') (hAB : A ≠ B) {x w : E}
    (hxA : x ∈ extremePoints ℝ (A : Set E)) (hxB : x ∈ extremePoints ℝ (B : Set E))
    (hxR : x ∉ (R : Set E)) (hw : w ∈ extremePoints ℝ (R : Set E)) : IsEdge Y x w := by
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hY
  obtain ⟨-, hR6, -, -, -, -, -⟩ := hRp.prism_faces hRP
  have hxw : x ≠ w := fun h ↦ hxR (h ▸ extremePoints_subset hw)
  by_cases hwA : w ∈ extremePoints ℝ (A : Set E)
  · exact isEdge_of_mem_tetrahedron hY hA.1 hA.2.2.1 hxA hwA hxw
  by_cases hwB : w ∈ extremePoints ℝ (B : Set E)
  · exact isEdge_of_mem_tetrahedron hY hB.1 hB.2.2.1 hxB hwB hxw
  exfalso
  have hwY := extremePoints_face_subset R hw
  have hwA' : w ∈ extremePoints ℝ (A' : Set E) := by
    rw [← hA.2.2.2.2.2] at hwY
    exact hwY.resolve_left hwA
  obtain ⟨CA, hCA, hCA3, hVA⟩ :=
    exists_triangle hY hA.1 hA.2.2.1 (ncard_inter_eq_three hY hA hR hR6)
  obtain ⟨CA', hCA', hCA'3, hVA'⟩ := exists_triangle hY hA.2.1 hA.2.2.2.1
    (ncard_inter_eq_three hY (isTetraPair_symm hA) hR hR6)
  obtain ⟨CB, hCB, hCB3, hVB⟩ :=
    exists_triangle hY hB.1 hB.2.2.1 (ncard_inter_eq_three hY hB hR hR6)
  have hwCA' : w ∈ extremePoints ℝ (CA' : Set E) := by
    rw [hVA']
    exact ⟨hwA', hw⟩
  have h1 : CA ≠ CA' := fun h ↦ by
    rw [← h, hVA] at hwCA'
    exact hwA hwCA'.1
  have h2 : CB ≠ CA' := fun h ↦ by
    rw [← h, hVB] at hwCA'
    exact hwB hwCA'.1
  have h3 := (eq_or_eq_of_prism_triangles hRP hRp ⟨hCA, hCA3⟩ ⟨hCA', hCA'3⟩ ⟨hCB, hCB3⟩
    h1).resolve_right h2
  have hinter : extremePoints ℝ (B : Set E) ∩ extremePoints ℝ (R : Set E) =
      extremePoints ℝ (A : Set E) ∩ extremePoints ℝ (R : Set E) := by
    rw [← hVA, ← hVB, h3]
  have hV : extremePoints ℝ (A : Set E) = extremePoints ℝ (B : Set E) := by
    rw [← Set.inter_union_sdiff (extremePoints ℝ (A : Set E)) (extremePoints ℝ (R : Set E)),
      ← Set.inter_union_sdiff (extremePoints ℝ (B : Set E)) (extremePoints ℝ (R : Set E)), hinter,
      diff_eq_singleton hY hA hR hR6 hxA hxR, diff_eq_singleton hY hB hR hR6 hxB hxR]
  have hAP : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hY
  exact hAB (SetLike.coe_injective (hAP.eq_of_extremePoints_eq (B.isFaceOf.polytopeSet hY) hV))

/-- The cost three lemma, charge three, (iii): if both vertices of `Y` outside a prism facet `R` are
adjacent to all six vertices of `R`, then `Y` has at least `9 + 12 = 21` edges; counted as ordered
pairs (`ncard_isEdge_pairs`), `18 + 24 ≤ 2 f₁(Y)`. -/
private theorem twentyone_le_natCard_edges {Y : Set E} (hY : PolytopeSet Y)
    (h8 : (extremePoints ℝ Y).ncard = 8) {R : Face Y}
    (hRp : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (h : ∀ x ∈ extremePoints ℝ Y \ extremePoints ℝ (R : Set E),
      ∀ w ∈ extremePoints ℝ (R : Set E), IsEdge Y x w) :
    21 ≤ Nat.card {K : Face Y // K.rank = 2} := by
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hY
  obtain ⟨-, hR6, hR9, -, -, -, -⟩ := hRp.prism_faces hRP
  have hfR := hRP.extremePoints_finite
  have hVR := extremePoints_face_subset R
  set VR := extremePoints ℝ (R : Set E)
  set O := extremePoints ℝ Y \ VR
  have hfO : O.Finite := hY.extremePoints_finite.sdiff
  have hO : O.ncard = 2 := by rw [Set.ncard_sdiff hVR hfR, h8, hR6]
  have hEY := ncard_isEdge_pairs hY
  have hER := ncard_isEdge_pairs hRP
  rw [hR9] at hER
  have hfin : {p : E × E | IsEdge Y p.1 p.2}.Finite :=
    (hY.extremePoints_finite.prod hY.extremePoints_finite).subset fun p hp ↦
      ⟨(IsEdge.symm hp).mem_extremePoints_right, IsEdge.mem_extremePoints_right hp⟩
  have hS : (O ×ˢ VR ∪ VR ×ˢ O).ncard = 24 := by
    rw [Set.ncard_union_eq (Set.disjoint_prod.2 (Or.inl disjoint_sdiff_left)) (hfO.prod hfR)
      (hfR.prod hfO), Set.ncard_prod, Set.ncard_prod, hO, hR6]
  have hsub : {p : E × E | IsEdge (R : Set E) p.1 p.2} ∪ (O ×ˢ VR ∪ VR ×ˢ O) ⊆
      {p : E × E | IsEdge Y p.1 p.2} := by
    rintro ⟨y, z⟩ (⟨G, hG, hseg⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩)
    · exact ⟨R.ofFace G, hG, hseg⟩
    · exact h y hy z hz
    · exact (h z hz y hy).symm
  have hdisj : Disjoint {p : E × E | IsEdge (R : Set E) p.1 p.2} (O ×ˢ VR ∪ VR ×ˢ O) := by
    rw [Set.disjoint_left]
    rintro ⟨y, z⟩ hyz hyzS
    rcases hyzS with ⟨hy, -⟩ | ⟨-, hz⟩
    · exact hy.2 (IsEdge.symm hyz).mem_extremePoints_right
    · exact hz.2 (IsEdge.mem_extremePoints_right hyz)
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq hdisj (hfin.subset (subset_union_left.trans hsub))
    (hfin.subset (subset_union_right.trans hsub)), hS, hER, hEY] at this
  omega

end PolytopeSet

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The cost three lemma, charge three**: let `X` be a centrally symmetric five-polytope with
centre
`0` and at most sixteen facets. A facet `F` of `X` with eight vertices that is not a pyramid, with
charge `u(F) = 3` and square cost `κ(F) = 3`, has facet surplus `e(F) ≤ 3`. -/
theorem CentralAt.facetSurplus_le_three_of_charge_eq_three {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hm : fv X 5 ≤ 16)
    {F : Face X} (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hu : charge (F : Set E) = 3) (hκ : squareCost (F : Set E) = 3) :
    facetSurplus (F : Set E) ≤ 3 := by
  classical
  have hY : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have := hY.finite_face
  -- `κ = 3 (1 + g)` gives `g = 0`; `f₁ = 19` and `s = 3`
  have hv : vertexSurplus (F : Set E) = 3 := by simp [vertexSurplus, h8]
  have hg : toricG2 (F : Set E) = 0 := by
    have := hY.squareCost_eq_of_vertexSurplus_eq_three h4 hv (by omega) (by omega) hnp
    omega
  have hch : charge (F : Set E) =
      (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) - 2 * 8 := by
    rw [charge, h8]
    rfl
  have h19 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 19 := by omega
  obtain ⟨-, -, -, hs, hΔ⟩ := hY.squareWeight_eq_of_eight h4 h8 h19.le hnp
  have hs3 : squareCount (F : Set E) = 3 := by omega
  -- the ridge moments `θ(K) = f₂(K) - f₀(K)`: `θ ≥ -1`, and `θ < 0` only at a prism
  have hθ := hY.finsum_natCard_rank_three_sub_ncard_ridges h4
  have hlow : ∀ K : {K : Face (F : Set E) // K.rank = 4},
      (extremePoints ℝ (K : Set E)).ncard ≤ Nat.card {G : Face (K : Set E) // G.rank = 3} + 1 :=
    fun K ↦ (K.val.isFaceOf.polytopeSet hY).ncard_extremePoints_le_natCard_facets_add_one
      (K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property)
      (hY.ncard_extremePoints_facet_le_six h4 h8 hnp K.property)
  have hprism : ∀ K : {K : Face (F : Set E) // K.rank = 4},
      Nat.card {G : Face (K : Set E) // G.rank = 3} < (extremePoints ℝ (K : Set E)).ncard →
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1) :=
    fun K hK ↦ (K.val.isFaceOf.polytopeSet hY).combEquiv_prism_of_natCard_facets_lt
      (K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property)
      (hY.ncard_extremePoints_facet_le_six h4 h8 hnp K.property) hK
  by_contra he
  -- `Σ θ = 3 - e < 0`, so some facet `R` is a prism
  obtain ⟨R, hR⟩ : ∃ R : {K : Face (F : Set E) // K.rank = 4},
      Nat.card {G : Face (R : Set E) // G.rank = 3} < (extremePoints ℝ (R : Set E)).ncard := by
    by_contra h
    have h0 : (0 : ℤ) ≤ ∑ᶠ K : {K : Face (F : Set E) // K.rank = 4},
        ((Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) :=
      finsum_nonneg fun K ↦ by
        have := not_lt.1 fun hK ↦ h ⟨K, hK⟩
        omega
    rw [hθ] at h0
    omega
  have hRp := hprism R hR
  -- every other facet has `θ ≥ 0` (at most one prism), so `Σ θ ≥ -1` and `e = 4`, `r = 9`
  have hge : ∀ K : {K : Face (F : Set E) // K.rank = 4},
      -(if K = R then (1 : ℤ) else 0) ≤
        (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard := by
    intro K
    split_ifs with hKR
    · have := hlow K
      omega
    · have : ¬ Nat.card {G : Face (K : Set E) // G.rank = 3} <
          (extremePoints ℝ (K : Set E)).ncard := fun hK ↦
        hKR (Subtype.ext (PolytopeSet.eq_of_combEquiv_prism hY hs3 K.property R.property
            (hprism K hK) hRp))
      omega
  have hsum := finsum_le_finsum (Set.toFinite _) (Set.toFinite _) hge
  rw [hθ, finsum_eq_single _ R fun K hK ↦ by simp [hK]] at hsum
  have hr : Nat.card {K : Face (F : Set E) // K.rank = 4} = 9 := by
    simp only [facetSurplus, ↓reduceIte] at he hsum
    omega
  -- two pairs of complementary tetrahedra with no common member (`2 (9 - |M|) + 2 ≤ 16`)
  obtain ⟨M, hMc, hMp, hMd⟩ := CentralAt.exists_complementary_tetrahedra hX hfull hc h5 hF h8
  rw [hr] at hMc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < M.card by omega)
  have hpair : ∀ p ∈ M, PolytopeSet.IsTetraPair (F : Set E) p.1 p.2 := fun p hp ↦ by
    obtain ⟨h1, h2, -, h3, h4, h5, h6⟩ := hMp p hp
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨d1, d2, d3, d4⟩ := hMd p hp q hq hpq
  -- both vertices outside `R` are adjacent to all six vertices of `R`, so `f₁ ≥ 21`
  have hedge : ∀ x ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E),
      ∀ w ∈ extremePoints ℝ (R : Set E), IsEdge (F : Set E) x w := by
    intro x hx w hw
    have hxR : x ∉ (R : Set E) := fun h ↦
      hx.2 ((Set.ext_iff.1 R.val.isFaceOf.extremePoints_eq x).2 ⟨h, hx.1⟩)
    have hp' := hpair p hp
    have hq' := hpair q hq
    have hxp : x ∈ extremePoints ℝ (p.1 : Set E) ∪ extremePoints ℝ (p.2 : Set E) := by
      rw [hp'.2.2.2.2.2]
      exact hx.1
    have hxq : x ∈ extremePoints ℝ (q.1 : Set E) ∪ extremePoints ℝ (q.2 : Set E) := by
      rw [hq'.2.2.2.2.2]
      exact hx.1
    have hp'' := PolytopeSet.isTetraPair_symm hp'
    have hq'' := PolytopeSet.isTetraPair_symm hq'
    rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
    · exact PolytopeSet.isEdge_of_isTetraPair hY R.property hRp hp' hq' d1 hxp hxq hxR hw
    · exact PolytopeSet.isEdge_of_isTetraPair hY R.property hRp hp' hq'' d2 hxp hxq hxR hw
    · exact PolytopeSet.isEdge_of_isTetraPair hY R.property hRp hp'' hq' d3 hxp hxq hxR hw
    · exact PolytopeSet.isEdge_of_isTetraPair hY R.property hRp hp'' hq'' d4 hxp hxq hxR hw
  have := PolytopeSet.twentyone_le_natCard_edges hY h8 hRp hedge
  omega

end KalaiD5
