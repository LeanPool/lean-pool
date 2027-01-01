/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.FiveVertexSquare
public import LeanPool.KalaiD5.LocalGeometry.PolygonPyramids
public import LeanPool.KalaiD5.LocalGeometry.SharedSquareEdgeFloors
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder

/-!
# One weight for small full facets, and the square costs of the low pieces

The types `S`, `E`, `L` are in `KalaiD5/LocalGeometry/SmallFullWeightTypes.lean`.

`X` is a polytope of dimension `4` (`hX : PolytopeSet X`, `h4 : finrank ℝ (vectorSpan ℝ X) = 4`).
With `f₀ = (extremePoints ℝ X).ncard`, `f₁ = Nat.card {K : Face X // K.rank = 2}`, `v, u, g` the
signature (vertex surplus, charge, toric `g₂`), `Δ₂ = twoFaceExcess X` and `s, b_QQ, λ, ω, κ` the
square counts; everything is in `ℤ`.

* `PolytopeSet.qqSquareCount_eq_zero_of_eight` (a): `f₀ = 8` and `f₁ ≤ 19` give `b_QQ = 0`. A QQ
  square lies in two facets (`Face.ncard_covers_eq_two_of_rank_add_two`), both square pyramids,
  so the edge floor for QQ squares gives `f₁ ≥ 20`.
* `PolytopeSet.squareWeight_eq_of_eight` (b): if moreover `X` is not a pyramid, every `2`-face has
  at most four vertices, `λ = 0` and `ω = s = Δ₂ = g + 6 - u`. A facet with seven vertices would
  make `X` a pyramid (`exists_isPyramid_of_ncard_add_one`); a `2`-face with `r ≥ 5` vertices
  lies in two facets with at least `r + 1` and at most six vertices, so `r = 5`, and
  `natCard_edges_eq_of_polygon_pyramids` gives `f₁ = 20`.
* `PolytopeSet.qqSquareCount_eq_zero_of_seven` (c): `f₀ = 7` and `u ≤ 2` give `b_QQ = 0`, since
  `f₁ = u + 14 ≤ 16 < 17`; hence `ω = s ≥ 0`. (`λ = 0` is not claimed: `pyr² (pentagon)` has
  a pentagon.)
* `PolytopeSet.squareCost_eq_three_of_vertexSurplus_eq_zero` (low pieces (a)): `v = 0` gives
  `u = g = 0`, `s = b_QQ = λ = 0` and `κ = 3`, from `4Δ₂ + 2 f₁ ≤ f₀ (f₀ - 1)` and `Δ₂ = g + 2v -
  u`.
* `PolytopeSet.squareCost_eq_zero_of_charge_eq_one` (low pieces (b)): `u = 1` and `v ≤ 3` give
  `λ = 0` and `κ = 0`, with `(v, s, b_QQ) = (1, 1, 1)` or `(2, 3, 0)`. At `v = 1` the square lies in
  a five-vertex facet, a square pyramid (`natCard_rank_three_eq_five_of_square`); at `v = 2`, a
  pentagon would make two facets of six vertices, whose apices have degree `6`, against
  `∑ (deg w - 4) = 2u = 2` (`finsum_degree_sub_four_eq_two_mul_charge`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Helpers -/

/-- A polytope of dimension `4` has rank `5` as a face of itself. -/
private theorem rank_top_eq_five (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [vectorSpan_empty, finrank_bot] at h4
    omega
  · rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
    exact congrArg (· + 1) h4

/-- A face of rank `3` of a polytope of dimension `4` lies in two distinct facets. -/
private theorem exists_two_facets (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {C : Face X} (hC : C.rank = 3) :
    ∃ Q₁ Q₂ : Face X, Q₁.rank = 4 ∧ Q₂.rank = 4 ∧ Q₁ ≠ Q₂ ∧ C < Q₁ ∧ C < Q₂ := by
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [hC, rank_top_eq_five hX h4])
  obtain ⟨Q₁, Q₂, hne, hQ⟩ := Set.ncard_eq_two.1 h2
  have h1 : Q₁ ∈ {H : Face X | C < H ∧ H.rank = C.rank + 1} := by rw [hQ]; exact Or.inl rfl
  have h2 : Q₂ ∈ {H : Face X | C < H ∧ H.rank = C.rank + 1} := by rw [hQ]; exact Or.inr rfl
  exact ⟨Q₁, Q₂, by have := h1.2; omega, by have := h2.2; omega, hne, h1.1, h2.1⟩

/-- Every `2`-face of a polytope of dimension `4` lies in a facet. -/
private theorem exists_facet (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {C : Face X} (hC : C.rank = 3) : ∃ Q : Face X, Q.rank = 4 ∧ C < Q := by
  obtain ⟨Q, -, hQ, -, -, hCQ, -⟩ := exists_two_facets hX h4 hC
  exact ⟨Q, hQ, hCQ⟩

/-- A QQ square lies in two distinct square-pyramid facets: the hypotheses (SB) of
the edge floor for QQ squares. -/
private theorem exists_shared_base_of_isQQSquare (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {C : Face X} (hC : C.IsQQSquare) :
    ∃ Q₁ Q₂ : Face X, Q₁.rank = 4 ∧ Q₂.rank = 4 ∧ Q₁ ≠ Q₂ ∧
      ((extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
        Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5) ∧
      ((extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
        Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5) ∧ C ≤ Q₁ ∧ C ≤ Q₂ := by
  obtain ⟨hC3, -, hall⟩ := hC
  obtain ⟨Q₁, Q₂, h₁, h₂, hne, hCQ₁, hCQ₂⟩ := exists_two_facets hX h4 hC3
  exact ⟨Q₁, Q₂, h₁, h₂, hne, hall Q₁ h₁ hCQ₁.le, hall Q₂ h₂ hCQ₂.le, hCQ₁.le, hCQ₂.le⟩

/-- `b_QQ = 0` if no face is a QQ square. -/
private theorem qqSquareCount_eq_zero_of_forall (h : ∀ C : Face X, ¬ C.IsQQSquare) :
    qqSquareCount X = 0 := by
  have : IsEmpty {C : Face X // C.IsQQSquare} := ⟨fun C ↦ h C.val C.property⟩
  rw [qqSquareCount, Nat.card_of_isEmpty, Nat.cast_zero]

/-- `s ≥ 0`. -/
private theorem squareCount_nonneg : 0 ≤ squareCount X := Int.natCast_nonneg _

/-- If every `2`-face has at most four vertices, then `λ = 0` (reproved from
`finsum_of_isEmpty`; the same statement is private in `SquareRemainder.lean`). -/
private theorem polygonExcess_eq_zero' (h : ∀ C : Face X, C.rank = 3 →
    (extremePoints ℝ (C : Set E)).ncard ≤ 4) : polygonExcess X = 0 := by
  have : IsEmpty {C : Face X // C.rank = 3 ∧ 5 ≤ (extremePoints ℝ (C : Set E)).ncard} :=
    ⟨fun C ↦ by have := h C.val C.property.1; have := C.property.2; omega⟩
  rw [polygonExcess, finsum_of_isEmpty]

/-- A proper face of a polytope has fewer vertices: for a facet `G` of a polytope with `n`
vertices, `f₀(G) < n`. Used through
`ncard_extremePoints_facet_le_six`. -/
theorem ncard_extremePoints_facet_lt (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G : Face X} (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard < (extremePoints ℝ X).ncard := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hlt : G < top := by
    refine (show G ≤ top from G.isFaceOf.isExtreme.subset).lt_of_ne fun h ↦ ?_
    have h5 : G.rank = 5 := by rw [h]; exact rank_top_eq_five hX h4
    omega
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt) hX.extremePoints_finite

/-- Two vertex sets: a face `A < G` has fewer vertices than `G`. -/
private theorem ncard_extremePoints_lt_of_lt (hX : PolytopeSet X) {A G : Face X} (h : A < G) :
    (extremePoints ℝ (A : Set E)).ncard < (extremePoints ℝ (G : Set E)).ncard := by
  have hG : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hfin : (extremePoints ℝ (G : Set E)).Finite := hG.extremePoints_finite
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX h) hfin

/-! ### Small full weight -/

/-- A polytope of dimension `4` with eight vertices and at most
`19` edges has no QQ square, `b_QQ = 0`. A QQ square lies in two facets, both square
pyramids, and the edge floor for QQ squares gives at least `20` edges. -/
theorem qqSquareCount_eq_zero_of_eight (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (extremePoints ℝ X).ncard = 8)
    (h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19) : qqSquareCount X = 0 := by
  refine qqSquareCount_eq_zero_of_forall fun C hC ↦ ?_
  obtain ⟨Q₁, Q₂, h₁, h₂, hne, hS₁, hS₂, hC₁, hC₂⟩ := exists_shared_base_of_isQQSquare hX h4 hC
  have := twenty_le_natCard_edges_of_shared_base hX h4 hn8.le h₁ h₂ hne hS₁ hS₂ hC.1 hC.2.1 hC₁
    hC₂ hn8
  omega

/-- A polytope of dimension `4` with seven vertices and charge
at most `2` has no QQ square, so `ω = s ≥ 0`. As `f₁ = u + 14 ≤ 16`, the floor
the edge floor for QQ squares, `f₁ ≥ 17`, excludes a QQ square. -/
theorem qqSquareCount_eq_zero_of_seven (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn7 : (extremePoints ℝ X).ncard = 7)
    (hu : charge X ≤ 2) :
    qqSquareCount X = 0 ∧ squareWeight X = squareCount X ∧ 0 ≤ squareCount X := by
  have hqq : qqSquareCount X = 0 := by
    refine qqSquareCount_eq_zero_of_forall fun C hC ↦ ?_
    obtain ⟨Q₁, Q₂, h₁, h₂, hne, hS₁, hS₂, hC₁, hC₂⟩ := exists_shared_base_of_isQQSquare hX h4 hC
    have := seventeen_le_natCard_edges_of_shared_base hX h4 (by omega) h₁ h₂ hne hS₁ hS₂ hC.1
      hC.2.1 hC₁ hC₂ hn7
    have hch : charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * 7 := by
      rw [charge, hn7]
      rfl
    omega
  exact ⟨hqq, by rw [squareWeight, hqq]; ring, squareCount_nonneg⟩

/-- In the setting of (b): a facet has at most six vertices, as `X` is not a pyramid. That is,
every facet of a nonpyramidal four-polytope with eight vertices has
at most six vertices. -/
theorem ncard_extremePoints_facet_le_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (extremePoints ℝ X).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) {G : Face X} (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard ≤ 6 := by
  have hlt := ncard_extremePoints_facet_lt hX h4 hG
  by_contra h7
  obtain ⟨a, -, -, R, hR⟩ := hX.exists_isPyramid_of_ncard_add_one (G := G) (by omega) (by omega)
  exact hnp R a hR

/-- The bound on the `2`-faces: with eight vertices, at most `19`
edges and no pyramid structure, every `2`-face has at most four vertices. A `2`-face `T` with
`r ≥ 5` vertices lies in two facets with `r + 1 ≤ f₀ ≤ 6` vertices, so `r = 5`; then
`natCard_edges_eq_of_polygon_pyramids` gives `f₁ = 20`. -/
private theorem ncard_extremePoints_twoFace_le_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn8 : (extremePoints ℝ X).ncard = 8)
    (h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) (C : Face X) (hC : C.rank = 3) :
    (extremePoints ℝ (C : Set E)).ncard ≤ 4 := by
  by_contra h5
  obtain ⟨G₁, G₂, h₁, h₂, hne, hCG₁, hCG₂⟩ := exists_two_facets hX h4 hC
  have l₁ := ncard_extremePoints_lt_of_lt hX hCG₁
  have l₂ := ncard_extremePoints_lt_of_lt hX hCG₂
  have u₁ := ncard_extremePoints_facet_le_six hX h4 hn8 hnp h₁
  have u₂ := ncard_extremePoints_facet_le_six hX h4 hn8 hnp h₂
  have := natCard_edges_eq_of_polygon_pyramids hX h4 (k := 5) le_rfl (by omega) (by omega) h₁ h₂
    hne (by omega) (by omega) hC hC (by omega) (by omega) hCG₁.le hCG₂.le
  omega

/-- A polytope of dimension `4` with eight vertices, at most `19`
edges and no pyramid structure has only triangles and squares as `2`-faces, `λ = 0`, and
`ω = s = Δ₂ = g + 6 - u`. By (a), `b_QQ = 0`, and `Δ₂ = s + λ = g + 2v - u` with `v = 3`. -/
theorem squareWeight_eq_of_eight (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hn8 : (extremePoints ℝ X).ncard = 8) (h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    (∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≤ 4) ∧
      polygonExcess X = 0 ∧ squareWeight X = squareCount X ∧
      squareCount X = twoFaceExcess X ∧ twoFaceExcess X = toricG2 X + 6 - charge X := by
  have hcap := ncard_extremePoints_twoFace_le_four hX h4 hn8 h19 hnp
  have hlam := polygonExcess_eq_zero' hcap
  have hqq := qqSquareCount_eq_zero_of_eight hX h4 hn8 h19
  have h1 := hX.twoFaceExcess_eq_squareCount_add_polygonExcess
  have h2 := hX.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  refine ⟨hcap, hlam, by rw [squareWeight, hqq]; ring, by omega, by omega⟩

/-! ### Low square costs -/

/-- The charge is `f₁ - 2 f₀`, written with the counts. -/
private theorem charge_eq (X : Set E) :
    charge X = (Nat.card {K : Face X // K.rank = 2} : ℤ) - 2 * (extremePoints ℝ X).ncard := rfl

/-- A polytope of dimension `4` with `v = 0` has `u = g = 0`,
`s = b_QQ = λ = 0` and square cost `κ = 3`. With `f₀ = 5` and `f₁ = u + 10`,
`4 Δ₂ + 2 f₁ ≤ 20` and `Δ₂ = g - u` give `2 g ≤ u`, and `Δ₂ ≥ 0` gives
`u ≤ g`; with `g ≥ 0` all three vanish, and `Δ₂ = s + λ = 0`. -/
theorem squareCost_eq_three_of_vertexSurplus_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 0) :
    charge X = 0 ∧ toricG2 X = 0 ∧ squareCount X = 0 ∧ qqSquareCount X = 0 ∧
      polygonExcess X = 0 ∧ squareCost X = 3 := by
  have hn : (extremePoints ℝ X).ncard = 5 := by
    simp only [vertexSurplus] at hv
    omega
  have hb := hX.four_mul_twoFaceExcess_add_le
  have hid := hX.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
  have hg := hX.toricG2_nonneg (by omega)
  have h0 := hX.twoFaceExcess_nonneg
  have hch := charge_eq X
  rw [hn] at hb hch
  push_cast at hb hch
  have hu : charge X = 0 := by omega
  have hg0 : toricG2 X = 0 := by omega
  have hsl := hX.twoFaceExcess_eq_squareCount_add_polygonExcess
  have hs0 := squareCount_nonneg (X := X)
  have hl0 := hX.polygonExcess_eq_zero_or_two_le
  have hq0 : 0 ≤ qqSquareCount X := Int.natCast_nonneg _
  have hq1 := hX.qqSquareCount_le_squareCount
  have hs : squareCount X = 0 := by omega
  have hqq : qqSquareCount X = 0 := by omega
  refine ⟨hu, hg0, hs, hqq, by omega, ?_⟩
  rw [squareCost, squareWeight, hv, hu, hg0, hs, hqq]
  norm_num

/-- A vertex `y` is the only vertex of `X` outside the face `G`, when `G` has one vertex
fewer than `X`. -/
private theorem exists_diff_eq_singleton (hX : PolytopeSet X) {G : Face X}
    (hGn : (extremePoints ℝ (G : Set E)).ncard + 1 = (extremePoints ℝ X).ncard) :
    ∃ y : E, extremePoints ℝ X \ (G : Set E) = {y} := by
  have hVG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  have hfin := hX.extremePoints_finite
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := hVG ▸ inter_subset_right
  have hdiff : (extremePoints ℝ X \ extremePoints ℝ (G : Set E)).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (hfin.subset hsub)]
    omega
  have heq : extremePoints ℝ X \ (G : Set E) = extremePoints ℝ X \ extremePoints ℝ (G : Set E) := by
    ext w
    rw [hVG]
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [heq]
  exact Set.ncard_eq_one.1 hdiff

/-- If `y` is the only vertex of `X` outside a face `G`, then `V(G) = V(X) \ {y}`. -/
private theorem extremePoints_face_eq_diff {G : Face X} {y : E}
    (hy : extremePoints ℝ X \ (G : Set E) = {y}) :
    extremePoints ℝ (G : Set E) = extremePoints ℝ X \ {y} := by
  have hVG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  have hyX : y ∈ extremePoints ℝ X \ (G : Set E) := by rw [hy]; rfl
  ext w
  rw [hVG]
  simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨hwG, hwX⟩
    exact ⟨hwX, fun h ↦ hyX.2 (h ▸ hwG)⟩
  · rintro ⟨hwX, hwy⟩
    refine ⟨?_, hwX⟩
    by_contra hwG
    have : w ∈ extremePoints ℝ X \ (G : Set E) := ⟨hwX, hwG⟩
    rw [hy] at this
    exact hwy this

/-- **`v = 2`**: with seven vertices and charge `1`, every `2`-face
has at most four vertices. A `2`-face with `r ≥ 5` vertices lies in two facets `G₁ ≠ G₂` with
`r + 1 ≤ f₀(G_i) ≤ 6`, so six vertices; their apices `y_i` are distinct and adjacent to all six
vertices of `G_i`, so `deg y_i ≥ 6`, against
`∑_w (deg w - 4) = 2u = 2` and `deg w ≥ 4`. -/
private theorem ncard_extremePoints_twoFace_le_four_of_seven (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hn7 : (extremePoints ℝ X).ncard = 7)
    (hu : charge X = 1) (C : Face X) (hC : C.rank = 3) :
    (extremePoints ℝ (C : Set E)).ncard ≤ 4 := by
  classical
  by_contra h5
  obtain ⟨G₁, G₂, h₁, h₂, hne, hCG₁, hCG₂⟩ := exists_two_facets hX h4 hC
  have l₁ := ncard_extremePoints_lt_of_lt hX hCG₁
  have l₂ := ncard_extremePoints_lt_of_lt hX hCG₂
  have u₁ := ncard_extremePoints_facet_lt hX h4 h₁
  have u₂ := ncard_extremePoints_facet_lt hX h4 h₂
  obtain ⟨y₁, hy₁⟩ := exists_diff_eq_singleton hX (G := G₁) (by omega)
  obtain ⟨y₂, hy₂⟩ := exists_diff_eq_singleton hX (G := G₂) (by omega)
  have hyne : y₁ ≠ y₂ := fun h ↦ by
    subst h
    refine hne (SetLike.coe_injective ?_)
    have e₁ : convexHull ℝ (extremePoints ℝ (G₁ : Set E)) = (G₁ : Set E) :=
      (G₁.isFaceOf.polytopeSet hX).convexHull_extremePoints
    have e₂ : convexHull ℝ (extremePoints ℝ (G₂ : Set E)) = (G₂ : Set E) :=
      (G₂.isFaceOf.polytopeSet hX).convexHull_extremePoints
    rw [extremePoints_face_eq_diff hy₁] at e₁
    rw [extremePoints_face_eq_diff hy₂] at e₂
    exact e₁.symm.trans e₂
  have hdeg : ∀ (G : Face X) (y : E), (extremePoints ℝ (G : Set E)).ncard = 6 →
      extremePoints ℝ X \ (G : Set E) = {y} →
      y ∈ extremePoints ℝ X ∧ 6 ≤ Nat.card {K : Face X // K.rank = 2 ∧ y ∈ (K : Set E)} :=
    fun G y h6 hy ↦ by
      have hyX : y ∈ extremePoints ℝ X := ((show y ∈ extremePoints ℝ X \ (G : Set E) by
        rw [hy]; rfl).1)
      refine ⟨hyX, ?_⟩
      rw [hX.natCard_edges_mem_eq_ncard_isEdge hyX, ← h6]
      exact Set.ncard_le_ncard (fun w hw ↦ isEdge_of_diff_eq_singleton hX G hy hw)
        (hX.extremePoints_finite.subset fun u hu ↦ IsEdge.mem_extremePoints_right hu)
  obtain ⟨hy₁X, hd₁⟩ := hdeg G₁ y₁ (by omega) hy₁
  obtain ⟨hy₂X, hd₂⟩ := hdeg G₂ y₂ (by omega) hy₂
  have hsum := hX.finsum_degree_sub_four_eq_two_mul_charge h4
  have hnn : ∀ w ∈ hX.extremePoints_finite.toFinset,
      0 ≤ ((Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4) := fun w hw ↦ by
    have := hX.finrank_le_natCard_edges_mem ((Set.Finite.mem_toFinset _).1 hw)
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun w ↦ ((Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4))
    (s := {y₁, y₂}) (t := hX.extremePoints_finite.toFinset)
    (fun w hw ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (Set.Finite.mem_toFinset _).2 hy₁X
      · exact (Set.Finite.mem_toFinset _).2 hy₂X)
    (fun w hw _ ↦ hnn w hw)
  rw [Finset.sum_pair hyne, hsum] at hle
  omega

/-- A polytope of dimension `4` with `u = 1` and `v ≤ 3` has
`λ = 0` and `κ = 0`, and either `v = 1` with `s = b_QQ = 1` (the only square is QQ) or `v = 2`
with `s = 3` and `b_QQ = 0`. By the small-signature classification (charge `1`), `e = 1`, `g = 0`
and `v ∈ {1, 2}`,
and `s + λ = Δ₂ = 2 v - 1`. At `v = 1`, a facet through a square has five vertices and a
square `2`-face, so is a square pyramid (`natCard_rank_three_eq_five_of_square`); at `v = 2`,
`b_QQ = 0` by the case of seven vertices above and no `2`-face has five vertices. -/
theorem squareCost_eq_zero_of_charge_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1) (hv : vertexSurplus X ≤ 3) :
    polygonExcess X = 0 ∧
      ((vertexSurplus X = 1 ∧ squareCount X = 1 ∧ qqSquareCount X = 1) ∨
        (vertexSurplus X = 2 ∧ squareCount X = 3 ∧ qqSquareCount X = 0)) ∧
      squareCost X = 0 := by
  have := hX.finite_face
  obtain ⟨-, hg, hvz⟩ := hX.signature_of_charge_eq_one h4 hu hv
  have hsl := hX.twoFaceExcess_eq_squareCount_add_polygonExcess
  have hid := hX.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
  have hs0 := squareCount_nonneg (X := X)
  have hl0 := hX.polygonExcess_eq_zero_or_two_le
  have hq1 := hX.qqSquareCount_le_squareCount
  have hq0 : 0 ≤ qqSquareCount X := Int.natCast_nonneg _
  have hcost : squareCost X = 3 - 5 * vertexSurplus X + 4 + 0 + (squareCount X -
      3 * qqSquareCount X) := by
    rw [squareCost, squareWeight, hu, hg]
    ring
  rcases hvz with ⟨hv1, -⟩ | ⟨hv2, -⟩
  · -- `v = 1`: one square, which is QQ
    have hlam : polygonExcess X = 0 := by omega
    have hs : squareCount X = 1 := by omega
    have hn : (extremePoints ℝ X).ncard = 6 := by
      simp only [vertexSurplus] at hv1
      omega
    have hsq : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 →
        C.IsQQSquare := fun C hC hC4 ↦ by
      refine ⟨hC, hC4, fun G hG hCG ↦ ?_⟩
      have hCG' : C < G := hCG.lt_of_ne fun h ↦ by rw [h] at hC; omega
      have l₁ := ncard_extremePoints_lt_of_lt hX hCG'
      have u₁ := ncard_extremePoints_facet_lt hX h4 hG
      have h5 : (extremePoints ℝ (G : Set E)).ncard = 5 := by omega
      refine ⟨h5, ?_⟩
      have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
      have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
        Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
      obtain ⟨B, hB⟩ := Face.exists_ofFace_eq G C (SetLike.coe_subset_coe.2 hCG)
      subst hB
      exact natCard_rank_three_eq_five_of_square hGp h3 h5 hC hC4
    have hqq : qqSquareCount X = 1 := by
      have hpos : 0 < Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard
        = 4} := by
        rw [squareCount] at hs
        omega
      obtain ⟨⟨C, hC, hC4⟩⟩ := (Nat.card_pos_iff.1 hpos).1
      have hQ : 0 < Nat.card {C : Face X // C.IsQQSquare} :=
        Nat.card_pos_iff.2 ⟨⟨⟨C, hsq C hC hC4⟩⟩, inferInstance⟩
      have : 1 ≤ qqSquareCount X := by
        rw [qqSquareCount]
        exact_mod_cast hQ
      omega
    refine ⟨hlam, Or.inl ⟨hv1, hs, hqq⟩, ?_⟩
    rw [hcost, hv1, hs, hqq]
    norm_num
  · -- `v = 2`: three squares, none QQ
    have hn : (extremePoints ℝ X).ncard = 7 := by
      simp only [vertexSurplus] at hv2
      omega
    obtain ⟨hqq, -, -⟩ := qqSquareCount_eq_zero_of_seven hX h4 hn (by omega)
    have hlam : polygonExcess X = 0 :=
      polygonExcess_eq_zero' (ncard_extremePoints_twoFace_le_four_of_seven hX h4 hn hu)
    have hs : squareCount X = 3 := by omega
    refine ⟨hlam, Or.inr ⟨hv2, hs, hqq⟩, ?_⟩
    rw [hcost, hv2, hs, hqq]
    norm_num

end PolytopeSet

end KalaiD5
