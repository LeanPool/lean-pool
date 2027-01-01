/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.Facet
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.LocalGeometry.PolarTypeFacets
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetFigures
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The polar census of a nonpyramidal four-polytope with face vector `(9, 20, 18, 7)`

Let `X` be a four-polytope with `f₀ = 9`, `f₁ = 20`, `f₃ = 7` that is not a pyramid, and `Y` a
polytope with core point `0` such that `X` is combinatorially equivalent to `Y°`. Then, with
`g = toricG2 X`:
* (a) `g ∈ {0, 1}` and `flagDefect X = g` (`toricG2_eq_of_finrank_eq_four`,
  `toricG2_le_one_of_charge_le_two`, `toricG2_nonneg`);
* (b) `Y` has dimension `4`, `f₀(Y) = 7` and `f₁(Y) = 18` (`exists_vertexFacets_of_combEquiv_polar`,
  with `f₂(X) = 18` from `euler_four`);
* (c) every facet of `Y` has at most five vertices, and `7 - g` facets are tetrahedra, `2 g` have
  five vertices and eight edges (kind S) and `2 - g` have five vertices and nine edges (kind Z):
  the facets of `Y` are `Φ w` for the vertices `w` of `X`, whose labels are those of
  the figures of the `P₀` signature (`label_mem_of_facetSurplus_le_two`,
  `ncard_label_of_facetSurplus_le_two`);
* (d) at `g = 1` two facets `Q₁ ≠ Q₂` of kind S share a square `C`
  (`exists_unique_square_of_eight`, the diamond property `natCard_facets_ge_ridge`);
* (e) at `g = 0` every `2`-face of `Y` is a triangle.

The statement is universal over `Y`: there is no `∃ Y`. The existence of `Y` is
`PolytopeSet.exists_polar_combEquiv_signature` and has no declaration here.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Part (a)**: for a four-polytope with `f₀ = 9`, `f₁ = 20`, `f₃ = 7`, the
signature is `(v, u, e) = (4, 2, 2)`, `z = g ∈ {0, 1}`, and `f₂ = 18` (by `euler_four`). -/
private theorem signature_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : (extremePoints ℝ X).ncard = 9) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
    (h7 : Nat.card {K : Face X // K.rank = 4} = 7) :
    vertexSurplus X = 4 ∧ facetSurplus X = 2 ∧ charge X = 2 ∧ flagDefect X = toricG2 X ∧
      (toricG2 X = 0 ∨ toricG2 X = 1) ∧ Nat.card {K : Face X // K.rank = 3} = 18 := by
  have hv : vertexSurplus X = 4 := by simp [vertexSurplus, h9]
  have he : facetSurplus X = 2 := by simp [facetSurplus, h7]
  have hu : charge X = 2 := by simp [charge, h9, h20]
  have hg := hX.toricG2_eq_of_finrank_eq_four h4
  have hg0 := hX.toricG2_nonneg (by omega)
  have hg1 := hX.toricG2_le_one_of_charge_le_two h4 (by omega) (by omega)
  have hE := hX.euler_four h4
  rw [hX.natCard_rank_eq_one, h9, h20, h7] at hE
  refine ⟨hv, he, hu, by omega, by omega, ?_⟩
  omega

/-- The facets of `Y` counted through the vertices of `X`: if `Φ` maps the vertices of `X`
bijectively onto the faces of rank `4` of `Y`, the number of facets satisfying `Q` is the number of
vertices `w` with `Q (Φ w)`. -/
private theorem natCard_facets_eq_ncard {V : Type*} [AddCommGroup V] [Module ℝ V] {Y : Set V}
    {Φ : E → Face Y}
    (hsurj : ∀ G : Face Y, G.rank = 4 → ∃ w ∈ extremePoints ℝ X, Φ w = G)
    (hinj : ∀ w ∈ extremePoints ℝ X, ∀ w' ∈ extremePoints ℝ X, Φ w = Φ w' → w = w')
    (hrk : ∀ w ∈ extremePoints ℝ X, (Φ w).rank = 4) (Q : Face Y → Prop) :
    Nat.card {G : Face Y // G.rank = 4 ∧ Q G} = {w ∈ extremePoints ℝ X | Q (Φ w)}.ncard := by
  have himg : {G : Face Y | G.rank = 4 ∧ Q G} = Φ '' {w ∈ extremePoints ℝ X | Q (Φ w)} := by
    ext G
    constructor
    · rintro ⟨hG, hQ⟩
      obtain ⟨w, hw, rfl⟩ := hsurj G hG
      exact ⟨w, ⟨hw, hQ⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hQ⟩, rfl⟩
      exact ⟨hrk w hw, hQ⟩
  have hinjOn : Set.InjOn Φ {w ∈ extremePoints ℝ X | Q (Φ w)} := fun w hw w' hw' h ↦
    hinj w hw.1 w' hw'.1 h
  rw [← hinjOn.ncard_image, ← himg, ← Nat.card_coe_set_eq]
  rfl

/-- A face `K` of rank `3` of `Y` contained in a face `G` is a face of rank `3` of `G` with the same
underlying set. -/
private theorem exists_rank_three_of_le {V : Type*} [AddCommGroup V] [Module ℝ V] {Y : Set V}
    {G K : Face Y} (hKG : K ≤ G) (hK : K.rank = 3) :
    ∃ K' : Face (G : Set V), K'.rank = 3 ∧ (K' : Set V) = K := by
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq G K hKG
  exact ⟨K', by rw [← Face.rank_ofFace G K', hK']; exact hK, by rw [← Face.coe_ofFace G K', hK']⟩

/-- A facet `G` of a four-polytope `Y` with five vertices and a `2`-face `K` with four vertices has
eight edges and five `2`-faces: the `2`-faces of a facet with nine edges are triangles
(`ncard_extremePoints_twoFace_eq_three_of_nine`). -/
private theorem natCard_edges_eq_eight_of_square {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Y : Set V} (hY : PolytopeSet Y) {G K : Face Y} (hG : G.rank = 4)
    (h5 : (extremePoints ℝ (G : Set V)).ncard = 5) (hKG : K ≤ G) (hK : K.rank = 3)
    (h4 : (extremePoints ℝ (K : Set V)).ncard = 4) :
    Nat.card {K : Face (G : Set V) // K.rank = 2} = 8 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 3} = 5 := by
  have hGp : PolytopeSet (G : Set V) := G.isFaceOf.polytopeSet hY
  have hG3 : finrank ℝ (vectorSpan ℝ (G : Set V)) = 3 := G.finrank_vectorSpan_of_rank_eq_add_one
    (k := 3) hG
  rcases (five_vertex_counts hGp hG3 h5).1 with h | ⟨h9, -⟩
  · exact h
  · obtain ⟨K', hK'3, hK'⟩ := exists_rank_three_of_le hKG hK
    have := ncard_extremePoints_twoFace_eq_three_of_nine hGp hG3 h5 h9 hK'3
    rw [hK'] at this
    omega

/-- **The nine polar census lemma, the polar census of a nonpyramidal four-polytope with face vector
`(9, 20, 18, 7)`.** Let `X` be a four-polytope with nine vertices, twenty edges and seven facets
that
is not a pyramid, and `Y` a polytope with core point `0` (`h0`) in a finite-dimensional space `V`
with `X` combinatorially equivalent to the polar `Y°`. With `g = toricG2 X`:
* the signature is `(4, 2, g, 2, g)`: `g ∈ {0, 1}` and `flagDefect X = g`;
* `Y` has dimension `4`, seven vertices and eighteen edges (`f₂(X) = 18` follows by `euler_four`);
* every facet of `Y` has at most five vertices, and `Y` has `7 - g` facets with four vertices, `2 g`
  with five vertices and eight edges (kind S) and `2 - g` with five vertices and nine edges (kind
  Z);
* at `g = 1` there are facets `Q₁ ≠ Q₂` of kind S sharing a square `C` (a `2`-face with four
  vertices), as the hypotheses of the paired square covers lemma ask;
* at `g = 0` every `2`-face of `Y` is a triangle.

The statement holds for every such `Y`; there is no existential over `Y`. -/
theorem polar_census_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : (extremePoints ℝ X).ncard = 9) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
    (h7 : Nat.card {K : Face X // K.rank = 4} = 7)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Y : Set V}
    (hY : PolytopeSet Y) (h0 : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y)
    (hXY : CombEquiv X (polar Y)) :
    (toricG2 X = 0 ∨ toricG2 X = 1) ∧ flagDefect X = toricG2 X ∧
      finrank ℝ (vectorSpan ℝ Y) = 4 ∧ (extremePoints ℝ Y).ncard = 7 ∧
      Nat.card {K : Face Y // K.rank = 2} = 18 ∧
      (∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set V)).ncard ≤ 5) ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 4} : ℤ) =
        7 - toricG2 X ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} : ℤ) = 2 * toricG2 X ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} : ℤ) = 2 - toricG2 X ∧
      (toricG2 X = 1 → ∃ Q₁ Q₂ C : Face Y, Q₁.rank = 4 ∧ Q₂.rank = 4 ∧ Q₁ ≠ Q₂ ∧
        ((extremePoints ℝ (Q₁ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₁ : Set V) // K.rank = 3} = 5) ∧
        ((extremePoints ℝ (Q₂ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₂ : Set V) // K.rank = 3} = 5) ∧
        C.rank = 3 ∧ (extremePoints ℝ (C : Set V)).ncard = 4 ∧ C ≤ Q₁ ∧ C ≤ Q₂) ∧
      (toricG2 X = 0 → ∀ K : Face Y, K.rank = 3 → (extremePoints ℝ (K : Set V)).ncard = 3) := by
  classical
  obtain ⟨hsv, hse, hsu, hsz, hsg, hf3⟩ := signature_of_nine hX h4 h9 h20 h7
  have he : facetSurplus X ≤ 2 := by omega
  obtain ⟨Φ, hdim, hf0, hf1, hsurj, hinj, hΦ⟩ :=
    hX.exists_vertexFacets_of_combEquiv_polar h4 hY h0 hXY
  have hrk : ∀ w ∈ extremePoints ℝ X, (Φ w).rank = 4 := fun w hw ↦ (hΦ w hw).1
  have hlab := fun w (hw : w ∈ extremePoints ℝ X) ↦
    hX.label_mem_of_facetSurplus_le_two h4 he hnp hw
  obtain ⟨c11, c21, c00⟩ := hX.ncard_label_of_facetSurplus_le_two h4 he hnp
  rw [h9, hsu, hsz] at c00
  rw [hsu, hsz] at c21
  rw [hsz] at c11
  -- the facets of `Y` have at most five vertices
  have hcap : ∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set V)).ncard ≤ 5 := by
    intro G hG
    obtain ⟨w, hw, rfl⟩ := hsurj G hG
    have h1 := (hΦ w hw).2.1
    have hl := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hl
    omega
  -- the number of facets of each kind, through the labels of the vertices of `X`
  have key : ∀ (Q : Face Y → Prop) (p : ℤ × ℤ),
      (∀ w ∈ extremePoints ℝ X, Q (Φ w) ↔ (degreeExcess X w, facetExcess X w) = p) →
      Nat.card {G : Face Y // G.rank = 4 ∧ Q G} =
        {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = p}.ncard :=
    fun Q p hQ ↦ by
      rw [natCard_facets_eq_ncard hsurj hinj hrk Q]
      congr 1
      exact Set.ext fun w ↦ and_congr_right fun hw ↦ hQ w hw
  have hnT := key (fun G ↦ (extremePoints ℝ (G : Set V)).ncard = 4) (0, 0) fun w hw ↦ by
    have h1 := (hΦ w hw).2.1
    have hl := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hl ⊢
    omega
  have hnS := key (fun G ↦ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 8) (1, 1) fun w hw ↦ by
    have h1 := (hΦ w hw).2.1
    have h2 := (hΦ w hw).2.2.1
    have hl := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hl ⊢
    omega
  have hnZ := key (fun G ↦ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 9) (2, 1) fun w hw ↦ by
    have h1 := (hΦ w hw).2.1
    have h2 := (hΦ w hw).2.2.1
    have hl := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hl ⊢
    omega
  have hcT : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 4} : ℤ) =
      7 - toricG2 X := by
    rw [hnT]; omega
  have hcS : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} : ℤ) = 2 * toricG2 X := by
    rw [hnS]; omega
  have hcZ : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} : ℤ) = 2 - toricG2 X := by
    rw [hnZ]; omega
  refine ⟨hsg, hsz, hdim, by omega, by omega, hcap, hcT, hcS, hcZ, ?_, ?_⟩
  · -- (d): at `g = 1` the two facets of kind S share their base
    intro hg1
    have hpos : 0 < Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} := by omega
    obtain ⟨⟨⟨Q₁, hQ₁r, hQ₁5, hQ₁8⟩⟩, -⟩ := Nat.card_pos_iff.1 hpos
    have hQ₁p : PolytopeSet (Q₁ : Set V) := Q₁.isFaceOf.polytopeSet hY
    have hQ₁3 : finrank ℝ (vectorSpan ℝ (Q₁ : Set V)) = 3 :=
      Q₁.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ₁r
    obtain ⟨B, hB, -⟩ := exists_unique_square_of_eight hQ₁p hQ₁3 hQ₁5 hQ₁8
    set C : Face Y := Q₁.ofFace B with hC
    have hCr : C.rank = 3 := by rw [hC, Face.rank_ofFace]; exact hB.1
    have hC4 : (extremePoints ℝ (C : Set V)).ncard = 4 := by
      rw [hC, Face.coe_ofFace]; exact hB.2
    have hCQ₁ : C ≤ Q₁ := fun x hx ↦ B.isFaceOf.isExtreme.subset hx
    have h2 := hY.natCard_facets_ge_ridge (k := 2) (by omega) C hCr
    obtain ⟨⟨Q₂, hCQ₂, hQ₂r⟩, hne, -⟩ :=
      (Nat.card_eq_two_iff' (⟨Q₁, hCQ₁, hQ₁r⟩ : {F : Face Y // C ≤ F ∧ F.rank = 2 + 2})).1 h2
    have hQ₂r' : Q₂.rank = 4 := hQ₂r
    have hlt : C < Q₂ := lt_of_le_of_ne hCQ₂ fun h ↦ by rw [h] at hCr; omega
    have hss := Face.extremePoints_ssubset_of_lt hY hlt
    have hQ₂5 : (extremePoints ℝ (Q₂ : Set V)).ncard = 5 := by
      have := Set.ncard_lt_ncard hss (Q₂.isFaceOf.polytopeSet hY).extremePoints_finite
      have := hcap Q₂ hQ₂r'
      omega
    obtain ⟨-, hQ₂f⟩ := natCard_edges_eq_eight_of_square hY hQ₂r' hQ₂5 hCQ₂ hCr hC4
    obtain ⟨-, hQ₁f⟩ := natCard_edges_eq_eight_of_square hY hQ₁r hQ₁5 hCQ₁ hCr hC4
    exact ⟨Q₁, Q₂, C, hQ₁r, hQ₂r', fun h ↦ hne (Subtype.ext h.symm), ⟨hQ₁5, hQ₁f⟩,
      ⟨hQ₂5, hQ₂f⟩, hCr, hC4, hCQ₁, hCQ₂⟩
  · -- (e): at `g = 0` every `2`-face is a triangle
    intro hg0 K hK
    have hKne : (K : Set V) ≠ Y := fun h ↦ by
      have := K.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hK
      rw [h, hdim] at this
      omega
    obtain ⟨G, hKG, hGr⟩ := Face.exists_le_rank_eq_finrank hY K hKne
    rw [hdim] at hGr
    have hlt : K < G := lt_of_le_of_ne hKG fun h ↦ by rw [h] at hK; omega
    have hss := Face.extremePoints_ssubset_of_lt hY hlt
    have hlt' := Set.ncard_lt_ncard hss (G.isFaceOf.polytopeSet hY).extremePoints_finite
    have hG5 := hcap G hGr
    have h3 := hY.three_le_ncard_extremePoints_twoFace K hK
    by_contra hne
    have hK4 : (extremePoints ℝ (K : Set V)).ncard = 4 := by omega
    have hG5' : (extremePoints ℝ (G : Set V)).ncard = 5 := by omega
    obtain ⟨hG8, -⟩ := natCard_edges_eq_eight_of_square hY hGr hG5' hKG hK hK4
    have := hY.finite_face
    have hpos : 0 < Nat.card {G : Face Y // G.rank = 4 ∧
        (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} :=
      Nat.card_pos_iff.2 ⟨⟨⟨G, hGr, hG5', hG8⟩⟩, inferInstance⟩
    omega

end PolytopeSet

end KalaiD5
