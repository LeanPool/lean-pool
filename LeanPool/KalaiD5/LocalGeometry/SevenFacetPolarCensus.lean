/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.LocalGeometry.PolarTypeFacets
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetFigures
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# The polar census of a nonpyramidal four-polytope with at most seven facets

Let `X` be a nonpyramidal four-polytope with `e = facetSurplus X ≤ 2` and `Y` a polytope with core
point `0` such that `X` is combinatorially equivalent to `Y°`. The vertices of `X` correspond to
the facets of `Y` (`exists_vertexFacets_of_combEquiv_polar`, the polar type facets lemma), the facet
`Φ w` having `β_w + 4` vertices, `α_w + β_w + 6` edges and `α_w + 4` ridges, and the labels
`(α_w, β_w)` are `(0, 0)`, `(1, 1)` or `(2, 1)` (`label_mem_of_facetSurplus_le_two`,
the P0 figures corollary). Hence the facets of `Y` have at most five vertices; `f₀ - u - z` are
tetrahedra, `2 z` have five vertices and eight edges (kind S), and `u - z` have five vertices and
nine edges (kind Z) (`ncard_label_of_facetSurplus_le_two`). At `z = 1` the two facets of kind S
share their square base; at `z = 0` every facet is a tetrahedron or of kind Z.

The statement is universal over `Y`: there is no `∃ Y`.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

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

/-- A face of rank `3` of `Y` below `G` is a face of rank `3` of `G`. -/
private theorem exists_rank_three_of_le {V : Type*} [AddCommGroup V] [Module ℝ V] {Y : Set V}
    {G K : Face Y} (hKG : K ≤ G) (hK : K.rank = 3) :
    ∃ K' : Face (G : Set V), K'.rank = 3 ∧ (K' : Set V) = K := by
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq G K hKG
  exact ⟨K', by rw [← Face.rank_ofFace G K', hK']; exact hK, by rw [← Face.coe_ofFace G K', hK']⟩

/-- A facet with five vertices and a square has eight edges and five `2`-faces. -/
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

/-- **The seven-facet polar census.** Let `X` be a nonpyramidal four-polytope with at most
seven facets (`facetSurplus X ≤ 2`) and `Y` a polytope with core point `0` and `X` combinatorially
equivalent to `Y°`. Then `Y` is four-dimensional with `f₀(Y) = f₃(X)` and `f₁(Y) = f₂(X)`; every
facet of `Y` has at most five vertices; `f₀ - u - z` facets are tetrahedra, `2 z` have five
vertices and eight edges, and `u - z` have five vertices and nine edges; at `z = 1` there are two
distinct facets with five vertices and five ridges that share a square ridge (four vertices); and
at `z = 0` every facet is a tetrahedron or has five vertices and nine edges. -/
theorem polar_census_of_facetSurplus_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Y : Set V}
    (hY : PolytopeSet Y) (h0 : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y)
    (hXY : CombEquiv X (polar Y)) :
    finrank ℝ (vectorSpan ℝ Y) = 4 ∧
      (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4} ∧
      Nat.card {K : Face Y // K.rank = 2} = Nat.card {K : Face X // K.rank = 3} ∧
      (∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set V)).ncard ≤ 5) ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 4} : ℤ) =
        (extremePoints ℝ X).ncard - charge X - flagDefect X ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} : ℤ) = 2 * flagDefect X ∧
      (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} : ℤ) = charge X - flagDefect X ∧
      (flagDefect X = 1 → ∃ Q₁ Q₂ C : Face Y, Q₁.rank = 4 ∧ Q₂.rank = 4 ∧ Q₁ ≠ Q₂ ∧
        ((extremePoints ℝ (Q₁ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₁ : Set V) // K.rank = 3} = 5) ∧
        ((extremePoints ℝ (Q₂ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₂ : Set V) // K.rank = 3} = 5) ∧
        C.rank = 3 ∧ (extremePoints ℝ (C : Set V)).ncard = 4 ∧ C ≤ Q₁ ∧ C ≤ Q₂) ∧
      (flagDefect X = 0 → ∀ G : Face Y, G.rank = 4 →
        (extremePoints ℝ (G : Set V)).ncard = 4 ∨ ((extremePoints ℝ (G : Set V)).ncard = 5 ∧
          Nat.card {K : Face (G : Set V) // K.rank = 2} = 9)) := by
  classical
  obtain ⟨Φ, hdim, hf0, hf1, hsurj, hinj, hΦ⟩ :=
    hX.exists_vertexFacets_of_combEquiv_polar h4 hY h0 hXY
  have hrk : ∀ w ∈ extremePoints ℝ X, (Φ w).rank = 4 := fun w hw ↦ (hΦ w hw).1
  have hlab := fun w (hw : w ∈ extremePoints ℝ X) ↦
    hX.label_mem_of_facetSurplus_le_two h4 he hnp hw
  obtain ⟨c11, c21, c00⟩ := hX.ncard_label_of_facetSurplus_le_two h4 he hnp
  -- (b): the facets of `Y` have at most five vertices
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
      (extremePoints ℝ X).ncard - charge X - flagDefect X := by
    rw [hnT]; omega
  have hcS : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} : ℤ) = 2 * flagDefect X := by
    rw [hnS]; omega
  have hcZ : (Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
      Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} : ℤ) = charge X - flagDefect X := by
    rw [hnZ]; omega
  refine ⟨hdim, hf0, hf1, hcap, hcT, hcS, hcZ, ?_, ?_⟩
  · -- (c): at `z = 1` the two facets of kind S share their base
    intro hz1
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
  · -- (d): at `z = 0` every facet is a tetrahedron or of kind Z
    intro hz0 G hG
    obtain ⟨w, hw, rfl⟩ := hsurj G hG
    have h1 := (hΦ w hw).2.1
    have h2 := (hΦ w hw).2.2.1
    have hl := hlab w hw
    have h11 : (degreeExcess X w, facetExcess X w) ≠ (1, 1) := by
      intro h
      have hfin : {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.Finite :=
        hX.extremePoints_finite.subset fun _ h ↦ h.1
      have := (Set.ncard_pos hfin).2 ⟨w, hw, h⟩
      omega
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, ne_eq] at hl h11
    omega

end KalaiD5.PolytopeSet
