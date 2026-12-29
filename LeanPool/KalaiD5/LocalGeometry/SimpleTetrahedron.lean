/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ChargeTwoCutCounts
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces

/-!
# Small simple four-polytopes and zero stress at charge two

A simple four-polytope with at most eleven vertices and positive stress has `e = g = 1`, `v = 4`
and no tetrahedral facet. A simple four-polytope with at most ten vertices and a tetrahedral facet
has five or eight vertices. If `(u, z) = (2, 6)` and `f_0(F) ≤ 12`, then `g = 0`.

Write `u = charge X`, `z = flagDefect X`, `v = vertexSurplus X`, `e = facetSurplus X`,
`g = toricG2 X`, `f_0 = (extremePoints ℝ X).ncard`. Throughout `X` is a polytope of dimension `4`.
"Tetrahedral facet" means an actual face of rank `4` with four extreme points.
* `flagDefect_eq_zero_of_charge_eq_zero`, `toricG2_eq_of_charge_eq_zero` (a): for `u = 0`, `z = 0`
  and `g = v - 3 e`. The degree excesses `α_w` are nonnegative with sum `2 u = 0`, so they vanish;
  then so do the facet excesses `β_w`, and `u + z = ∑ β_w = 0`.
* `combEquiv_typeD_of_toricG2_pos`, `toricG2_le_one_of_charge_eq_zero` (b): for `u = 0`,
  `f_0 ≤ 11` and `g > 0`, `X` is combinatorially `Δ_2 × Δ_2` with `(v, e, g) = (4, 1, 1)` and six
  vertices on each facet. `g = v - 3 e > 0` and `v ≤ 6` give `e ≤ 1`; `e = 0` is a simplex with
  `g = 0`; `e = 1` is `pyr^h (Δ_p × Δ_q)` with at most nine vertices, so the classification of
  `SmallPieces.lean`
  applies and only type D has positive stress.
* `combEquiv_of_tetrahedral_facet`, `ncard_extremePoints_of_tetrahedral_facet` (c): for `u = 0`,
  `f_0 ≤ 10` and a tetrahedral facet, `X` is a simplex or `Δ_3 × Δ_1`, with `5` or `8` vertices;
  type D has no facet with four vertices.
* `toricG2_cut_eq_zero_of_flagDefect_eq_six`, `toricG2_eq_zero_of_flagDefect_eq_six`: for `(u, z) =
  (2, 6)` and `f_0 ≤ 12`, both pieces of any cut of
  the charge-two cut have at most eleven vertices (`f_0(X₁) + f_0(X₂) = f_0(X) + 4`, and each
  piece has at least five) and zero stress: they are simple, with the tetrahedral facet `conv N`,
  and (b) excludes positive stress. Hence `g = g₁ + g₂ = 0`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

namespace PolytopeSet

/-! ### (a): the simple case -/

/-- A simple four-polytope (`u = 0`) has flag defect `z = 0`. The
degree excesses `α_w` are nonnegative with sum `2 u = 0`, so every `α_w = 0`; then every facet
excess `β_w = 0`, and `∑ β_w = u + z`. -/
theorem flagDefect_eq_zero_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) : flagDefect X = 0 := by
  have hα := hX.sum_degreeExcess h4
  rw [hu, mul_zero] at hα
  have hα0 : ∀ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w = 0 := fun w hw ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      hX.degreeExcess_nonneg h4 (hX.extremePoints_finite.mem_toFinset.1 hv)).1 hα w hw
  have hβ := hX.sum_facetExcess h4
  rw [Finset.sum_eq_zero fun w hw ↦ hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4
    (hX.extremePoints_finite.mem_toFinset.1 hw) (hα0 w hw), hu] at hβ
  omega

/-- For a simple four-polytope, `g = v - 3 e`
(the local identities with `u = z = 0`). -/
theorem toricG2_eq_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0) :
    toricG2 X = vertexSurplus X - 3 * facetSurplus X := by
  have h := hX.toricG2_eq_of_finrank_eq_four h4
  rw [hX.flagDefect_eq_zero_of_charge_eq_zero h4 hu, hu] at h
  omega

/-! ### (b): positive stress -/

/-- A four-polytope with six facets is `pyr^h (Δ_p × Δ_q)` with `p, q ≥ 1`, `p + q + h = 4`, and
`(p + 1) (q + 1) + h` vertices. -/
private theorem exists_combEquiv_pyrModel_of_facetSurplus_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hf : facetSurplus X = 1) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = 4 ∧
      (p + 1) * (q + 1) + h = (extremePoints ℝ X).ncard := by
  have hq : Nat.card {G : Face X // G.rank = 4} = 4 + 2 := by
    simp only [facetSurplus] at hf
    omega
  obtain ⟨p, q, h, hp, hq', hs, hc⟩ := hX.exists_combEquiv_pyrModel_of_natCard_facets h4 hq
  have hY : PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
    polytopeSet_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)) h
  refine ⟨p, q, h, hp, hq', hs, ?_⟩
  rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← hX.natCard_rank_eq_one,
    ← hY.natCard_rank_eq_one]
  exact (hc.natCard_rank_eq hX hY 1).symm

/-- A simple four-polytope with at most eleven vertices and
positive stress has type D (`Δ_2 × Δ_2`), `(v, e, g) = (4, 1, 1)`, and every facet has six
vertices (so no tetrahedral facet). -/
theorem combEquiv_typeD_of_toricG2_pos (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0)
    (h11 : (extremePoints ℝ X).ncard ≤ 11) (hg : 0 < toricG2 X) :
    CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) ∧ vertexSurplus X = 4 ∧ facetSurplus X = 1 ∧
      toricG2 X = 1 ∧ ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 6 := by
  have hg' := hX.toricG2_eq_of_charge_eq_zero h4 hu
  have he0 := hX.facetSurplus_nonneg h4
  have hv : vertexSurplus X ≤ 6 := by simp only [vertexSurplus]; omega
  have hne : X.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    omega
  have h10 : (extremePoints ℝ X).ncard ≤ 10 := by
    rcases (by omega : facetSurplus X = 0 ∨ facetSurplus X = 1) with he | he
    · -- five facets: a simplex, with `g = 0`
      have hS := (hX.combEquiv_simplexModel_of_natCard_facets hne h4 (by
        simp only [facetSurplus] at he
        omega)).1
      have := CombEquiv.signature_simplex hX h4 hS
      omega
    · -- six facets: `pyr^h (Δ_p × Δ_q)` has at most nine vertices
      obtain ⟨p, q, k, hp, hq, hs, hn⟩ :=
        hX.exists_combEquiv_pyrModel_of_facetSurplus_eq_one h4 he
      have hp3 : p ≤ 3 := by omega
      have hq3 : q ≤ 3 := by omega
      interval_cases p <;> interval_cases q <;> omega
  rcases hX.combEquiv_of_charge_eq_zero h4 hu h10 with hS | hA | hD
  · have := CombEquiv.signature_simplex hX h4 hS
    omega
  · have := CombEquiv.signature_typeA hX h4 hA
    omega
  · obtain ⟨-, h6, -, -⟩ := CombEquiv.typeD_faces hX hD
    obtain ⟨-, h1, -, -, h2, h3⟩ := CombEquiv.signature_typeD hX h4 hD
    exact ⟨hD, h1, h2, h3, h6⟩

/-- A simple four-polytope with at most eleven vertices has
`g ≤ 1`. -/
theorem toricG2_le_one_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0)
    (h11 : (extremePoints ℝ X).ncard ≤ 11) : toricG2 X ≤ 1 := by
  by_contra hcon
  have := (hX.combEquiv_typeD_of_toricG2_pos h4 hu h11 (by omega)).2.2.2.1
  omega

/-! ### (c): a tetrahedral facet -/

/-- A simple four-polytope with at most ten vertices and a
tetrahedral facet (a face of rank `4` with four extreme points) is a simplex or `Δ_3 × Δ_1`: type D
has no facet with four vertices. -/
theorem combEquiv_of_tetrahedral_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0)
    (h10 : (extremePoints ℝ X).ncard ≤ 10)
    (hT : ∃ G : Face X, G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4) :
    CombEquiv X (simplexModel 4) ∨ CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) := by
  obtain ⟨G, hG, hG4⟩ := hT
  rcases hX.combEquiv_of_charge_eq_zero h4 hu h10 with hS | hA | hD
  · exact Or.inl hS
  · exact Or.inr hA
  · have := (CombEquiv.typeD_faces hX hD).2.1 G hG
    omega

/-- A simple four-polytope with at most ten vertices and a
tetrahedral facet has five or eight vertices. -/
theorem ncard_extremePoints_of_tetrahedral_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0)
    (h10 : (extremePoints ℝ X).ncard ≤ 10)
    (hT : ∃ G : Face X, G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4) :
    (extremePoints ℝ X).ncard = 5 ∨ (extremePoints ℝ X).ncard = 8 := by
  rcases hX.combEquiv_of_tetrahedral_facet h4 hu h10 hT with hS | hA
  · exact Or.inl (CombEquiv.signature_simplex hX h4 hS).1
  · exact Or.inr (CombEquiv.signature_typeA hX h4 hA).1

/-! ### Zero stress at charge two -/

/-- The halfspace `{-δ ≤ -g}` is `{g ≤ δ}`. -/
private theorem setOf_neg_le_neg (g : Module.Dual ℝ E) (δ : ℝ) :
    {x | -δ ≤ (-g) x} = {x | g x ≤ δ} := by
  ext x
  simp

/-- The hypotheses `hgN` and `hgX` at `(-g, -δ)`. -/
private theorem neg_cut (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    (∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, (-g) w = -δ) ∧
      ∃ x ∈ X, (-g) x ≠ -δ := by
  refine ⟨fun w hw ↦ by simp [hgN w hw], ?_⟩
  obtain ⟨x, hx, hgx⟩ := hgX
  exact ⟨x, hx, by simpa using hgx⟩

/-- Each piece `X ∩ {δ ≤ g}` of a cut is a polytope of dimension `4`, hence has at least five
vertices. -/
private theorem five_le_ncard_extremePoints_cut (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : 5 ≤ (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard := by
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hne : (X ∩ {x | δ ≤ g x}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    rw [h0, vectorSpan_empty, finrank_bot] at h41
    omega
  have := (polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN
    hgX).finrank_vectorSpan_add_one_le_ncard
    hne
  omega

/-- The piece `X ∩ {δ ≤ g}` has zero stress, once it has at most eleven vertices: it is simple and
has the tetrahedral facet `conv N`), which type D excludes. -/
private theorem toricG2_cut_eq_zero_of_ncard_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ)
    (h11 : (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard ≤ 11) :
    toricG2 (X ∩ {x | δ ≤ g x}) = 0 := by
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hu1 := charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hnn : 0 ≤ toricG2 (X ∩ {x | δ ≤ g x}) := toricG2_nonneg hX1 (by omega)
  by_contra hne
  obtain ⟨-, -, -, -, h6⟩ := hX1.combEquiv_typeD_of_toricG2_pos h41 hu1 h11 (by omega)
  obtain ⟨K, hK4, hK⟩ := exists_facet_cut_eq_convexHull hX h4 hu hz hgN hgX
  have h := h6 K hK4
  rw [hK, extremePoints_convexHull_nonsimple hX, ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
    at h
  omega

/-- At `(u, z) = (2, 6)` and `f_0 ≤ 12`, for every cut `(g, δ)` of
the charge-two cut, both pieces have at most eleven vertices and zero stress. Since
`f_0(X₁) + f_0(X₂) = f_0(X) + 4 ≤ 16` and each piece has at least five vertices, each has at most
eleven; each piece is simple with a tetrahedral facet, so the simple-polytope clause (b) excludes
positive stress. The piece `X ∩ {g ≤ δ}` is the one at `(-g, -δ)`. -/
theorem toricG2_cut_eq_zero_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (h12 : (extremePoints ℝ X).ncard ≤ 12)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard ≤ 11 ∧ toricG2 (X ∩ {x | δ ≤ g x}) = 0 ∧
      (extremePoints ℝ (X ∩ {x | g x ≤ δ})).ncard ≤ 11 ∧ toricG2 (X ∩ {x | g x ≤ δ}) = 0 := by
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have hadd := ncard_extremePoints_cut_add hX h4 hu hz hgN hgX
  have h5 := five_le_ncard_extremePoints_cut hX h4 hu hz hgN hgX
  have h5' := five_le_ncard_extremePoints_cut hX h4 hu hz hgN' hgX'
  rw [setOf_neg_le_neg] at h5'
  have h1 : (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard ≤ 11 := by omega
  have h2 : (extremePoints ℝ (X ∩ {x | g x ≤ δ})).ncard ≤ 11 := by omega
  have h2' : (extremePoints ℝ (X ∩ {x | -δ ≤ (-g) x})).ncard ≤ 11 := by
    rwa [setOf_neg_le_neg]
  refine ⟨h1, toricG2_cut_eq_zero_of_ncard_le hX h4 hu hz hgN hgX h1, h2, ?_⟩
  have := toricG2_cut_eq_zero_of_ncard_le hX h4 hu hz hgN' hgX' h2'
  rwa [setOf_neg_le_neg] at this

/-- A four-polytope with `(u, z) = (2, 6)` and at most twelve
vertices has `g = 0`: take a cut, then `g = g₁ + g₂` with both pieces
of zero stress. -/
theorem toricG2_eq_zero_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (h12 : (extremePoints ℝ X).ncard ≤ 12) : toricG2 X = 0 := by
  obtain ⟨g, δ, hgN, hgX⟩ := exists_cut_of_flagDefect_eq_six hX h4 hu hz
  obtain ⟨-, h1, -, h2⟩ := toricG2_cut_eq_zero_of_flagDefect_eq_six hX h4 hu hz h12 hgN hgX
  rw [toricG2_eq_cut_add hX h4 hu hz hgN hgX, h1, h2]
  rfl

end PolytopeSet

end KalaiD5
