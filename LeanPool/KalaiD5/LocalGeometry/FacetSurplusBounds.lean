/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalPolar
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.Geometry.FewFacets

/-!
# Vertex surplus against facet surplus for small four-polytopes

For a polytope `X` of dimension `4` in any real vector space, with `v = vertexSurplus X`,
`e = facetSurplus X`:
* `PolytopeSet.vertexSurplus_le_four_mul_facetSurplus`: `f_0 ≤ 11` gives `v ≤ 4 e`;
* `PolytopeSet.vertexSurplus_le_two_mul_facetSurplus_or_typeA`: `f_0 ≤ 9` and `X` not of type D
  (`Δ_2 × Δ_2`) give `v ≤ 2 e`, or `X` has type A (`Δ_3 × Δ_1`) and `(v, e) = (3, 1)`.

Route. `e ≥ 0` (`facetSurplus_nonneg`) and `X` has `e + 5` facets. For `e = 0`, `X` has `4 + 1`
facets, so `f_0 = 5` (`ncard_extremePoints_of_natCard_facets_eq_add_one`) and `v = 0`. For `e = 1`,
`X` has `4 + 2` facets, so `X` has the type of `pyr^h (Δ_p × Δ_q)` with `p, q ≥ 1`, `p + q + h = 4`
(`exists_combEquiv_pyrModel_of_natCard_facets`); its vertex count `(p + 1) (q + 1) + h` is
transported along the type (`CombEquiv.natCard_rank_eq`), so `v = p q ≤ 4`, with `p q = 4` giving
type D and `p q = 3` giving type A. For `e ≥ 2`, `v = f_0 - 5` is bounded by the hypothesis.
All quantities are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The model `pyr^h (Δ_p × Δ_q)` is a polytope. -/
private theorem polytopeSet_pyrModel_simplexModel_prod (p q h : ℕ) :
    PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
  polytopeSet_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)) h

/-- A four-polytope with facet surplus `1` has the type of `pyr^h (Δ_p × Δ_q)` with `p, q ≥ 1`,
`p + q + h = 4`, and vertex surplus `p q`. -/
private theorem exists_vertexSurplus_eq_mul_of_facetSurplus_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X = 1) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = 4 ∧ vertexSurplus X = (p : ℤ) * q ∧
      CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q)) := by
  have hq : Nat.card {G : Face X // G.rank = 4} = 4 + 2 := by
    simp only [facetSurplus] at he
    omega
  obtain ⟨p, q, h, hp, hq', hs, hc⟩ := hX.exists_combEquiv_pyrModel_of_natCard_facets h4 hq
  have hcard : (extremePoints ℝ X).ncard = (p + 1) * (q + 1) + h := by
    rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← hX.natCard_rank_eq_one,
      ← (polytopeSet_pyrModel_simplexModel_prod p q h).natCard_rank_eq_one]
    exact hc.natCard_rank_eq hX (polytopeSet_pyrModel_simplexModel_prod p q h) 1
  refine ⟨p, q, h, hp, hq', hs, ?_, hc⟩
  simp only [vertexSurplus, hcard]
  push_cast
  have : (p : ℤ) + q + h = 4 := by exact_mod_cast hs
  linear_combination this

/-- **Part (a)**: a four-polytope with at most `11` vertices has
`v ≤ 4 e`. -/
theorem vertexSurplus_le_four_mul_facetSurplus (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h11 : (extremePoints ℝ X).ncard ≤ 11) :
    vertexSurplus X ≤ 4 * facetSurplus X := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    omega
  have he := hX.facetSurplus_nonneg h4
  have hv : vertexSurplus X = ((extremePoints ℝ X).ncard : ℤ) - 5 := rfl
  rcases (show facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ 2 ≤ facetSurplus X by omega) with
    h0 | h1 | h2
  · have hq : Nat.card {G : Face X // G.rank = 4} = 4 + 1 := by
      simp only [facetSurplus] at h0
      omega
    have := hX.ncard_extremePoints_of_natCard_facets_eq_add_one hne h4 hq
    omega
  · obtain ⟨p, q, h, hp, hq, hs, hv', -⟩ :=
      hX.exists_vertexSurplus_eq_mul_of_facetSurplus_eq_one h4 h1
    have : p * q ≤ 4 := by
      have hp3 : p ≤ 3 := by omega
      have hq3 : q ≤ 3 := by omega
      interval_cases p <;> interval_cases q <;> omega
    have : (p : ℤ) * q ≤ 4 := by exact_mod_cast this
    omega
  · omega

/-- **Part (b)**: a four-polytope with at most `9` vertices, not of type D
(`Δ_2 × Δ_2`), has `v ≤ 2 e`, or has type A (`Δ_3 × Δ_1`) with `(v, e) = (3, 1)`. -/
theorem vertexSurplus_le_two_mul_facetSurplus_or_typeA (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hD : ¬ CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) :
    vertexSurplus X ≤ 2 * facetSurplus X ∨
      (CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧ vertexSurplus X = 3 ∧
        facetSurplus X = 1) := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    omega
  have he := hX.facetSurplus_nonneg h4
  have hv : vertexSurplus X = ((extremePoints ℝ X).ncard : ℤ) - 5 := rfl
  rcases (show facetSurplus X = 0 ∨ facetSurplus X = 1 ∨ 2 ≤ facetSurplus X by omega) with
    h0 | h1 | h2
  · have hq : Nat.card {G : Face X // G.rank = 4} = 4 + 1 := by
      simp only [facetSurplus] at h0
      omega
    have := hX.ncard_extremePoints_of_natCard_facets_eq_add_one hne h4 hq
    left
    omega
  · obtain ⟨p, q, h, hp, hq, hs, hv', hc⟩ :=
      hX.exists_vertexSurplus_eq_mul_of_facetSurplus_eq_one h4 h1
    have hp3 : p ≤ 3 := by omega
    have hq3 : q ≤ 3 := by omega
    have hpq : p * q ≤ 4 := by
      interval_cases p <;> interval_cases q <;> omega
    have hpq' : (p : ℤ) * q = (p * q : ℕ) := by push_cast; rfl
    have hle : p * q = 4 ∨ p * q = 3 ∨ p * q ≤ 2 := by omega
    rcases hle with h44 | h33 | h22
    · exfalso
      have hpq2 : p = 2 ∧ q = 2 := by
        interval_cases p <;> interval_cases q <;> omega
      obtain ⟨rfl, rfl⟩ := hpq2
      have hh : h = 0 := by omega
      subst hh
      exact hD (hc.trans (combEquiv_pyrModel_zero
        ((polytopeSet_simplexModel 2).prod (polytopeSet_simplexModel 2))))
    · right
      have hpq13 : (p = 1 ∧ q = 3 ∧ h = 0) ∨ (p = 3 ∧ q = 1 ∧ h = 0) := by
        interval_cases p <;> interval_cases q <;> omega
      refine ⟨?_, by rw [hv', hpq']; omega, h1⟩
      rcases hpq13 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (hc.trans (combEquiv_pyrModel_zero
          ((polytopeSet_simplexModel 1).prod (polytopeSet_simplexModel 3)))).trans
          (combEquiv_prod_comm _ _)
      · exact hc.trans (combEquiv_pyrModel_zero
          ((polytopeSet_simplexModel 3).prod (polytopeSet_simplexModel 1)))
    · left
      omega
  · left
    omega

end PolytopeSet

end KalaiD5
