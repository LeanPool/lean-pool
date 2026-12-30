/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# Simple and unit-charge four-polytopes

Write `u = charge X`, `f_0 = (extremePoints ℝ X).ncard`.
* `PolytopeSet.combEquiv_of_charge_eq_zero`: a simple four-polytope (`u = 0`) with at most ten
  vertices is combinatorially equivalent to `Δ_4`, `Δ_3 × Δ_1` or `Δ_2 × Δ_2` (types S, A, D).
* `PolytopeSet.combEquiv_of_charge_eq_one`: a four-polytope with `u = 1` and at most eight
  vertices is combinatorially equivalent to `pyr² (Δ_1 × Δ_1)` or `pyr¹ (Δ_2 × Δ_1)` (types E, L).

Route. The small-signature classification gives `(v, e)`, so the number of facets is `5` or `6`.
Five facets
give a simplex (`combEquiv_simplexModel_of_natCard_facets`); six facets give
`pyr^h (Δ_p × Δ_q)` (`exists_combEquiv_pyrModel_of_natCard_facets`. Types
preserve vertex counts (`CombEquiv.natCard_rank_eq`), and the model has `(p + 1) (q + 1) + h`
vertices, which singles out `(p, q, h)`. The factors are swapped by `combEquiv_prod_comm`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The standard simplex model is a polytope. -/
private theorem polytopeSet_simplexModel' (n : ℕ) : PolytopeSet (simplexModel n) := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  rw [hs]
  exact polytopeSet_closedInterior s

/-- The model `pyr^h (Δ_p × Δ_q)` is a polytope. -/
private theorem polytopeSet_pyrModel_prod' (p q h : ℕ) :
    PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
  polytopeSet_pyrModel ((polytopeSet_simplexModel' p).prod (polytopeSet_simplexModel' q)) h

/-- A four-polytope with six facets and `f_0` vertices is combinatorially equivalent to
`pyr^h (Δ_p × Δ_q)` with `p, q ≥ 1`, `p + q + h = 4` and `(p + 1) (q + 1) + h = f_0`. -/
private theorem exists_combEquiv_pyrModel_of_six_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hf : facetSurplus X = 1) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = 4 ∧
      (p + 1) * (q + 1) + h = (extremePoints ℝ X).ncard ∧
      CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q)) := by
  have hq : Nat.card {G : Face X // G.rank = 4} = 4 + 2 := by
    simp only [facetSurplus] at hf
    omega
  obtain ⟨p, q, h, hp, hq', hs, hc⟩ := hX.exists_combEquiv_pyrModel_of_natCard_facets h4 hq
  refine ⟨p, q, h, hp, hq', hs, ?_, hc⟩
  rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← hX.natCard_rank_eq_one,
    ← (polytopeSet_pyrModel_prod' p q h).natCard_rank_eq_one]
  exact (hc.natCard_rank_eq hX (polytopeSet_pyrModel_prod' p q h) 1).symm

/-- A four-polytope with charge `0` (a simple polytope) and at most
ten vertices is combinatorially equivalent to `Δ_4`, `Δ_3 × Δ_1` or `Δ_2 × Δ_2`
(types S, A, D). -/
theorem combEquiv_of_charge_eq_zero {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 0)
    (h10 : (extremePoints ℝ X).ncard ≤ 10) :
    CombEquiv X (simplexModel 4) ∨ CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∨
      CombEquiv X (simplexModel 2 ×ˢ simplexModel 2) := by
  have hv : vertexSurplus X ≤ 5 := by simp only [vertexSurplus]; omega
  obtain ⟨-, h⟩ := hX.signature_of_charge_eq_zero h4 hu hv
  simp only [vertexSurplus] at h
  by_cases he : facetSurplus X = 0
  · -- five facets: a simplex
    left
    have hne : X.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro rfl
      rw [vectorSpan_empty, finrank_bot] at h4
      omega
    refine (hX.combEquiv_simplexModel_of_natCard_facets hne h4 ?_).1
    simp only [facetSurplus] at he
    omega
  · -- six facets: `pyr^h (Δ_p × Δ_q)`, and the vertex count forces `h = 0`
    right
    obtain ⟨p, q, k, hp, hq, hs, hn, hc⟩ :=
      hX.exists_combEquiv_pyrModel_of_six_facets h4 (by omega)
    have hp3 : p ≤ 3 := by omega
    have hq3 : q ≤ 3 := by omega
    have hpqk : k = 0 ∧ ((p = 3 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2)) := by
      interval_cases p <;> interval_cases q <;> omega
    obtain ⟨rfl, hpq⟩ := hpqk
    have hc' := hc.trans (combEquiv_pyrModel_zero
      ((polytopeSet_simplexModel' p).prod (polytopeSet_simplexModel' q)))
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hc'
    · exact Or.inl (hc'.trans (combEquiv_prod_comm _ _))
    · exact Or.inr hc'

/-- A four-polytope with charge `1` and at most eight vertices is
combinatorially equivalent to `pyr² (Δ_1 × Δ_1)` or `pyr¹ (Δ_2 × Δ_1)` (types E, L). -/
theorem combEquiv_of_charge_eq_one {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 1)
    (h8 : (extremePoints ℝ X).ncard ≤ 8) :
    CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) ∨
      CombEquiv X (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) := by
  have hv : vertexSurplus X ≤ 3 := by simp only [vertexSurplus]; omega
  obtain ⟨he, -, h⟩ := hX.signature_of_charge_eq_one h4 hu hv
  simp only [vertexSurplus] at h
  obtain ⟨p, q, k, hp, hq, hs, hn, hc⟩ := hX.exists_combEquiv_pyrModel_of_six_facets h4 he
  have hp3 : p ≤ 3 := by omega
  have hq3 : q ≤ 3 := by omega
  have hpqk : (p = 1 ∧ q = 1 ∧ k = 2) ∨ (p = 2 ∧ q = 1 ∧ k = 1) ∨ (p = 1 ∧ q = 2 ∧ k = 1) := by
    interval_cases p <;> interval_cases q <;> omega
  rcases hpqk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl hc
  · exact Or.inr hc
  · refine Or.inr (hc.trans ?_)
    exact CombEquiv.pyrModel
      ((polytopeSet_simplexModel' 1).prod (polytopeSet_simplexModel' 2))
      ((polytopeSet_simplexModel' 2).prod (polytopeSet_simplexModel' 1))
      (combEquiv_prod_comm _ _) 1

end PolytopeSet

end KalaiD5
