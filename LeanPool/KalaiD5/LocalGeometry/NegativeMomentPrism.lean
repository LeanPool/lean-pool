/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces

/-!
# A prism facet from a negative moment

* `PolytopeSet.exists_prism_facet_of_two_mul_charge_lt`: a four-polytope `F` whose facets have at
  most six vertices and with `2 u < v + e + g` has a facet of type `Δ₂ × Δ₁`. The facet moments
  `θ(K) = f₂(K) - f₀(K)` sum to `2 u - v - e - g < 0`
  (`PolytopeSet.finsum_natCard_rank_three_sub_ncard_ridges`), so some facet `K` has `θ(K) < 0`, and
  `PolytopeSet.combEquiv_prism_of_natCard_facets_lt` recognises the prism.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **The prism ridge of negative moment lemma**: a four-polytope whose facets have at most six
vertices and with `2u < v + e + g` has a facet of type `Δ₂ × Δ₁`. -/
theorem exists_prism_facet_of_two_mul_charge_lt {F : Set E} (hF : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4)
    (hcap : ∀ R : Face F, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard ≤ 6)
    (hneg : 2 * charge F < vertexSurplus F + facetSurplus F + toricG2 F) :
    ∃ R : Face F, R.rank = 4 ∧ CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hnn : ∀ S : {S : Face F // S.rank = 4},
      0 ≤ (Nat.card {K : Face ((S : Face F) : Set E) // K.rank = 3} : ℤ) -
        (extremePoints ℝ ((S : Face F) : Set E)).ncard := fun S ↦ by
    by_contra hlt
    have hS : PolytopeSet ((S : Face F) : Set E) := S.val.isFaceOf.polytopeSet hF
    have h3 : finrank ℝ (vectorSpan ℝ ((S : Face F) : Set E)) = 3 :=
      S.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) S.property
    exact hno S.val S.property (hS.combEquiv_prism_of_natCard_facets_lt h3 (hcap S.val S.property)
        (by omega))
  have h0 := finsum_nonneg hnn
  rw [hF.finsum_natCard_rank_three_sub_ncard_ridges h4] at h0
  omega

end PolytopeSet

end KalaiD5
