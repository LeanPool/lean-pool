/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# The type `E` by its surpluses

`X` is a polytope of dimension `4`, with `v = vertexSurplus X`, `u = charge X`,
`z = flagDefect X`, `e = facetSurplus X` and `g = toricG2 X`. The type `E`
is `pyr² (Δ₁ × Δ₁)`, the model `pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)`.

* (a) `PolytopeSet.combEquiv_typeE_iff`: `X` has type `E` iff `v = e = 1`. A polytope with
  `d + 2 = 6` facets has type `pyr^h (Δ_p × Δ_q)` with `p, q ≥ 1`, `p + q + h = 4`, and then
  `f₀ = (p + 1) (q + 1) + h = pq + 5`; so `v = 1` forces `p = q = 1`, `h = 2`.
* (b) `PolytopeSet.two_le_three_mul_charge_sub_flagDefect`: if `v = e = 1`, then `3u - z ≥ 2`.
  `u = 0` is excluded by the small-signature classification, `u = 1` gives `z = 1`, and for
  `u ≥ 2`, `g = z + u - 2` and `4g ≤ 2u - 2` give `4z ≤ 6 - 2u`.

Everything is general: no dimension-five hypothesis. All counts are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The model `E = pyr² (Δ₁ × Δ₁)` is a polytope. -/
private theorem polytopeSet_typeE :
    PolytopeSet (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) :=
  polytopeSet_pyrModel ((polytopeSet_simplexModel 1).prod (polytopeSet_simplexModel 1)) 2

/-- **(a)**: a polytope `X` of dimension `4` has type
`E = pyr² (Δ₁ × Δ₁)` iff its vertex and facet surpluses are both `1`, i.e. it has six vertices
and six faces of rank `4`. Conversely to the counts of the model, the `d + 2` facet classification
gives the
type `pyr^h (Δ_p × Δ_q)` with `p + q + h = 4`, whose `pq + 5` vertices force `p = q = 1`. -/
theorem combEquiv_typeE_iff (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) ↔
      vertexSurplus X = 1 ∧ facetSurplus X = 1 := by
  constructor
  · intro h
    have hv := h.natCard_rank_eq hX polytopeSet_typeE 1
    have he := h.natCard_rank_eq hX polytopeSet_typeE 4
    rw [hX.natCard_rank_eq_one, polytopeSet_typeE.natCard_rank_eq_one,
      ncard_extremePoints_pyrModel_simplexModel_prod] at hv
    rw [natCard_facets_pyrModel_simplexModel_prod le_rfl le_rfl 2] at he
    simp only [vertexSurplus, facetSurplus, hv, he]
    norm_num
  · rintro ⟨hv, he⟩
    have hf : Nat.card {G : Face X // G.rank = 4} = 4 + 2 := by
      simp only [facetSurplus] at he
      omega
    obtain ⟨p, q, h, hp, hq, hpqh, hE⟩ := hX.exists_combEquiv_pyrModel_of_natCard_facets h4 hf
    have hP := polytopeSet_pyrModel
      ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)) h
    have h0 := hE.natCard_rank_eq hX hP 1
    rw [hX.natCard_rank_eq_one, hP.natCard_rank_eq_one,
      ncard_extremePoints_pyrModel_simplexModel_prod] at h0
    simp only [vertexSurplus] at hv
    have hp3 : p ≤ 3 := by omega
    have hq3 : q ≤ 3 := by omega
    obtain ⟨rfl, rfl, rfl⟩ : p = 1 ∧ q = 1 ∧ h = 2 := by
      interval_cases p <;> interval_cases q <;> omega
    exact hE

/-- **(b)**: a polytope `X` of dimension `4` with `v = e = 1` has
`3u - z ≥ 2`. Here `u ≥ 0`; `u = 0` would force `f₀ = 5` or `f₀ ≥ 8`; `u = 1` gives `z = 1`; and for
`u ≥ 2`,
`g = v - 3e + z + u = z + u - 2` and `4g ≤ 2u + v² - 3v = 2u - 2` give `4z ≤ 6 - 2u`, so `3u - z ≥
2`. -/
theorem two_le_three_mul_charge_sub_flagDefect (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 1) (he : facetSurplus X = 1) :
    2 ≤ 3 * charge X - flagDefect X := by
  have hu := hX.charge_nonneg_of_finrank_eq_four h4
  have hz := hX.flagDefect_nonneg h4
  rcases (show charge X = 0 ∨ charge X = 1 ∨ 2 ≤ charge X by omega) with hu0 | hu1 | hu2
  · have h0 := hX.ncard_extremePoints_of_charge_eq_zero h4 hu0
    simp only [vertexSurplus] at hv
    omega
  · obtain ⟨-, -, h⟩ := hX.signature_of_charge_eq_one h4 hu1 (by omega)
    omega
  · have hg := hX.toricG2_eq_of_finrank_eq_four h4
    have hb := hX.four_mul_toricG2_le_of_finrank_eq_four h4
    rw [hv, he] at hg
    rw [hv] at hb
    norm_num at hb
    omega

end PolytopeSet

end KalaiD5
