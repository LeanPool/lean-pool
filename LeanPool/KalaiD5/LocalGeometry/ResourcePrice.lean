/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.SimpleTetrahedron
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress

/-!
# Two exceptions to the resource price

Write `v = vertexSurplus X`, `e = facetSurplus X`, `u = charge X`, `z = flagDefect X`,
`g = toricG2 X`; `X` is a polytope of dimension `4`.
* `PolytopeSet.resource_price_of_nine` (a), the nine-vertex cap: if `v ≤ 4` then `g ≤ z` (that is
  `u + v ≤ 3 e`), or `(v, u, z, e, g)` is `(4, 0, 0, 1, 1)`, with `X` combinatorially
  `Δ_2 × Δ_2` (type D), or `(4, 9, 0, 4, 1)`.
* `PolytopeSet.two_mul_toricG2_le_flagDefect_of_eight` (b), the eight-vertex cap: if `v ≤ 3` then
  `2 g ≤ z` (that is `u + v + g ≤ 3 e`).

Proof: two packing inequalities, (P) `g + u ≤ binom (e + 1) 2` (the packing theorem (e) with
`d ≥ 0`) and (P°) `g + u + v - e ≤ binom (v + 1) 2` (the intrinsic polar lemma (e)), together with
the identity `g = v - 3 e + z + u` (`toricG2_eq_of_finrank_eq_four`), leave integer arithmetic. The
first exception is recognised by `combEquiv_typeD_of_toricG2_pos`; in (b), the case `e = 1` uses
`three_mul_toricG2_le`. The equivalent forms `u + v ≤ 3 e` and `u + v + g ≤ 3 e` are not stated
separately.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The integer arithmetic of the resource price theorem (a): `(P)`, `(P°)` and `g = v - 3 e + z +
u` with `g > z` and `v ≤ 4` force `v = 4`, `z = 0`, `g = 1` and `(e, u) = (1, 0)` or `(4, 9)`. -/
private theorem resource_price_arith_nine {v u z e g D : ℤ} (hg : g = v - 3 * e + z + u)
    (hv0 : 0 ≤ v) (hv : v ≤ 4) (hu : 0 ≤ u) (hz : 0 ≤ z) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hP : D + 2 * g + 2 * u ≤ e * (e + 1)) (hP' : 2 * (g + u + v - e) ≤ v * (v + 1))
    (hgz : z < g) :
    v = 4 ∧ z = 0 ∧ g = 1 ∧ ((e = 1 ∧ u = 0) ∨ (e = 4 ∧ u = 9)) := by
  interval_cases v
  all_goals
    have he4 : e ≤ 4 := by omega
    interval_cases e <;> omega

/-- The integer arithmetic of the resource price theorem (b): `(P)`, `(P°)`, `3 g ≤ v + e (e - 2)`
and `g = v - 3 e + z + u` with `v ≤ 3` give `2 g ≤ z`. -/
private theorem resource_price_arith_eight {v u z e g D : ℤ} (hg : g = v - 3 * e + z + u)
    (hv0 : 0 ≤ v) (hv : v ≤ 3) (hu : 0 ≤ u) (hz : 0 ≤ z) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hP : D + 2 * g + 2 * u ≤ e * (e + 1)) (hP' : 2 * (g + u + v - e) ≤ v * (v + 1))
    (h3 : 3 * g ≤ v + e * (e - 2)) : 2 * g ≤ z := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  interval_cases v
  all_goals
    have he4 : e ≤ 3 := by omega
    interval_cases e <;> omega

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
include hX h4

/-- **Part (a), nine-vertex cap.** For a polytope `X` of dimension `4` with
`v ≤ 4`, `g ≤ z` (equivalently `u + v ≤ 3 e`), except possibly for the signatures
`(v, u, z, e, g) = (4, 0, 0, 1, 1)`, where `X` is of type D, `Δ_2 × Δ_2`, and `(4, 9, 0, 4, 1)`. -/
theorem resource_price_of_nine (h9 : vertexSurplus X ≤ 4) :
    toricG2 X ≤ flagDefect X ∨
      (vertexSurplus X = 4 ∧ charge X = 0 ∧ flagDefect X = 0 ∧ facetSurplus X = 1 ∧
        toricG2 X = 1 ∧ CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) ∨
      (vertexSurplus X = 4 ∧ charge X = 9 ∧ flagDefect X = 0 ∧ facetSurplus X = 4 ∧
        toricG2 X = 1) := by
  by_cases hgz : toricG2 X ≤ flagDefect X
  · exact Or.inl hgz
  replace hgz := not_le.mp hgz
  have hP := hX.disjointFacetPairs_add_le_charge h4
  have hP' := hX.two_mul_toricG2_add_charge_polar_le h4
  obtain ⟨hv, hz, hg, he⟩ := resource_price_arith_nine (hX.toricG2_eq_of_finrank_eq_four h4)
    (hX.vertexSurplus_nonneg h4) h9 (hX.charge_nonneg_of_finrank_eq_four h4)
    (hX.flagDefect_nonneg h4) (hX.facetSurplus_nonneg h4) (Int.natCast_nonneg _)
    hP hP' hgz
  rcases he with ⟨he, hu⟩ | ⟨he, hu⟩
  · refine Or.inr (Or.inl ⟨hv, hu, hz, he, hg, ?_⟩)
    refine (hX.combEquiv_typeD_of_toricG2_pos h4 hu ?_ (by omega)).1
    simp only [vertexSurplus] at hv
    omega
  · exact Or.inr (Or.inr ⟨hv, hu, hz, he, hg⟩)

/-- **Part (b), eight-vertex cap.** For a polytope `X` of dimension `4` with
`v ≤ 3`, `2 g ≤ z` (equivalently `u + v + g ≤ 3 e`). -/
theorem two_mul_toricG2_le_flagDefect_of_eight (h8 : vertexSurplus X ≤ 3) :
    2 * toricG2 X ≤ flagDefect X :=
  resource_price_arith_eight (hX.toricG2_eq_of_finrank_eq_four h4) (hX.vertexSurplus_nonneg h4) h8
    (hX.charge_nonneg_of_finrank_eq_four h4) (hX.flagDefect_nonneg h4)
    (hX.facetSurplus_nonneg h4) (Int.natCast_nonneg _)
    (hX.disjointFacetPairs_add_le_charge h4) (hX.two_mul_toricG2_add_charge_polar_le h4)
    (hX.three_mul_toricG2_le h4)

end PolytopeSet

end KalaiD5
