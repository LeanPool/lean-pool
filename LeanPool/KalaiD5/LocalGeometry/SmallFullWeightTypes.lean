/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight
public import LeanPool.KalaiD5.LocalGeometry.TypeESignature

/-!
# The square costs of the low types `S`, `E`, `L`

The low nodes are simplices, `E` and `L`, whose square costs are respectively `3, 0, 0`. The
statements of parts (a), (b) of the lemma are in `KalaiD5/LocalGeometry/SmallFullWeight.lean`.

`X` is a polytope of dimension `4`, and `CombEquiv X Y` says `X` and `Y` have the same face
lattice. The types are the models `S = Δ₄` (`simplexModel 4`), `E = pyr² (Δ₁ × Δ₁)` and
`L = pyr¹ (Δ₂ × Δ₁)`. They enter only through their counts of vertices and facets:

* `CombEquiv.squareCost_simplex`: type `S` has `v = 0` (`CombEquiv.signature_simplex`), so
  `κ = 3` by `PolytopeSet.squareCost_eq_three_of_vertexSurplus_eq_zero`.
* `CombEquiv.squareCost_typeE`: type `E` has `v = e = 1` (`PolytopeSet.combEquiv_typeE_iff`).
* `CombEquiv.squareCost_typeL`: type `L` has `7` vertices and `2 + 1 + 1 + 2 = 6` facets
  (`ncard_extremePoints_pyrModel_simplexModel_prod`, `natCard_facets_pyrModel_simplexModel_prod`,
  `CombEquiv.natCard_rank_eq`), so `v = 2` and `e = 1`.
* For `E` and `L`, packing (`disjointFacetPairs_add_le_charge`) gives `g + u ≤ 1`, and `u ≠ 0`
  since a simple four-polytope has five or at least eight vertices
  (`ncard_extremePoints_of_charge_eq_zero`); so `u = 1` and
  `PolytopeSet.squareCost_eq_zero_of_charge_eq_one` gives `κ = 0`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A four-polytope with `e = 1` and six or seven vertices has charge `1`. Packing gives `D + 2 g +
2 u ≤ e (e + 1) = 2` with `D, g ≥ 0`, so `u ≤ 1`; `u ≥ 0`;
and `u = 0` would give five or at least eight vertices. -/
private theorem charge_eq_one_of_facetSurplus_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X = 1) (hv1 : 1 ≤ vertexSurplus X)
    (hv2 : vertexSurplus X ≤ 2) : charge X = 1 := by
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  have hg := hX.toricG2_nonneg (by omega)
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  rw [he] at hpack
  have hne : charge X ≠ 0 := fun hu ↦ by
    have := hX.ncard_extremePoints_of_charge_eq_zero h4 hu
    simp only [vertexSurplus] at hv1 hv2
    omega
  omega

end PolytopeSet

namespace CombEquiv

/-- Type `S = Δ₄`: a four-polytope of the type of a simplex has
square cost `κ = 3`. -/
theorem squareCost_simplex (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hS : CombEquiv X (simplexModel 4)) : squareCost X = 3 := by
  obtain ⟨-, hv, -⟩ := CombEquiv.signature_simplex hX h4 hS
  exact (hX.squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv).2.2.2.2.2

/-- Type `E = pyr² (Δ₁ × Δ₁)`: a four-polytope of this type has
charge `1` and square cost `κ = 0`. -/
theorem squareCost_typeE (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hE : CombEquiv X (KalaiD5.pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1))) :
    charge X = 1 ∧ squareCost X = 0 := by
  obtain ⟨hv, he⟩ := (hX.combEquiv_typeE_iff h4).1 hE
  have hu := hX.charge_eq_one_of_facetSurplus_eq_one h4 he (by omega) (by omega)
  exact ⟨hu, (hX.squareCost_eq_zero_of_charge_eq_one h4 hu (by omega)).2.2⟩

/-- Type `L = pyr¹ (Δ₂ × Δ₁)`: a four-polytope of this type has
charge `1` and square cost `κ = 0`. The model has `(2 + 1) (1 + 1) + 1 = 7` vertices and
`2 + 1 + 1 + 2 = 6` facets, so `v = 2` and `e = 1`. -/
theorem squareCost_typeL (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hL : CombEquiv X (KalaiD5.pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1))) :
    charge X = 1 ∧ squareCost X = 0 := by
  have hP := polytopeSet_pyrModel
    ((polytopeSet_simplexModel 2).prod (polytopeSet_simplexModel 1)) 1
  have hv := hL.natCard_rank_eq hX hP 1
  have he := hL.natCard_rank_eq hX hP 4
  rw [hX.natCard_rank_eq_one, hP.natCard_rank_eq_one,
    ncard_extremePoints_pyrModel_simplexModel_prod] at hv
  rw [natCard_facets_pyrModel_simplexModel_prod (by norm_num) le_rfl 1] at he
  have hv2 : vertexSurplus X = 2 := by simp [vertexSurplus, hv]
  have he1 : facetSurplus X = 1 := by simp [facetSurplus, he]
  have hu := hX.charge_eq_one_of_facetSurplus_eq_one h4 he1 (by omega) (by omega)
  exact ⟨hu, (hX.squareCost_eq_zero_of_charge_eq_one h4 hu (by omega)).2.2⟩

end CombEquiv

end KalaiD5
