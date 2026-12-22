/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.FullFacetPrices
public import LeanPool.KalaiD5.Endpoints.SixteenSlackSecond
public import LeanPool.KalaiD5.LocalGeometry.ChargeFourGap
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareSmall

/-!
# The nodes of the saturated sixteen-vertex shore, at one facet

`CentralAt.sixteen_twenty_facet`: for a facet `F` of a centred five-polytope `X` with sixteen
vertices and `f₁(X) < 64`, such that no full facet is of type `Δ₃ × Δ₁` or a pyramid, the signature
`(v, u, e, g, z)` and the square cost `κ` of `F` satisfy the node trichotomy (simplex, unit and
high nodes), the identity `g = v - 3 e + z + u`, the bounds `4 g ≤ 2 u + v² - 3 v`,
`2 g + 2 u ≤ e (e + 1)` and `2 (g + u + v - e) ≤ v (v + 1)`, and `v = 3` exactly at the full
facets, where `u, e ≥ 3`. It uses neither `f₄(X) = 20` nor an excess, so it applies to every
sixteen-vertex shore. All values are integers.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sixteen twenty nodes (b)--(d), at one facet. -/
theorem CentralAt.sixteen_twenty_facet [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) :
    0 ≤ vertexSurplus (F : Set E) ∧ vertexSurplus (F : Set E) ≤ 3 ∧ 0 ≤ charge (F : Set E) ∧
      0 ≤ facetSurplus (F : Set E) ∧ 0 ≤ toricG2 (F : Set E) ∧ 0 ≤ flagDefect (F : Set E) ∧
      toricG2 (F : Set E) = vertexSurplus (F : Set E) - 3 * facetSurplus (F : Set E) +
        flagDefect (F : Set E) + charge (F : Set E) ∧
      4 * toricG2 (F : Set E) ≤ 2 * charge (F : Set E) +
        vertexSurplus (F : Set E) * vertexSurplus (F : Set E) - 3 * vertexSurplus (F : Set E) ∧
      2 * toricG2 (F : Set E) + 2 * charge (F : Set E) ≤
        facetSurplus (F : Set E) * (facetSurplus (F : Set E) + 1) ∧
      2 * (toricG2 (F : Set E) + charge (F : Set E) + vertexSurplus (F : Set E) -
        facetSurplus (F : Set E)) ≤ vertexSurplus (F : Set E) * (vertexSurplus (F : Set E) + 1) ∧
      (vertexSurplus (F : Set E) = 0 ↔ charge (F : Set E) = 0) ∧
      (vertexSurplus (F : Set E) = 0 → facetSurplus (F : Set E) = 0 ∧ toricG2 (F : Set E) = 0 ∧
        squareCost (F : Set E) = 3) ∧
      (charge (F : Set E) = 1 → facetSurplus (F : Set E) = 1 ∧ toricG2 (F : Set E) = 0 ∧
        squareCost (F : Set E) = 0 ∧ 1 ≤ vertexSurplus (F : Set E) ∧ vertexSurplus (F : Set
          E) ≤ 2) ∧
      (2 ≤ charge (F : Set E) → 1 ≤ vertexSurplus (F : Set E) ∧
        3 * toricG2 (F : Set E) ≤ squareCost (F : Set E) ∧
        (vertexSurplus (F : Set E) ≤ 2 → 0 < squareCost (F : Set E)) ∧
        (charge (F : Set E) = 4 → toricG2 (F : Set E) ≤ 1)) ∧
      (vertexSurplus (F : Set E) = 3 ↔ IsFullFacet F) ∧
      (vertexSurplus (F : Set E) = 3 → 3 ≤ charge (F : Set E) ∧ 3 ≤ facetSurplus (F : Set E)) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hFX : (F : Set E) ≠ X := fun h ↦ by
    rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
    omega
  have hB : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX F.isFaceOf hFX
  rw [h16] at hB
  have hv3 : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have he0 := hFp.facetSurplus_nonneg h4
  have hg0 := hFp.toricG2_nonneg (by omega)
  have hz0 := hFp.flagDefect_nonneg h4
  have hid := hFp.toricG2_eq_of_finrank_eq_four h4
  have hb4 := hFp.four_mul_toricG2_le_of_finrank_eq_four h4
  have hD := hFp.disjointFacetPairs_add_le_charge h4
  have hD0 : (0 : ℤ) ≤ disjointFacetPairs (F : Set E) := Int.natCast_nonneg _
  have hpol := hFp.two_mul_toricG2_add_charge_polar_le h4
  have hv2u : vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) := by
    rcases hc.vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull h5 h16 hF with
      h | ⟨hfF, hcF⟩
    · exact h.1
    · exact absurd hcF (hA F hfF)
  have hfullv : vertexSurplus (F : Set E) = 3 → IsFullFacet F := fun h3 ↦
    isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (hF.trans h5.symm) (by
      simp only [vertexSurplus] at h3; omega)
  have hvfull : IsFullFacet F → vertexSurplus (F : Set E) = 3 := fun hfF ↦ by
    have := hc.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hfF
    simp only [vertexSurplus]; omega
  have hv1 := hFp.one_le_vertexSurplus_of_two_le_charge h4
  refine ⟨hv0, hv3, hu0, he0, hg0, hz0, hid, by nlinarith, by linarith, hpol, ?_, ?_, ?_, ?_,
    ⟨hfullv, hvfull⟩, ?_⟩
  · refine ⟨fun hv ↦ (hFp.squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv).1, fun hu ↦ ?_⟩
    by_contra hv
    omega
  · intro hv
    obtain ⟨-, hg, -, -, -, hκ⟩ := hFp.squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv
    exact ⟨(hFp.natCard_bipyramids_eq_zero_of_vertexSurplus_eq_zero h4 hv).1, hg, hκ⟩
  · intro hu
    obtain ⟨he, hg, hvz⟩ := hFp.signature_of_charge_eq_one h4 hu hv3
    exact ⟨he, hg, (hFp.squareCost_eq_zero_of_charge_eq_one h4 hu hv3).2.2, by omega, by omega⟩
  · intro hu
    have hnp : vertexSurplus (F : Set E) = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a :=
      fun h3 ↦ hpyr F (hfullv h3)
    have h3g := hc.three_mul_toricG2_le_squareCost_of_ncard_eq_sixteen hX hfull h5 h16 hpyr hF hu
    refine ⟨hv1 hu, h3g, fun hv ↦ ?_, fun hu4 ↦ ?_⟩
    · rcases (show 0 < squareCost (F : Set E) ∨ squareCost (F : Set E) = 0 by omega) with h | h
      · exact h
      · have := (hFp.signature_of_squareCost_eq_zero h4 hv3 hu hnp h).1
        omega
    · exact hFp.toricG2_le_one_of_charge_eq_four h4 (by simp only [vertexSurplus] at hv3; omega) hu4
  · intro h3
    exact hc.three_le_charge_and_facetSurplus_of_isFullFacet hX hfull h5 h16 h64 hA hpyr
      (hfullv h3)

end KalaiD5
