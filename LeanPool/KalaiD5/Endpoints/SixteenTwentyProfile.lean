/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowSixteenTwenty
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Recognition.FullProductsResidual

/-!
# The saturated `(16, 20)` profile and its ledger

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space with `s(P) = 243`,
sixteen vertices and twenty facets, on the residual side (`ResidualSide P`). Write `X = P`, `Y =
P°`,
`k = incidenceSurplus X`, and `G_X`, `G_Y` for the `g₂^tor` pair sums over the antipodal facet
pairs.

* `CentralAt.sixteen_twenty_profile`: `x(X) = 36`, `x(Y) = 24`, `q = 0` and the slack inequality
  `2 k + 2 G_Y + 4 G_X ≤ 20`. The hypothesis is `ResidualSide`, not `Residual`: the row `(20, 16)`
  applies the lemma at the polar. The lower bound `x(X) ≥ 36` is
  `thirty_six_le_excess_of_ncard_eq_sixteen` (which needs `ResidualSide.not_combEquiv_three_one` and
  `ResidualSide.noFullPyramid`), the upper bound is `nine_mul_excess_add_le_of_ncard_eq_sixteen`,
  and
  `q = 0` comes from `sublevel_ledger`.
* `CentralAt.sixteen_twenty_ledger`: for a sixteen-vertex, twenty-facet polytope with `x(X) = 36`
  and `x(Y) = 24`, the fifteen identities and inequalities for `deficit`, `f₂`, the ten antipodal
  facet pairs, `B_X`, `S_X`, the charge sums, `G_X`, `G_Y`, `k`, the polar scalar cut and the
  polygon-defect balance `τ(X) + τ(Y) + V = 4 k + 10`.

No hypothesis supplies an excess, a stress sum or `q`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Sixteen twenty profile**: a polytope with `s(P) = 243`, sixteen vertices and twenty
facets, centred at `0` in a five-dimensional space, on the residual side, has `x(P) = 36`,
`x(P°) = 24`, `q = 0` and `2 k + 2 G_Y + 4 G_X ≤ 20`. -/
theorem CentralAt.sixteen_twenty_profile [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hR : ResidualSide P)
    (h243 : faceCount P = 243) (hn : fv P 1 = 16) (hm : fv P 5 = 20) :
    excess P = 36 ∧ excess (polar P) = 24 ∧ deficit P = 0 ∧
      2 * incidenceSurplus P +
          2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π +
          4 * ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ≤ 20 := by
  obtain ⟨hq, hxy, hx4, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hA := hR.not_combEquiv_three_one hP hfull hc h5 h243.le
  have h36 := hc.thirty_six_le_excess_of_ncard_eq_sixteen hP hfull h5 h16 hA
    fun G hG R a ↦ hR.noFullPyramid h5 G hG R a
  have ha := hc.nine_mul_excess_add_le_of_ncard_eq_sixteen hP hfull h5 h16
  have hGX := hP.finsum_pairLift_toricG2_nonneg
  have hGY := (hP.polytopeSet_polar (hc.core_zero hP hfull)).finsum_pairLift_toricG2_nonneg
  omega

/-- **Sixteen twenty nodes (a)**: the ledger of a sixteen-vertex, twenty-facet polytope `X`
centred at `0` with `x(X) = 36` and `x(X°) = 24`, in `ℤ`: fifteen identities and inequalities for
`q`, `f₂`, the ten antipodal facet pairs, `B_X = 18 + k`, `S_X = 12`, the charge sums, `G_X`, `G_Y`,
`k`, the polar scalar cut and `τ(X) + τ(Y) + V = 4 k + 10`. -/
theorem CentralAt.sixteen_twenty_ledger [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 20) (hx : excess X = 36)
    (hy : excess (polar X) = 24) :
    deficit X = 0 ∧ fv X 2 = 58 ∧ Nat.card (AntipodalPairs X 5) = 10 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
        18 + incidenceSurplus X ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 12 ∧
      4 * chargeSum X = 52 + 2 * toricTau (polar X) - 4 * incidenceSurplus X ∧
      2 * chargeSum (polar X) = 18 + toricTau X - 2 * incidenceSurplus X ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
        toricTau X - incidenceSurplus X ∧
      ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift toricG2 toricG2_neg π =
        toricTau (polar X) - incidenceSurplus X ∧
      0 ≤ incidenceSurplus X ∧ incidenceSurplus X ≤ toricTau X ∧
      incidenceSurplus X ≤ toricTau (polar X) ∧
      toricTau (polar X) + 2 * toricTau X - 2 * incidenceSurplus X ≤ 10 ∧
      toricTau X + toricTau (polar X) + polygonDefect X = 4 * incidenceSurplus X + 10 ∧
      0 ≤ polygonDefect X := by
  obtain ⟨-, hxy, -, -, -, hk, -, hf, hg⟩ := hc.sublevel_ledger hX hfull h5
  obtain ⟨hB, hBY, hS, hU⟩ := hc.flag_ledger_of_ncard_eq_sixteen hX hfull h5 h16
  have hcut := hc.polar_scalar_cut hX hfull h5 h16
  have hGX := hc.finsum_pairLift_toricG2_eq_toricTau_sub hX hfull h5
  have hGY := hc.finsum_pairLift_toricG2_polar_eq_toricTau_sub hX hfull h5
  have hGX0 := hX.finsum_pairLift_toricG2_nonneg
  have hGY0 := (hX.polytopeSet_polar (hc.core_zero hX hfull)).finsum_pairLift_toricG2_nonneg
  have hV := hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hX hfull)
  rw [← polygonDefect_eq_finsum] at hV
  have hd5 : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hN := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd5.ge
  have h1 := hX.fv_one_eq_ncard_extremePoints
  simp only [excess, fv] at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hGX, hGY, hk,
    by omega, by omega, by omega, hf, hV⟩

end KalaiD5
