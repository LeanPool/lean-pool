/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.ChargedNodeSums
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SixteenGap
public import LeanPool.KalaiD5.Endpoints.SixteenSlackSecond
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope

/-!
# The rows `(16, 18)` and `(18, 16)`

For a full-dimensional polytope `X` centred at `0` in dimension five, with the node sums
`G_X = ∑ᶠ π, pairLift toricG2 toricG2_neg π`, `S_X` (the same with `facetSurplus`),
`t_X = Nat.card (AntipodalPairs X 5)`, `σ(X)` the number of simplex nodes and `A_X` the number of
source pairs:

* `CentralAt.global_price_defect`: the doubled defect form of the first budget
  `CentralAt.global_price`;
* `CentralAt.polygonDefect_add_finsum_pairLift_toricG2`: `V + G_X = 10 + 3k - τ(X°)`;
* `CentralAt.fv_five_ne_sixteen_of_ncard_eq_eighteen`: if `f₀(X) = 18` and `s(X) ≤ 239`, then
  `f₄(X) ≠ 16`;
* `strictRow_eighteen_sixteen` (at `X := P`) and `strictRow_sixteen_eighteen` (at `X := polar P`).

All arithmetic is in `ℤ`; the counts are cast before any subtraction. The hypothesis `Residual P` of
a row is introduced and not used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

namespace CentralAt

/-- The defect form of the first budget `CentralAt.global_price`,
doubled. With `G_X`, `S_X`, `t_X`, `σ(X)` and `A_X` the node sums written out in the statement:
`2V + 2G_X + 8S_X - 2t_X - 3(E - (f₀ + f₄) + 12) + 2σ(X) ≤ 6A_X`. -/
theorem global_price_defect {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    2 * polygonDefect X + 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π +
        8 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
        2 * (Nat.card (AntipodalPairs X 5) : ℤ) -
        3 * (excess X + excess (polar X) - (fv X 1 + fv X 5) + 12) +
        2 * (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤
      6 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  have hb := global_price hX hfull hc h5 h18 h62 hred hpyr
  have hg := hc.finsum_pairLift_toricG2 hX hfull h5
  have hV := two_mul_polygonDefect_eq hX hfull hc h5
  rw [← chargeSum] at hg
  linarith

/-- `V + G_X = 10 + 3k - τ(X°)`. -/
theorem polygonDefect_add_finsum_pairLift_toricG2 {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) :
    polygonDefect X + ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      10 + 3 * incidenceSurplus X - toricTau (polar X) := by
  have hG := finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  obtain ⟨-, -, -, -, -, -, -, hT, -⟩ := hc.sublevel_ledger hX hfull h5
  linarith

/-- If `f₀(X) = 18` and `s(X) ≤ 239`, then `f₄(X) ≠ 16`. -/
theorem fv_five_ne_sixteen_of_ncard_eq_eighteen {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (h239 : faceCount X ≤ 239) : fv X 5 ≠ 16 := by
  intro hm
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hfQ := hX.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have e2 : fv (polar X) 2 = fv X 4 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 4) (k := 2) (by omega)
  have h16 : (extremePoints ℝ (polar X)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hsQ : faceCount (polar X) ≤ 239 := by rw [faceCount_polar hX hfull hc]; exact h239
  -- (ii): `y ≥ 36` at the sixteen-vertex shore `Y = X°`, and the ledger at `N = 34`
  have hy := hcQ.thirty_six_le_excess_of_faceCount_le hQ hfQ h5Q h16 hsQ
  obtain ⟨hq, hE, -, -, -, hk0, -, -, -⟩ := hc.sublevel_ledger hX hfull h5
  have hn : fv X 1 = 18 := by rw [hX.fv_one_eq_ncard_extremePoints, h18]; rfl
  -- (iii) reducedness, (i) no full pyramid, and `f₁(X) ≤ 62`
  have hred := isReducedShore_of_faceCount_le hX hfull hc h5 h18 h239
  have hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E),
      ¬ IsPyramid (F : Set E) R a := fun F hF R a hp ↦ by
    have := hc.two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid hX hfull h5 hF hp
    omega
  have hx : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  have h62 : fv X 2 ≤ 62 := by omega
  -- `t_X = 8`
  have ht : Nat.card (AntipodalPairs X 5) = 8 := by
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
    have := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
    have hm' : (Nat.card {K : Face X // K.rank = 5} : ℤ) = 16 := hm
    omega
  -- (iv) the defect form, with `2 S_X = y`
  have hD := global_price_defect hX hfull hc h5 h18 h62 hred hpyr
  have hS := hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5
  -- (v) the identity, (vi) the square budget at `Y`, and `G_X ≥ 0`
  have hVG := polygonDefect_add_finsum_pairLift_toricG2 hX hfull hc h5
  have hτ := hcQ.toricTau_add_le_excess_sub_of_faceCount_le hQ hfQ h5Q h16 hsQ
  have hG0 := PolytopeSet.finsum_pairLift_toricG2_nonneg hX
  have hσQ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs (polar X) 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  -- (vii) the source envelope on eight nodes, and the two cases
  obtain ⟨hA3, hA2⟩ := source_envelope_of_natCard_le_eight_sourcePairs hX hfull hc h5 h18 ht.le
  simp only [excess, fv] at hD hE hy hτ hn hm e1 e2
  rcases Nat.lt_or_ge {π : AntipodalPairs X 5 | IsSourcePair π}.ncard 2 with h1 | h2
  · omega
  · have hV := hA2 h2
    omega

end CentralAt

/-- The row `(18,16)`, at `X := P`. -/
theorem strictRow_eighteen_sixteen : StrictRow 18 16 := by
  intro F _ _ _ P hP hfull hc h5 _ h239 hn hm
  exact hc.fv_five_ne_sixteen_of_ncard_eq_eighteen hP hfull h5
    (by have := hP.fv_one_eq_ncard_extremePoints; omega) h239 hm

/-- The row `(16,18)`, at `X := polar P`. -/
theorem strictRow_sixteen_eighteen : StrictRow 16 18 := by
  intro F _ _ _ P hP hfull hc h5 _ h239 hn hm
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have e1 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e5 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  exact (centralAt_polar hc).fv_five_ne_sixteen_of_ncard_eq_eighteen hQ hP.fullDim_polar
    (by rw [Subspace.dual_finrank_eq, h5])
    (by have := hQ.fv_one_eq_ncard_extremePoints; omega)
    (by rw [faceCount_polar hP hfull hc]; exact h239) (by omega)

end KalaiD5
