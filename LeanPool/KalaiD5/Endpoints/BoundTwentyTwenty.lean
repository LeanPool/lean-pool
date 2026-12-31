/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.LossChargeThree
public import LeanPool.KalaiD5.Endpoints.RowTwentyTwenty
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger

/-!
# Saturation of both graph excesses at `n = m = 20`

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space with `n = 20`
vertices and `m = 20` facets, `Q = polar P`, `x = excess P`, `y = excess (polar P)`,
`r = chargeSum P`, `s = chargeSum (polar P)`, `k = incidenceSurplus P`, `q = deficit P`.

* `CentralAt.excess_eq_twenty_of_twenty_twenty`: if `s(P) ≤ 243`, then `x = y = 20`.
* `CentralAt.faceCount_eq_of_twenty_twenty`: then also `q = 0` and `s(P) = 243`.

Route (Steps 1-8 at `q ≥ 0`). The ledger at `N = 40`
gives `x + y = 40 - 4 q`, `T = 4 k + 10` and `2 r + 2 s + V + 6 q = 18`; `s(P) ≤ 243` gives
`q ≥ 0`. If `(x, y) ≠ (20, 20)`, then `x = 16` or `y = 16` (`excess_twenty`). Say `x = 16`.
Step 1: `r = s = 0` is impossible (`not_chargeSum_eq_zero_of_twenty`), so `r, s ≥ 2`
(`CentralAt.pairCharge_gap`), and `V ≥ 0` gives `r + s ≤ 9`. Step 3: at a node `σ` of `Q`,
`u(σ) ≤ 3` (`pairCharge_polar_le_three`), and `u(σ) = 3` would give `λ(σ) ≥ 15`
(`fifteen_le_pairLift_facetLoss_polar_of_pairCharge_eq_three`), while `λ ≥ 0` at every node gives
`λ(σ) ≤ Λ_Q = 2 x - 26 - k ≤ 6`; so `u ≤ 2`. Steps 4-5 are the shore lemmas of
`RowTwentyTwenty.lean`: `r = 2`, then `u ≤ 1`, `s = 2` and `k = 0`. Step 6: `V = 10 - 6 q`, and
`G_P = B_P - 3 Σ_{P/±} e + 2 s = 6 q - 6 ≥ 0` (`toricG2_nonneg`), so `q = 1`, `V = 4` and
`G_P = 0`. Step 7: `Σ_F g_F = 2 G_P = 0` and `2 Σ_F g_F = 10 + 4 τ(P) - T` give `τ(P) = 0`, so
`V = 0` (`CentralAt.toricTau_polar_eq_ten_of_toricTau_eq_zero`), a contradiction. Step 8: the case
`y = 16` is the same on the shore `P`, with the exchanged forms and
`CentralAt.toricTau_eq_ten_of_toricTau_polar_eq_zero`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Node sums on a shore -/

section Shore

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set F}

/-- If the loss is nonnegative at every facet, the loss of one node is at most the loss sum. -/
private theorem pairLift_facetLoss_le_finsum (hX : PolytopeSet X)
    (hl : ∀ G : Face X, G.rank = 5 → 0 ≤ facetLoss (G : Set F)) (σ : AntipodalPairs X 5) :
    pairLift facetLoss facetLoss_neg σ ≤
      ∑ᶠ τ : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg τ := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  refine single_le_finsum σ (Set.toFinite _) fun τ ↦ ?_
  induction τ using Quotient.inductionOn with
  | h G => exact hl G.val G.property

end Shore

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- A full-dimensional polytope centred at `0` in a five-dimensional
space with `s(P) ≤ 243`, twenty vertices and twenty facets has `x = y = 20`. See the module
docstring for the route (Steps 1-8 at `q ≥ 0`). -/
theorem excess_eq_twenty_of_twenty_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) : excess P = 20 ∧ excess (polar P) = 20 := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]
  -- the ledger at `N = 40`: `x + y = 40 - 4 q`, `k ≥ 0`, `T = 4 k + 10`, `2 r + 2 s + V + 6 q = 18`
  obtain ⟨hq, hxy, -, -, -, hk, -, hT, hB⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hx16, hy16, hx4, hy4, -⟩ := hc.excess_twenty hP hfull h5 hn hm
  rw [hn, hm] at hxy hB
  have hV : 0 ≤ polygonDefect P := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
  -- Step 1: `r, s ≥ 2`, and `r + s ≤ 9`
  have hgap : 2 ≤ chargeSum P ∧ 2 ≤ chargeSum (polar P) := by
    rcases hc.pairCharge_gap hP hfull h5 with h | h
    · exact absurd h (hc.not_chargeSum_eq_zero_of_twenty hP hfull h5 hn hm)
    · exact h
  have hrs : chargeSum P + chargeSum (polar P) ≤ 9 := by omega
  -- the face numbers of `Q`, and the loss sums `Λ_P = 2 y - 26 - k`, `Λ_Q = 2 x - 26 - k`
  have hpol : ∀ {j k : ℕ}, j + k = 6 → fv (polar P) k = fv P j := fun hjk ↦ by
    exact_mod_cast natCard_rank_polar hP h0 (by omega)
  have hΛP := hc.finsum_pairLift_facetLoss_twenty hP hfull h5 hn hm
  have hΛQ := hc.finsum_pairLift_facetLoss_twenty_polar hP hfull h5 hn hm
  -- Step 7 ingredients: `2 Σ_F g_F = 10 + 4 τ - T` on both shores
  have hSP := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have hSQ := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  rw [← polygonDefect_eq_finsum] at hSP hSQ
  by_contra hne
  rcases (show excess P = 16 ∨ excess (polar P) = 16 by omega) with hx | hy
  · -- the case `x = 16`. Step 3: `u ≤ 2` at every node of `Q`
    have hu2 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 2 := fun σ ↦ by
      have h3 := hc.pairCharge_polar_le_three hP hfull h5 hrs σ
      by_contra h
      have h15 := hc.fifteen_le_pairLift_facetLoss_polar_of_pairCharge_eq_three hP hfull h5 hrs
        hm.le σ (by omega)
      have hle := pairLift_facetLoss_le_finsum hQ
        (hc.facetLoss_nonneg_of_twenty_polar hP hfull h5 hn hm) σ
      omega
    -- Steps 4-5: `r = 2`, then `u ≤ 1`, `s = 2` and `k = 0`
    have h4 := hc.three_mul_chargeSum_add_le_two_mul_finsum_facetLoss_polar hP hfull h5 hn hm hu2
    rw [hΛQ] at h4
    have hr : chargeSum P = 2 := by omega
    have hu1 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 1 := fun σ ↦ by
      have : 2 * pairCharge σ ≤ chargeSum P := hc.two_mul_pairLift_charge_polar_le hP hfull h5 σ
      omega
    have h5' := hc.two_mul_chargeSum_add_le_finsum_facetLoss_polar hP hfull h5 hn hm hu1
    rw [hΛQ] at h5'
    -- Step 6: `G_P = B_P - 3 Σ_{P/±} e + 2 s = 6 q - 6 ≥ 0`
    have hgP := hc.finsum_pairLift_toricG2 hP hfull h5
    have hG0 := hP.finsum_pairLift_toricG2_nonneg
    have hBP := hc.finsum_pairLift_vertexSurplus_twenty hP hfull h5 hn hm
    have heP : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
        excess (polar P) := by
      rw [hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5, excess,
        hpol (j := 4) (k := 2) (by norm_num), hpol (j := 5) (k := 1) (by norm_num)]
    change _ = _ - _ + 2 * chargeSum (polar P) at hgP
    -- Step 7: `Σ_F g_F = 2 G_P = 0`, so `τ(P) = 0` and `V = 0`
    have hF := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) hd.ge toricG2
      toricG2_neg
    have hτ : toricTau P = 0 := by omega
    have hV0 := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hP hfull h5 hτ).2
    rw [← polygonDefect_eq_finsum] at hV0
    omega
  · -- the case `y = 16`: Step 8, the same on the shore `P` with the exchanged forms
    have hu2 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 2 := fun π ↦ by
      have h3 := hc.pairCharge_le_three hP hfull h5 hrs π
      by_contra h
      have h15 := hc.fifteen_le_pairLift_facetLoss_of_pairCharge_eq_three hP hfull h5 hrs
        hn.le π (by omega)
      have hle := pairLift_facetLoss_le_finsum hP
        (hc.facetLoss_nonneg_of_twenty hP hfull h5 hn hm) π
      omega
    have h4 := hc.three_mul_chargeSum_add_le_two_mul_finsum_facetLoss hP hfull h5 hn hm hu2
    rw [hΛP] at h4
    have hs : chargeSum (polar P) = 2 := by omega
    have hu1 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 1 := fun π ↦ by
      have : 2 * pairCharge π ≤ chargeSum (polar P) := hc.two_mul_pairLift_charge_le hP hfull h5 π
      omega
    have h5' := hc.two_mul_chargeSum_add_le_finsum_facetLoss hP hfull h5 hn hm hu1
    rw [hΛP] at h5'
    -- Step 6: `G_Q = B_Q - 3 Σ_{Q/±} e + 2 r = 6 q - 6 ≥ 0`
    have hgQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
    have hG0 := hQ.finsum_pairLift_toricG2_nonneg
    have hBQ := hc.finsum_pairLift_vertexSurplus_twenty_polar hP hfull h5 hn hm
    have heQ : 2 * ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg σ =
        excess P := by
      rw [hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5, excess]
    change _ = _ - _ + 2 * chargeSum P at hgQ
    -- Step 7: `Σ_G g_G = 2 G_Q = 0`, so `τ(Q) = 0` and `V = 0`
    have hF := (centralAt_polar hc).finsum_eq_two_mul_finsum_pairLift hQ (k := 5) (by norm_num)
      hdQ.ge toricG2 toricG2_neg
    have hτ : toricTau (polar P) = 0 := by omega
    have hV0 := (hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hP hfull h5 hτ).2
    rw [← polygonDefect_eq_finsum] at hV0
    omega

/-- **Face count**: under the hypotheses of
`excess_eq_twenty_of_twenty_twenty`, `s(P) = 243`, since `x + y = 40 - 4 q` with `x = y = 20` gives
`q = 0`, and `4 q = 243 - s(P)` (the sublevel ledger). -/
theorem faceCount_eq_of_twenty_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) : faceCount P = 243 := by
  obtain ⟨hx, hy⟩ := hc.excess_eq_twenty_of_twenty_twenty hP hfull h5 h243 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  rw [hn, hm, hx, hy] at hxy
  omega

end CentralAt

end KalaiD5
