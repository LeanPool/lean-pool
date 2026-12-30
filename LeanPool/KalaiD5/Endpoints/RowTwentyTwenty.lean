/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.ZeroChargeTwenty
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs

/-!
# The strict row `(20, 20)`

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space with `n = 20`
vertices and `m = 20` facets, `Q = polar P`, `r = chargeSum P`, `s = chargeSum (polar P)`.

* The shore lemmas (Steps 4-5 of the proof): summing the loss lemma (b), resp. (c), over the
  antipodal facet pairs of `Q`, with `Σ_{Q/±} z = 2 r - s` (`finsum_pairLift_flagDefect_polar`),
  `three_mul_chargeSum_add_le_two_mul_finsum_facetLoss_polar`: if `u ≤ 2` at every node of `Q`,
  then `3 s + 2 (2 r - s) ≤ 2 Λ_Q`; `two_mul_chargeSum_add_le_finsum_facetLoss_polar`: if `u ≤ 1`
  at every node of `Q`, then `2 s + (2 r - s) ≤ Λ_Q`; and the same on `P`
  (`three_mul_chargeSum_add_le_two_mul_finsum_facetLoss`,
  `two_mul_chargeSum_add_le_finsum_facetLoss`) with `Σ_{P/±} z = 2 s - r`.
* `strictRow_twenty_twenty`: `StrictRow 20 20`.

Route. `s(P) ≤ 239` gives `q ≥ 1`, so
`x + y = 40 - 4 q ≤ 36` and, by `excess_twenty`, `x = 16` or `y = 16`. Say `x = 16`. `r = s = 0`
would give `x = 20` (`excess_eq_twenty_of_chargeSum_eq_zero`), so `r, s ≥ 2`
(`CentralAt.pairCharge_gap`), and the slack identity `2 r + 2 s + V + 6 q = 18` with `V ≥ 0` gives
`r ≤ 4`, hence `u ≤ 2` at every node of `Q` (`CentralAt.two_mul_pairLift_charge_polar_le`). With
`Λ_Q = 2 x - 26 - k = 6 - k`, the shore lemma (b) gives `4 r + s ≤ 12 - 2 k`, so `r = 2`; then
`u ≤ 1` at every node of `Q`, and the shore lemma (c) gives `s + 4 ≤ 6 - k`, so `s = 2` and
`k = 0`. Then `V = 10 - 6 q`, so `q = 1` and `V = 4`. With `B_P = 26 + k = 26` and
`2 Σ_{P/±} e = y = 20`, `G_P = B_P - 3 Σ_{P/±} e + 2 s = 0`, so the facet stress sum
`Σ_F g_F = 2 G_P` vanishes; `2 Σ_F g_F = 10 + 4 τ(P) - T` with `T = 4 k + 10 = 10` gives
`τ(P) = 0`, and then `V = 0` (`CentralAt.toricTau_polar_eq_ten_of_toricTau_eq_zero`), against
`V = 4`. The case `y = 16` is the same with the polar forms of the same lemmas; no bipolar
identification is used. On this branch `q ≥ 1` comes from `s(P) ≤ 239`, so the proof does not need
`G_P ≥ 0` (needed for `q ≥ 1` in part (a) of the bound), nor `λ ≥ 0` beyond its use
inside `excess_twenty`. The hypothesis `Residual P` is not used, and neither are
mixed simplex prism (b), loss charge three nor seven pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Summing the loss bounds over the nodes of a shore -/

section Shore

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set F}

/-- A facet (a face of rank `5`) of a polytope is a polytope of dimension `4`. -/
private theorem facet_aux (hX : PolytopeSet X) (G : Face X) (hG : G.rank = 5) :
    PolytopeSet (G : Set F) ∧ finrank ℝ (vectorSpan ℝ (G : Set F)) = 4 := by
  refine ⟨G.isFaceOf.polytopeSet hX, ?_⟩
  have hne : (G : Set F).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G).2 h0
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

/-- Summing a facetwise inequality `a u + b z ≤ c λ` over the antipodal facet pairs of a
polytope. -/
private theorem finsum_le_of_facets (hX : PolytopeSet X) (a b c : ℤ)
    (h : ∀ π : AntipodalPairs X 5, a * pairCharge π + b * pairLift flagDefect flagDefect_neg π ≤
      c * pairLift facetLoss facetLoss_neg π) :
    a * ∑ᶠ π : AntipodalPairs X 5, pairCharge π +
        b * ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π ≤
      c * ∑ᶠ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun π _ ↦ h π

/-- **the loss lemma (b), summed over a shore**: if every facet of `X` has at most ten vertices and
every node has charge at most `2`, then `3 Σ u + 2 Σ z ≤ 2 Λ` over the antipodal facet pairs. -/
private theorem shore_two (hX : PolytopeSet X)
    (hv : ∀ G : Face X, G.rank = 5 → vertexSurplus (G : Set F) ≤ 5)
    (h2 : ∀ π : AntipodalPairs X 5, pairCharge π ≤ 2) :
    3 * ∑ᶠ π : AntipodalPairs X 5, pairCharge π +
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π ≤
      2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π :=
  finsum_le_of_facets hX 3 2 2 fun π ↦ by
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨hG, h4⟩ := facet_aux hX G.val G.property
      exact hG.three_mul_charge_add_le_two_mul_facetLoss h4 (hv G.val G.property) (h2 ⟦G⟧)

/-- **the loss lemma (c), summed over a shore**: if every facet of `X` has at most ten vertices and
every node has charge at most `1`, then `2 Σ u + Σ z ≤ Λ` over the antipodal facet pairs. -/
private theorem shore_one (hX : PolytopeSet X)
    (hv : ∀ G : Face X, G.rank = 5 → vertexSurplus (G : Set F) ≤ 5)
    (h1 : ∀ π : AntipodalPairs X 5, pairCharge π ≤ 1) :
    2 * ∑ᶠ π : AntipodalPairs X 5, pairCharge π +
        1 * ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π ≤
      1 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π :=
  finsum_le_of_facets hX 2 1 1 fun π ↦ by
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨hG, h4⟩ := facet_aux hX G.val G.property
      have := hG.two_mul_charge_add_le_facetLoss h4 (hv G.val G.property) (h1 ⟦G⟧)
      simp only [one_mul, pairLift_mk]
      exact this

end Shore

/-! ### The shore lemmas -/

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Shore lemma on `Q = P°`, charges at most two** (bound 20 20, Step 4): at
`n = m = 20`, if every antipodal facet pair of `Q` has charge `u ≤ 2`, then
`3 s + 2 (2 r - s) ≤ 2 Λ_Q`. From the loss lemma (b), `2 λ ≥ 3 u + 2 z`, at every node of `Q`
(every facet of `Q` has at most ten vertices), summed with `Σ_{Q/±} z = 2 r - s`. -/
theorem three_mul_chargeSum_add_le_two_mul_finsum_facetLoss_polar (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) (h2 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 2) :
    3 * chargeSum (polar P) + 2 * (2 * chargeSum P - chargeSum (polar P)) ≤
      2 * ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift facetLoss facetLoss_neg σ := by
  have h := shore_two (hP.polytopeSet_polar (hc.core_zero hP hfull))
    (vertexSurplus_le_five_of_twenty_polar hP hfull hc h5 hn hm) h2
  rwa [hc.finsum_pairLift_flagDefect_polar hP hfull h5] at h

/-- **Shore lemma on `Q = P°`, unit charges** (bound 20 20, Step 5): at `n = m = 20`, if
every antipodal facet pair of `Q` has charge `u ≤ 1`, then `2 s + (2 r - s) ≤ Λ_Q`. From
the loss lemma (c), `λ ≥ 2 u + z`, at every node of `Q`, summed with `Σ_{Q/±} z = 2 r - s`. -/
theorem two_mul_chargeSum_add_le_finsum_facetLoss_polar (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) (h1 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 1) :
    2 * chargeSum (polar P) + (2 * chargeSum P - chargeSum (polar P)) ≤
      ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift facetLoss facetLoss_neg σ := by
  have h := shore_one (hP.polytopeSet_polar (hc.core_zero hP hfull))
    (vertexSurplus_le_five_of_twenty_polar hP hfull hc h5 hn hm) h1
  rw [hc.finsum_pairLift_flagDefect_polar hP hfull h5, one_mul, one_mul] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- **Shore lemma on `P`, charges at most two** (bound 20 20, Step 8): at `n = m = 20`, if
every antipodal facet pair of `P` has charge `u ≤ 2`, then `3 r + 2 (2 s - r) ≤ 2 Λ_P`. From
the loss lemma (b) at every node of `P`, summed with `Σ_{P/±} z = 2 s - r`. -/
theorem three_mul_chargeSum_add_le_two_mul_finsum_facetLoss (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) (h2 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 2) :
    3 * chargeSum P + 2 * (2 * chargeSum (polar P) - chargeSum P) ≤
      2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetLoss facetLoss_neg π := by
  have h := shore_two hP (vertexSurplus_le_five_of_twenty hP hfull hc h5 hn hm) h2
  rwa [hc.finsum_pairLift_flagDefect hP hfull h5] at h

omit [FiniteDimensional ℝ E] in
/-- **Shore lemma on `P`, unit charges** (bound 20 20, Step 8): at `n = m = 20`, if every
antipodal facet pair of `P` has charge `u ≤ 1`, then `2 r + (2 s - r) ≤ Λ_P`. From
the loss lemma (c) at every node of `P`, summed with `Σ_{P/±} z = 2 s - r`. -/
theorem two_mul_chargeSum_add_le_finsum_facetLoss (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20)
    (hm : fv P 5 = 20) (h1 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 1) :
    2 * chargeSum P + (2 * chargeSum (polar P) - chargeSum P) ≤
      ∑ᶠ π : AntipodalPairs P 5, pairLift facetLoss facetLoss_neg π := by
  have h := shore_one hP (vertexSurplus_le_five_of_twenty hP hfull hc h5 hn hm) h1
  rw [hc.finsum_pairLift_flagDefect hP hfull h5, one_mul, one_mul] at h
  exact h

end CentralAt

/-! ### The strict row `(20, 20)` -/

/-- **The strict row `(20, 20)`** (bound 20 20 (b)): no full-dimensional
polytope centred at `0` in a five-dimensional space has `s(P) ≤ 239`, twenty vertices and twenty
facets. The hypothesis `Residual P` is not used. See the module docstring for the route. -/
theorem strictRow_twenty_twenty : StrictRow 20 20 := by
  intro E _ _ _ P hP hfull hc h5 _hR h239 hn hm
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
  -- Step 1: `r, s ≥ 2`
  have hgap : 2 ≤ chargeSum P ∧ 2 ≤ chargeSum (polar P) := by
    rcases hc.pairCharge_gap hP hfull h5 with ⟨hr, hs⟩ | h
    · have := hc.excess_eq_twenty_of_chargeSum_eq_zero hP hfull h5 hn hm hr hs
      omega
    · exact h
  -- the face numbers of `Q`, and the loss sums `Λ_P = 2 y - 26 - k`, `Λ_Q = 2 x - 26 - k`
  have hpol : ∀ {j k : ℕ}, j + k = 6 → fv (polar P) k = fv P j := fun hjk ↦ by
    exact_mod_cast natCard_rank_polar hP h0 (by omega)
  have hΛP := hc.finsum_pairLift_facetLoss_twenty hP hfull h5 hn hm
  have hΛQ := hc.finsum_pairLift_facetLoss_twenty_polar hP hfull h5 hn hm
  -- Step 7 ingredients: `2 Σ_F g_F = 10 + 4 τ - T` on both shores
  have hSP := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have hSQ := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  rw [← polygonDefect_eq_finsum] at hSP hSQ
  rcases (show excess P = 16 ∨ excess (polar P) = 16 by omega) with hx | hy
  · -- the case `x = 16`: Steps 3-5 on the shore `Q`
    have hu2 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 2 := fun σ ↦ by
      have : 2 * pairCharge σ ≤ chargeSum P := hc.two_mul_pairLift_charge_polar_le hP hfull h5 σ
      omega
    have h4 := hc.three_mul_chargeSum_add_le_two_mul_finsum_facetLoss_polar hP hfull h5 hn hm hu2
    rw [hΛQ] at h4
    have hr : chargeSum P = 2 := by omega
    have hu1 : ∀ σ : AntipodalPairs (polar P) 5, pairCharge σ ≤ 1 := fun σ ↦ by
      have : 2 * pairCharge σ ≤ chargeSum P := hc.two_mul_pairLift_charge_polar_le hP hfull h5 σ
      omega
    have h5' := hc.two_mul_chargeSum_add_le_finsum_facetLoss_polar hP hfull h5 hn hm hu1
    rw [hΛQ] at h5'
    -- Step 6: `G_P = B_P - 3 Σ_{P/±} e + 2 s = 0`
    have hgP := hc.finsum_pairLift_toricG2 hP hfull h5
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
  · -- the case `y = 16`: Step 8, the same on the shore `P` with the polar forms
    have hu2 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 2 := fun π ↦ by
      have : 2 * pairCharge π ≤ chargeSum (polar P) := hc.two_mul_pairLift_charge_le hP hfull h5 π
      omega
    have h4 := hc.three_mul_chargeSum_add_le_two_mul_finsum_facetLoss hP hfull h5 hn hm hu2
    rw [hΛP] at h4
    have hs : chargeSum (polar P) = 2 := by omega
    have hu1 : ∀ π : AntipodalPairs P 5, pairCharge π ≤ 1 := fun π ↦ by
      have : 2 * pairCharge π ≤ chargeSum (polar P) := hc.two_mul_pairLift_charge_le hP hfull h5 π
      omega
    have h5' := hc.two_mul_chargeSum_add_le_finsum_facetLoss hP hfull h5 hn hm hu1
    rw [hΛP] at h5'
    -- Step 6: `G_Q = B_Q - 3 Σ_{Q/±} e + 2 r = 0`
    have hgQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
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

end KalaiD5
