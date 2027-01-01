/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Endpoints.SevenPairGap
public import LeanPool.KalaiD5.Endpoints.SevenSectionGapGraphs

/-!
# Node sums on a fourteen-vertex shore

Let `X` be a full-dimensional polytope centred at `0` in a `5`-dimensional real space with
`f₀(X) = 14` and `s(X) ≤ 239`. Write `B_X`, `S_X`, `G_X` for the sums over the antipodal facet pairs
of `vertexSurplus`, `facetSurplus` and `toricG2` (`pairLift`), and `U_X` for `chargeSum X`.

* `CentralAt.two_mul_vertexSurplus_le_charge_add_one_of_ncard_eq_fourteen`: every facet `F` has
  `2 v ≤ u + 1`, from the seven-local-gap lemma (a), (b).
* `CentralAt.finsum_pairLift_vertexSurplus_le_of_ncard_eq_fourteen`: `2 B_X ≤ U_X + #pairs` and
  `B_X + G_X ≤ S_X`, summing the previous item and the seven-local-gap lemma (c) over the pairs.

The gap-sum identities (a)-(c), in node form, hold for every
centred centrally symmetric five-polytope `P` and both shores `P`, `polar P` (no fourteen-vertex or
face-count hypothesis), with `N = f₀ + f₄`, `k = incidenceSurplus P`, `V = polygonDefect P`,
`τ = toricTau` and `U_X = chargeSum X`:

* `CentralAt.finsum_pairLift_toricG2_eq_toricTau_sub` and its `_polar_` form: `G_X = τ(X) - k`.
* `CentralAt.four_mul_chargeSum_sub_eq` and its `_polar_` form:
  `4 (U_X - B_X) = 3 x(X) + 44 - 7 N + 5 ℓ - 2 τ(X) - 2 V`, with `ℓ = f₄` for `P`, `f₀` for
  `polar P`.
* `CentralAt.two_mul_facetSurplus_gap_eq` and its `_polar_` form:
  `2 (S_X - B_X - G_X) = x(X') - 4 N + 8 + 5 ℓ - 2 τ(X)`.

These combine into the two excess bounds without `ℓ ≤ 20`, in
both orientations (`CentralAt.excess_bounds_of_facets_eq_fourteen` for `X = polar P`,
`CentralAt.excess_bounds_of_vertices_eq_fourteen` for `X = P`): `150 - 2 ℓ + 4 k + 2 τ(X) + 2 V ≤
3 x(X)` and `48 - ℓ + 2 τ(X) ≤ x(X')`, where `2 #pairs = ℓ` (the node count).

With `f₄(X) ≤ 20` and the strict seven-section gap, one also has:

* `CentralAt.two_mul_vertexSurplus_add_toricG2_le_facetSurplus_add_one_of_ncard_eq_fourteen`:
  every facet has `2 v + g ≤ e + 1`;
* `CentralAt.finsum_pairLift_vertexSurplus_add_le_of_ncard_eq_fourteen`:
  `2 B_X + G_X ≤ S_X + #pairs`;
* `CentralAt.excess_bound_of_facets_eq_fourteen_of_le_twenty` (`X = polar P`) and
  `CentralAt.excess_polar_bound_of_vertices_eq_fourteen_of_le_twenty` (`X = P`):
  `96 - 3 ℓ + 2 k + 2 τ(X) ≤ x(X')`;
* `strictRow_fourteen`: `StrictRow 14 m ∧ StrictRow m 14` for every `m`, the first conjunct of
  `StrictContracts`; `Residual P` is not used.

All quantities are in `ℤ`. No hypothesis supplies a bound; `h239` is the branch inequality and
`h14` the row's face number.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- **Charge bound on a fourteen-vertex shore** (per facet): for a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with `f₀(X) = 14` and
`s(X) ≤ 239`, every facet `F` satisfies `2 v ≤ u + 1`. Here `5 ≤ f₀(F) ≤ 7` so `v ≤ 2`, `v ≤ u`,
and `v = 2` forces `F` full, hence `v + 1 ≤ u` (seven-local-gap lemma (a), (b)). -/
theorem two_mul_vertexSurplus_le_charge_add_one_of_ncard_eq_fourteen [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) {F : Face X} (hF : F.rank = 5)
    (h239 : faceCount X ≤ 239) :
    2 * vertexSurplus (F : Set E) ≤ charge (F : Set E) + 1 := by
  obtain ⟨h5le, h7le, hiff⟩ := ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 hF
  obtain ⟨hb, hb'⟩ := vertexSurplus_le_charge_of_ncard_eq_fourteen hX hfull hc h5 h14 hF h239
  have h7 := hb' ∘ hiff.1
  rw [vertexSurplus] at hb h7 ⊢
  by_cases h : (extremePoints ℝ (F : Set E)).ncard = 7
  · have := h7 h
    omega
  · omega

/-- **Node sums for a fourteen-vertex shore** (first two
inequalities): let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space
with `f₀(X) = 14` and `s(X) ≤ 239`. Then `2 B_X ≤ U_X + #pairs` and `B_X + G_X ≤ S_X`, the sums
over the antipodal facet pairs of the vertex surplus, the charge, `g₂^tor` and the facet surplus.
Each pair satisfies `2 v ≤ u + 1` and `v + g ≤ e`. -/
theorem finsum_pairLift_vertexSurplus_le_of_ncard_eq_fourteen [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) (h239 : faceCount X ≤ 239) :
    2 * ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
        chargeSum X + (Nat.card (AntipodalPairs X 5) : ℤ) ∧
      ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ +
          ∑ᶠ σ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg σ ≤
        ∑ᶠ σ : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg σ := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hσ : ∀ σ : AntipodalPairs X 5,
      2 * pairLift vertexSurplus vertexSurplus_neg σ ≤ pairCharge σ + 1 ∧
        pairLift vertexSurplus vertexSurplus_neg σ + pairLift toricG2 toricG2_neg σ ≤
          pairLift facetSurplus facetSurplus_neg σ := by
    intro σ
    induction σ using Quotient.inductionOn with
    | h G =>
      exact ⟨two_mul_vertexSurplus_le_charge_add_one_of_ncard_eq_fourteen hX hfull hc h5 h14
          G.property
          h239,
        vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen hX hfull hc h5 h14 G.property
          h239⟩
  simp only [chargeSum, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · have h := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ (hσ σ).1
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    simpa using h
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ (hσ σ).2

/-! ### The gap sums -/

/-- Both shores of a centred full-dimensional five-polytope have dimension `5`. -/
private theorem finrank_vectorSpan_eq_five {P : Set E}
    (hfull : FullDim P) (hc : CentralAt 0 P) (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ P) = 5 ∧ finrank ℝ (vectorSpan ℝ (polar P)) = 5 :=
  ⟨by rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5],
    by rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]⟩

/-- **Gap sum, shore `P`** (gap sum (a), node form): `G_P = τ(P) - k`, where
`G_P` is the sum of `g₂^tor` over the antipodal facet pairs of `P`. From the stress sum
`2 ∑_F g_F = 10 + 4 τ(P) - T` and `T = 4 k + 10`. No face-count hypothesis. -/
theorem finsum_pairLift_toricG2_eq_toricTau_sub [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ σ : AntipodalPairs P 5, pairLift toricG2 toricG2_neg σ =
      toricTau P - incidenceSurplus P := by
  obtain ⟨hd, -⟩ := finrank_vectorSpan_eq_five hfull hc hP h5
  obtain ⟨-, -, -, -, -, -, -, hT, -⟩ := hc.sublevel_ledger hP hfull h5
  have hS := hc.two_mul_finsum_toricG2_facets hP hfull h5
  rw [← polygonDefect_eq_finsum] at hS
  have hF := hc.finsum_eq_two_mul_finsum_pairLift hP (k := 5) (by norm_num) hd.ge toricG2
    toricG2_neg
  linarith

/-- **Gap sum, shore `polar P`** (gap sum (a), node form): `G_Q = τ(Q) - k`, where
`G_Q` is the sum of `g₂^tor` over the antipodal facet pairs of `polar P`. -/
theorem finsum_pairLift_toricG2_polar_eq_toricTau_sub [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg σ =
      toricTau (polar P) - incidenceSurplus P := by
  obtain ⟨-, hdQ⟩ := finrank_vectorSpan_eq_five hfull hc hP h5
  obtain ⟨-, -, -, -, -, -, -, hT, -⟩ := hc.sublevel_ledger hP hfull h5
  have hS := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  rw [← polygonDefect_eq_finsum] at hS
  have hF := (centralAt_polar hc).finsum_eq_two_mul_finsum_pairLift
    (hP.polytopeSet_polar (hc.core_zero hP hfull)) (k := 5) (by norm_num) hdQ.ge toricG2
    toricG2_neg
  linarith

/-- The vertex-facet incidence count in pair-sum form: `2 B_P = 4 N - 8 + 2 k - 5 f₄`. -/
private theorem two_mul_finsum_vertexSurplus_eq [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ σ : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg σ =
      4 * (fv P 1 + fv P 5) - 8 + 2 * incidenceSurplus P - 5 * fv P 5 := by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hc.sublevel_ledger hP hfull h5
  have h := two_mul_finsum_pairLift_vertexSurplus hP hfull hc h5
  simp only [flag04, fv] at he ⊢
  rw [h]
  linarith

/-- The same for the polar shore: `2 B_Q = 4 N - 8 + 2 k - 5 f₀`. -/
private theorem two_mul_finsum_vertexSurplus_polar_eq [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg σ =
      4 * (fv P 1 + fv P 5) - 8 + 2 * incidenceSurplus P - 5 * fv P 1 := by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hc.sublevel_ledger hP hfull h5
  have h := two_mul_finsum_pairLift_vertexSurplus_polar hP hfull hc h5
  simp only [flag04, fv] at he ⊢
  rw [h]
  linarith

/-- **Gap sum, shore `P`** (gap sum (b), node form):
`4 (U_P - B_P) = 3 x + 44 - 7 N + 5 f₄ - 2 τ(P) - 2 V`. From the sixteen-vertex excess lemma (a),
(a) above and `2 B_P = f₀₄ - 5 f₄` with `2 k = f₀₄ - 4 N + 8`. No face-count hypothesis. -/
theorem four_mul_chargeSum_sub_eq [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * (chargeSum P - ∑ᶠ σ : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg σ) =
      3 * excess P + 44 - 7 * (fv P 1 + fv P 5) + 5 * fv P 5 - 2 * toricTau P -
        2 * polygonDefect P := by
  have hA := three_mul_excess_sub_eq hP hfull hc h5
  have ha := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_eq hP hfull hc h5
  linarith

/-- **Gap sum, shore `polar P`** (gap sum (b), node form):
`4 (U_Q - B_Q) = 3 y + 44 - 7 N + 5 f₀ - 2 τ(Q) - 2 V`. -/
theorem four_mul_chargeSum_polar_sub_eq [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * (chargeSum (polar P) -
        ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg σ) =
      3 * excess (polar P) + 44 - 7 * (fv P 1 + fv P 5) + 5 * fv P 1 -
        2 * toricTau (polar P) - 2 * polygonDefect P := by
  have hA := three_mul_excess_polar_sub_eq hP hfull hc h5
  have ha := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_polar_eq hP hfull hc h5
  linarith

/-- **Gap sum, shore `P`** (gap sum (c), node form):
`2 (S_P - B_P - G_P) = y - 4 N + 8 + 5 f₄ - 2 τ(P)`. Uses `2 S_P = 2 f₃ - 5 f₄ = y`
(`natCard_rank_polar` at `(4, 2)` and `(5, 1)`). No face-count hypothesis. -/
theorem two_mul_facetSurplus_gap_eq [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * (∑ᶠ σ : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg σ -
        ∑ᶠ σ : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg σ -
        ∑ᶠ σ : AntipodalPairs P 5, pairLift toricG2 toricG2_neg σ) =
      excess (polar P) - 4 * (fv P 1 + fv P 5) + 8 + 5 * fv P 5 - 2 * toricTau P := by
  have ha := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_eq hP hfull hc h5
  have hS := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have h0 := hc.core_zero hP hfull
  have e1 : fv (polar P) 2 = fv P 4 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  have e2 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  simp only [excess, fv] at hS e1 e2 ⊢
  linarith

/-- **Gap sum, shore `polar P`** (gap sum (c), node form):
`2 (S_Q - B_Q - G_Q) = x - 4 N + 8 + 5 f₀ - 2 τ(Q)`. -/
theorem two_mul_facetSurplus_gap_polar_eq [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * (∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg σ -
        ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg σ -
        ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg σ) =
      excess P - 4 * (fv P 1 + fv P 5) + 8 + 5 * fv P 1 - 2 * toricTau (polar P) := by
  have ha := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_polar_eq hP hfull hc h5
  have hS := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  simp only [excess, fv] at hS ⊢
  linarith

/-! ### The excess bounds, without `ℓ ≤ 20` -/

/-- **`Q` has fourteen vertices** (orientation `X = Q`,
`ℓ = f₀(P)`): if `s(P) ≤ 239` and `f₄(P) = 14`, then
`150 - 2 f₀ + 4 k + 2 τ(Q) + 2 V ≤ 3 y` and `48 - f₀ + 2 τ(Q) ≤ x`, where `x = excess P`,
`y = excess (polar P)`, `k = incidenceSurplus P` and `V = polygonDefect P`. Node sums at
`X = polar P`: `2 B_Q ≤ U_Q + #pairs` and `B_Q + G_Q ≤ S_Q` with the gap-sum identities;
`2 #pairs = f₀` by `natCard_rank_polar` at `(1, 5)`. No double polar is used. -/
theorem excess_bounds_of_facets_eq_fourteen [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h239 : faceCount P ≤ 239) (hm : fv P 5 = 14) :
    150 - 2 * fv P 1 + 4 * incidenceSurplus P + 2 * toricTau (polar P) +
        2 * polygonDefect P ≤ 3 * excess (polar P) ∧
      48 - fv P 1 + 2 * toricTau (polar P) ≤ excess P := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hQ5 : finrank ℝ (vectorSpan ℝ (polar P)) = 5 :=
    (finrank_vectorSpan_eq_five hfull hc hP h5).2
  have h0 := hc.core_zero hP hfull
  have e1 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e5 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  have h14 : (extremePoints ℝ (polar P)).ncard = 14 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨hB1, hB2⟩ := finsum_pairLift_vertexSurplus_le_of_ncard_eq_fourteen hQ hP.fullDim_polar
    (centralAt_polar hc) h5' h14 (by rw [faceCount_polar hP hfull hc]; exact h239)
  have hp := (centralAt_polar hc).natCard_eq_two_mul_natCard_antipodalPairs hQ (k := 5)
    (by norm_num) hQ5.ge
  have hb := four_mul_chargeSum_polar_sub_eq hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_polar_eq hP hfull hc h5
  have hg := two_mul_facetSurplus_gap_polar_eq hP hfull hc h5
  simp only [excess, fv] at hb hB hg e5 ⊢
  refine ⟨?_, ?_⟩
  · have : (Nat.card {G : Face (polar P) // G.rank = 5} : ℤ) =
        2 * Nat.card (AntipodalPairs (polar P) 5) := by exact_mod_cast hp
    linarith
  · linarith

/-- **`P` has fourteen vertices** (`X = P`, `ℓ = f₄(P)`): if
`s(P) ≤ 239` and `f₀(P) = 14`, then `150 - 2 f₄ + 4 k + 2 τ(P) + 2 V ≤ 3 x` and
`48 - f₄ + 2 τ(P) ≤ y`, with `x`, `y`, `k`, `V` as above. Node sums at `X = P`;
`2 #pairs = f₄` by `natCard_eq_two_mul_natCard_antipodalPairs`. -/
theorem excess_bounds_of_vertices_eq_fourteen [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h239 : faceCount P ≤ 239) (hn : fv P 1 = 14) :
    150 - 2 * fv P 5 + 4 * incidenceSurplus P + 2 * toricTau P + 2 * polygonDefect P ≤
        3 * excess P ∧
      48 - fv P 5 + 2 * toricTau P ≤ excess (polar P) := by
  have hP5 : finrank ℝ (vectorSpan ℝ P) = 5 := (finrank_vectorSpan_eq_five hfull hc hP h5).1
  have h14 : (extremePoints ℝ P).ncard = 14 := by
    have h1 := hP.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨hB1, hB2⟩ :=
    finsum_pairLift_vertexSurplus_le_of_ncard_eq_fourteen hP hfull hc h5 h14 h239
  have hp := hc.natCard_eq_two_mul_natCard_antipodalPairs hP (k := 5) (by norm_num) hP5.ge
  have hb := four_mul_chargeSum_sub_eq hP hfull hc h5
  have hB := two_mul_finsum_vertexSurplus_eq hP hfull hc h5
  have hg := two_mul_facetSurplus_gap_eq hP hfull hc h5
  simp only [excess, fv] at hb hB hg hn ⊢
  refine ⟨?_, ?_⟩
  · have : (Nat.card {G : Face P // G.rank = 5} : ℤ) = 2 * Nat.card (AntipodalPairs P 5) := by
      exact_mod_cast hp
    linarith
  · linarith

/-! ### The bound at `ℓ ≤ 20` -/

/-- **Incidence bound on a fourteen-vertex shore at `ℓ ≤ 20`** (per facet): for `X` as above with
moreover `f₄(X) ≤ 20`, every facet `F` satisfies
`2 v + g ≤ e + 1`. A full facet has `v = 2` and `v + g + 1 ≤ e` (the strict seven-section gap);
any other facet has `v ≤ 1` and `v + g ≤ e` (seven-local-gap lemma (a), (c)). -/
theorem two_mul_vertexSurplus_add_toricG2_le_facetSurplus_add_one_of_ncard_eq_fourteen
    [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14)
    {F : Face X} (hF : F.rank = 5) (h239 : faceCount X ≤ 239)
    (h20 : Nat.card {G : Face X // G.rank = 5} ≤ 20) :
    2 * vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ facetSurplus (F : Set E) + 1 := by
  obtain ⟨h5le, h7le, hiff⟩ := ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 hF
  have hle := vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen hX hfull hc h5 h14 hF
    h239
  by_cases hfF : IsFullFacet F
  · have hlt := vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen hX hfull
      hc h5 h14 h239 h20 hfF
    have h7 := hiff.2 hfF
    rw [vertexSurplus] at hlt ⊢
    omega
  · have h7 : (extremePoints ℝ (F : Set E)).ncard ≠ 7 := fun h ↦ hfF (hiff.1 h)
    rw [vertexSurplus] at hle ⊢
    omega

/-- **Node sum on a fourteen-vertex shore at `ℓ ≤ 20`** (node form): for `X` as above with `f₄(X) ≤
20`, `2 B_X + G_X ≤ S_X + #pairs`, summing the previous item
over the antipodal facet pairs. -/
theorem finsum_pairLift_vertexSurplus_add_le_of_ncard_eq_fourteen [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) (h239 : faceCount X ≤ 239)
    (h20 : Nat.card {G : Face X // G.rank = 5} ≤ 20) :
    2 * ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ +
        ∑ᶠ σ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg σ ≤
      ∑ᶠ σ : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg σ +
        (Nat.card (AntipodalPairs X 5) : ℤ) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hσ : ∀ σ : AntipodalPairs X 5,
      2 * pairLift vertexSurplus vertexSurplus_neg σ + pairLift toricG2 toricG2_neg σ ≤
        pairLift facetSurplus facetSurplus_neg σ + 1 := by
    intro σ
    induction σ using Quotient.inductionOn with
    | h G =>
      exact two_mul_vertexSurplus_add_toricG2_le_facetSurplus_add_one_of_ncard_eq_fourteen hX
        hfull hc h5 h14 G.property h239 h20
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have h := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hσ σ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simpa using h

/-- **`Q` has fourteen vertices, `f₀(P) ≤ 20`** (orientation `X = Q`, `ℓ = f₀(P)`): if `s(P) ≤
239`, `f₄(P) = 14` and `f₀(P) ≤ 20`,
then `96 - 3 f₀ + 2 k + 2 τ(Q) ≤ x`. From `2 B_Q + G_Q ≤ S_Q + #pairs` at `X = polar P`, where
`f₄(Q) = f₀(P) ≤ 20` (`natCard_rank_polar` at `(1, 5)`), and the gap sum (c). -/
theorem excess_bound_of_facets_eq_fourteen_of_le_twenty [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h239 : faceCount P ≤ 239) (hm : fv P 5 = 14) (h20 : fv P 1 ≤ 20) :
    96 - 3 * fv P 1 + 2 * incidenceSurplus P + 2 * toricTau (polar P) ≤ excess P := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hQ5 : finrank ℝ (vectorSpan ℝ (polar P)) = 5 :=
    (finrank_vectorSpan_eq_five hfull hc hP h5).2
  have h0 := hc.core_zero hP hfull
  have e1 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e5 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  have h14 : (extremePoints ℝ (polar P)).ncard = 14 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    omega
  have h20' : Nat.card {G : Face (polar P) // G.rank = 5} ≤ 20 := by
    have : fv (polar P) 5 ≤ 20 := by omega
    exact_mod_cast this
  have hB2 := finsum_pairLift_vertexSurplus_add_le_of_ncard_eq_fourteen hQ hP.fullDim_polar
    (centralAt_polar hc) h5' h14 (by rw [faceCount_polar hP hfull hc]; exact h239) h20'
  have hp := (centralAt_polar hc).natCard_eq_two_mul_natCard_antipodalPairs hQ (k := 5)
    (by norm_num) hQ5.ge
  have hB := two_mul_finsum_vertexSurplus_polar_eq hP hfull hc h5
  have hg := two_mul_facetSurplus_gap_polar_eq hP hfull hc h5
  simp only [excess, fv] at hB hg hm e5 ⊢
  have : (Nat.card {G : Face (polar P) // G.rank = 5} : ℤ) =
      2 * Nat.card (AntipodalPairs (polar P) 5) := by exact_mod_cast hp
  linarith

/-- **`P` has fourteen vertices, `f₄(P) ≤ 20`** (`X = P`, `ℓ = f₄(P)`): if `s(P) ≤ 239`, `f₀(P) =
14` and `f₄(P) ≤ 20`, then
`96 - 3 f₄ + 2 k + 2 τ(P) ≤ y`. From `2 B_P + G_P ≤ S_P + #pairs` and the gap sum (c). -/
theorem excess_polar_bound_of_vertices_eq_fourteen_of_le_twenty [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (h239 : faceCount P ≤ 239) (hn : fv P 1 = 14) (h20 : fv P 5 ≤ 20) :
    96 - 3 * fv P 5 + 2 * incidenceSurplus P + 2 * toricTau P ≤ excess (polar P) := by
  have hP5 : finrank ℝ (vectorSpan ℝ P) = 5 := (finrank_vectorSpan_eq_five hfull hc hP h5).1
  have h14 : (extremePoints ℝ P).ncard = 14 := by
    have h1 := hP.fv_one_eq_ncard_extremePoints
    omega
  have h20' : Nat.card {G : Face P // G.rank = 5} ≤ 20 := by exact_mod_cast h20
  have hB2 := finsum_pairLift_vertexSurplus_add_le_of_ncard_eq_fourteen hP hfull hc h5 h14 h239
    h20'
  have hp := hc.natCard_eq_two_mul_natCard_antipodalPairs hP (k := 5) (by norm_num) hP5.ge
  have hB := two_mul_finsum_vertexSurplus_eq hP hfull hc h5
  have hg := two_mul_facetSurplus_gap_eq hP hfull hc h5
  simp only [excess, fv] at hB hg hn ⊢
  have : (Nat.card {G : Face P // G.rank = 5} : ℤ) = 2 * Nat.card (AntipodalPairs P 5) := by
    exact_mod_cast hp
  linarith

end CentralAt

/-! ### The row, strict part -/

/-- **The fourteen-vertex exclusion, strict part** no
centred centrally symmetric five-polytope with `s(P) ≤ 239` has fourteen vertices or fourteen
facets, so `StrictRow 14 m` and `StrictRow m 14` hold for every `m`; `Residual P` is not used.
With `ℓ = f₄(X)` for the fourteen-vertex shore `X`: `ℓ ≥ 16` from `N ≥ 30`, `q ≥ 1` from
`s(P) ≤ 239`, and `3 (x + y) = 510 - 15 ℓ - 12 q`. For `ℓ ≥ 21` the bounds without `ℓ ≤ 20` give
`3 (x + y) ≥ 294 - 5 ℓ`; for `ℓ ≤ 20` the bound at `ℓ ≤ 20` gives `3 (x + y) ≥ 438 - 11 ℓ`.
Both contradict `q ≥ 1` (using `k, τ(X), V ≥ 0`), so the parity of `ℓ` is not needed. -/
theorem strictRow_fourteen : ∀ m : ℤ, StrictRow 14 m ∧ StrictRow m 14 := by
  intro m
  refine ⟨fun {F} _ _ _ {P} hP hfull hc h5 _ h239 hn hm ↦ ?_,
    fun {F} _ _ _ {P} hP hfull hc h5 _ h239 hn hm ↦ ?_⟩
  · obtain ⟨hq, hxy, -, -, h30, hk, -, -, -⟩ := hc.sublevel_ledger hP hfull h5
    obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hP hfull h5
    have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
    rw [← polygonDefect_eq_finsum] at hV
    obtain ⟨hx, hy⟩ := CentralAt.excess_bounds_of_vertices_eq_fourteen hP hfull hc h5 h239 hn
    have hs : (faceCount P : ℤ) ≤ 239 := by exact_mod_cast h239
    rcases le_or_gt (fv P 5) 20 with h20 | h20
    · have hy' := CentralAt.excess_polar_bound_of_vertices_eq_fourteen_of_le_twenty hP hfull hc
        h5 h239 hn h20
      omega
    · omega
  · obtain ⟨hq, hxy, -, -, h30, hk, -, -, -⟩ := hc.sublevel_ledger hP hfull h5
    obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hP hfull h5
    have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
    rw [← polygonDefect_eq_finsum] at hV
    obtain ⟨hy, hx⟩ := CentralAt.excess_bounds_of_facets_eq_fourteen hP hfull hc h5 h239 hm
    have hs : (faceCount P : ℤ) ≤ 239 := by exact_mod_cast h239
    rcases le_or_gt (fv P 1) 20 with h20 | h20
    · have hx' := CentralAt.excess_bound_of_facets_eq_fourteen_of_le_twenty hP hfull hc h5 h239
        hm h20
      omega
    · omega

end KalaiD5
