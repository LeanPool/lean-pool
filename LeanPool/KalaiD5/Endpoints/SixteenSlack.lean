/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Endpoints.WeightedLinks
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight
public import LeanPool.KalaiD5.LocalGeometry.SquareCostNonneg
public import LeanPool.KalaiD5.LocalGeometry.SquareWeightNeg
public import LeanPool.KalaiD5.Recognition.FullProducts
public import LeanPool.KalaiD5.Recognition.SectionFacet
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# The sixteen-vertex slack: the square-cost ledger identity

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space, with polar `Y`.
For a node `{F, -F}` of `X` (an antipodal pair of facets) the square cost is
`κ_F = 3 - 5 v_F + 4 u_F + 2 g_F + ω_F` (square counts (f)).

* `CentralAt.finsum_pairLift_squareCost_eq` (a): in `ℤ`, with `W = Σ_{X/±} ω_F`, `ℓ = f₀(X)`,
  `x = excess X`, `V = polygonDefect X` and `k = incidenceSurplus X`,
  `Σ_{X/±} κ_F = W - 2 V + 3 (x - 3 ℓ + 16) - 3 k`.
  No hypothesis beyond the setting is used.
* `CentralAt.finsum_pairLift_squareCost_eq_of_ncard_eq_sixteen` (b): if moreover
  `f₀(X) = 16` and no full facet has the type `Δ₃ × Δ₁`, then `Σ_{X/±} κ = 3 σ + K_high`, where `σ`
  counts the nodes with `v = 0` and `K_high` sums `κ` over the nodes with `u ≥ 2`.
* `CentralAt.sixteen_slack` (c): under the same hypotheses
  `3 k + 3 σ + K_high ≤ 3 (x - 32)`.
* `CentralAt.squareCost_nonneg_of_ncard_eq_sixteen` (d): if `f₀(X) = 16` and no full
  facet is a pyramid, a facet of charge `u ≥ 2` has `κ ≥ 0`.
* `CentralAt.thirty_two_le_excess_of_ncard_eq_sixteen` (d): `x(X) ≥ 32` (hypotheses of (c) and no
  full pyramid facet).
* `CentralAt.eq_zero_of_excess_eq_thirty_two` (d): if `x(X) = 32` then `k = σ = 0`, `κ = 0` at every
  high node and `Σ_{X/±} ω = 2 V`.
* `CentralAt.thirty_two_le_excess_of_faceCount_le` (e): if `f₀(X) = 16` and `s(X) ≤ 239` then
  `x(X) ≥ 32`; neither `hA` nor `hpyr` is a hypothesis
  (`two_hundred_forty_three_le_faceCount_of_combEquiv_three_one` and `residualSide_of_faceCount_le`
  with `ResidualSide.noFullPyramid` supply them).

Proof: sum `κ_F` over the nodes (`pairLift_mk`, `Finset.sum_add_distrib`) and substitute the
pair sums `B_X`, `B_Y`, `S_Y`, `G_X`, `G_Y` (`PairSums.lean`, `RowFourteen.lean`), the
count `f₄(X) = 2 p` (`CentralAt.natCard_eq_two_mul_natCard_antipodalPairs`) and the clauses (e),
(f) of `CentralAt.sublevel_ledger`; the final step is linear arithmetic.

Proof of (b), (c): at a facet of a sixteen-vertex shore `0 ≤ u`, `v ≤ 3`
(`two_mul_ncard_extremePoints_le_of_isFaceOf`) and `v ≤ 2u`
(`vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen`, its second case excluded by the
hypothesis), so a node of charge `u ≤ 1` has `κ = 3` if `v = 0` and `κ = 0` otherwise
(`squareCost_eq_three_of_vertexSurplus_eq_zero`, `squareCost_eq_zero_of_charge_eq_one`), and
`v = 0` forces `u = 0`. Summing over the nodes split at `2 ≤ u` gives (b). For (c), (a) at
`f₀ = 16`, (b) and `Σ_{X/±} ω ≤ 2 V` (`finsum_pairLift_squareWeight_le`) combine linearly.

Proof of (d): a facet of a sixteen-vertex shore has `v ≤ 3`, and `v = 3` makes it full
(`isFullFacet_of_two_mul_ncard_extremePoints_eq`), so `squareCost_nonneg_of_two_le_charge` applies.
Then `K_high ≥ 0`, `σ ≥ 0` and `k ≥ 0` (`sublevel_ledger`), and (c) gives `x ≥ 32`; at `x = 32` all
three vanish, hence every high term, and (a) gives `Σ ω = 2 V`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- The square cost of a node `{F, -F}` is `3 - 5 v + 4 u + 2 g + ω`, as an integer sum over the
antipodal pairs of facets (square counts (f), summed over the nodes). -/
private theorem finsum_pairLift_squareCost_eq_sum [FiniteDimensional ℝ E] (hX : PolytopeSet X) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift squareCost squareCost_neg π =
      3 * (Nat.card (AntipodalPairs X 5) : ℤ) -
        5 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        4 * ∑ᶠ π : AntipodalPairs X 5, pairCharge π +
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift squareWeight squareWeight_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift squareCost squareCost_neg π =
      3 - 5 * pairLift vertexSurplus vertexSurplus_neg π + 4 * pairCharge π +
        2 * pairLift toricG2 toricG2_neg π + pairLift squareWeight squareWeight_neg π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G => exact rfl
  simp only [hπ, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  ring

/-- **The square-cost ledger identity** (sixteen slack (a)): for a
full-dimensional polytope `X` centred at `0` in a five-dimensional space, in `ℤ`,
`Σ_{X/±} κ = Σ_{X/±} ω - 2 V + 3 (x - 3 f₀ + 16) - 3 k`, where `κ` is the square cost and `ω` the
square weight of the antipodal facet pairs, `V = polygonDefect X`, `x = excess X` and
`k = incidenceSurplus X`. No hypothesis beyond the setting. -/
theorem finsum_pairLift_squareCost_eq [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift squareCost squareCost_neg π =
      ∑ᶠ π : AntipodalPairs X 5, pairLift squareWeight squareWeight_neg π -
        2 * polygonDefect X + 3 * (excess X - 3 * fv X 1 + 16) - 3 * incidenceSurplus X := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have h2 := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  have hS := finsum_pairLift_squareCost_eq_sum hX
  have hBX := two_mul_finsum_pairLift_vertexSurplus hX hfull hc h5
  have hBY := two_mul_finsum_pairLift_vertexSurplus_polar hX hfull hc h5
  have hSY := two_mul_finsum_pairLift_facetSurplus_polar hX hfull hc h5
  have hGY := finsum_pairLift_toricG2_polar hX hfull hc h5
  have hGX' := finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  have hGY' := finsum_pairLift_toricG2_polar_eq_toricTau_sub hX hfull hc h5
  obtain ⟨-, -, -, -, -, -, he, hT, -⟩ := hc.sublevel_ledger hX hfull h5
  change _ = _ - _ + 2 * chargeSum X at hGY
  have h2' : (Nat.card {G : Face X // G.rank = 5} : ℤ) = 2 * Nat.card (AntipodalPairs X 5) := by
    exact_mod_cast h2
  simp only [excess, fv, polygonDefect, chargeSum, flag04] at hS hBX hBY hSY hGY hGX' hGY' he hT ⊢
  rw [hS]
  linarith

/-- A facet `F` (a face of rank five) of a polytope `X` with `v = 0` has charge `u = 0`
(`squareCost_eq_three_of_vertexSurplus_eq_zero`). -/
private theorem charge_eq_zero_of_vertexSurplus_eq_zero [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5) (hv : vertexSurplus (F : Set E) = 0) :
      charge (F : Set E) = 0 := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hr := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by omega
  exact ((F.isFaceOf.polytopeSet hX).squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv).1

/-- **Low nodes of a sixteen-vertex shore** (sixteen slack (b), the facet step): on a
five-dimensional polytope `X` with sixteen vertices and no full facet of type `Δ₃ × Δ₁`, a facet
`F` of charge `u ≤ 1` has square cost `3` if `v = 0` and `0` otherwise. Indeed `0 ≤ u`, `v ≤ 3`
(`two_mul_ncard_extremePoints_le_of_isFaceOf`) and `v ≤ 2u`
(`vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen`), so `u = 0 ↔ v = 0`. -/
private theorem squareCost_eq_of_charge_lt_two [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {F : Face X} (hF : F.rank = 5) (hu : charge (F : Set E) < 2) :
    squareCost (F : Set E) = if vertexSurplus (F : Set E) = 0 then 3 else 0 := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hFf : IsFaceOf (F : Set E) X := F.isFaceOf
  have hFp : PolytopeSet (F : Set E) := hFf.polytopeSet hX
  have hr := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by omega
  have hFP : (F : Set E) ≠ X := fun h ↦ by
    rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at hr
    omega
  have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hFf hFP
  rw [h16] at hB
  have hv3 : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have hv2u : vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) := by
    rcases vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull hc h5 h16 hF with
      h | ⟨hfF, hcF⟩
    · exact h.1
    · exact absurd hcF (hA F hfF)
  by_cases hv : vertexSurplus (F : Set E) = 0
  · simp only [hv, ↓reduceIte]
    exact (hFp.squareCost_eq_three_of_vertexSurplus_eq_zero h4 hv).2.2.2.2.2
  · simp only [hv, ↓reduceIte]
    have hu1 : charge (F : Set E) = 1 := by omega
    exact (hFp.squareCost_eq_zero_of_charge_eq_one h4 hu1 hv3).2.2

/-- **Square-cost ledger on a sixteen-vertex shore** (sixteen slack (b)): if
`X` is a full-dimensional polytope centred at `0` in a five-dimensional space with sixteen
vertices and no full facet of type `Δ₃ × Δ₁`, then `Σ_{X/±} κ = 3 σ + K_high`, where `σ` is the
number of nodes `{F, -F}` with `v = 0` (the simplex nodes) and `K_high` is the sum of `κ` over the
nodes of charge `u ≥ 2`. -/
theorem finsum_pairLift_squareCost_eq_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ
      simplexModel 1)) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift squareCost squareCost_neg π =
      3 * (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
        ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
          pairLift squareCost squareCost_neg π.1 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, ¬ 2 ≤ pairCharge π →
      pairLift squareCost squareCost_neg π =
        if pairLift vertexSurplus vertexSurplus_neg π = 0 then 3 else 0 := by
    intro π hπ
    induction π using Quotient.inductionOn with
    | h G =>
      exact squareCost_eq_of_charge_lt_two hX hfull hc h5 h16 hA G.2 (by
        change ¬ 2 ≤ charge ((G.1 : Face X) : Set E) at hπ; omega)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π ↦ 2 ≤ pairCharge π),
    ← Finset.sum_subtype (Finset.univ.filter fun π : AntipodalPairs X 5 ↦ 2 ≤ pairCharge π)
      (by simp) (fun π ↦ pairLift squareCost squareCost_neg π), add_comm]
  congr 1
  have hv : ∀ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π = 0 →
      ¬ 2 ≤ pairCharge π := by
    intro π hπ
    induction π using Quotient.inductionOn with
    | h G =>
      have := charge_eq_zero_of_vertexSurplus_eq_zero hX G.2 hπ
      change ¬ 2 ≤ charge ((G.1 : Face X) : Set E)
      omega
  rw [Finset.sum_congr rfl fun π hmem ↦ hπ π (Finset.mem_filter.1 hmem).2, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have : (Finset.univ.filter fun π : AntipodalPairs X 5 ↦ ¬ 2 ≤ pairCharge π).filter
      (fun π ↦ pairLift vertexSurplus vertexSurplus_neg π = 0) =
        Finset.univ.filter fun π : AntipodalPairs X 5 ↦ pairLift vertexSurplus
          vertexSurplus_neg π = 0 := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv π h, h⟩⟩
  rw [this]
  ring

/-- **The first sixteen-vertex inequality** (sixteen slack (c)): under the
hypotheses of `finsum_pairLift_squareCost_eq_of_ncard_eq_sixteen`,
`3 k + 3 σ + K_high ≤ 3 (x - 32)`, with `k = incidenceSurplus X`, `x = excess X`. It combines the
square-cost ledger identity (a) at `f₀ = 16`, the evaluation (b) and the weighted-link bound
`Σ_{X/±} ω ≤ 2 V` (`finsum_pairLift_squareWeight_le`). -/
theorem sixteen_slack [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ
      simplexModel 1)) :
    3 * incidenceSurplus X +
      3 * (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) +
        ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
          pairLift squareCost squareCost_neg π.1 ≤ 3 * (excess X - 32) := by
  have h1 := finsum_pairLift_squareCost_eq hX hfull hc h5
  have h2 := finsum_pairLift_squareCost_eq_of_ncard_eq_sixteen hX hfull hc h5 h16 hA
  have h3 := finsum_pairLift_squareWeight_le hX hfull hc h5 h16
  have h4 := hX.fv_one_eq_ncard_extremePoints
  have h5' : fv X 1 = 16 := by rw [h4, h16]; rfl
  rw [h5'] at h1
  linarith

/-- **High nodes of a sixteen-vertex shore** (sixteen slack (d), the facet step): on a
five-dimensional polytope `X` with sixteen vertices and no full pyramid facet, a facet `F` of
charge `u ≥ 2` has square cost `κ ≥ 0`. A facet has `f₀(F) ≤ 8`, so `v ≤ 3`; if `v = 3` then
`2 f₀(F) = 16 = f₀(X)` and `F` is full, hence not a pyramid. -/
theorem squareCost_nonneg_of_ncard_eq_sixteen [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) (hu : 2 ≤ charge (F : Set E)) :
    0 ≤ squareCost (F : Set E) := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hFf : IsFaceOf (F : Set E) X := F.isFaceOf
  have hFp : PolytopeSet (F : Set E) := hFf.polytopeSet hX
  have hr := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by omega
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hFP : (F : Set E) ≠ X := F.coe_ne_of_rank_eq_finrank (by rw [hF, hd]) (by omega)
  have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hFf hFP
  rw [h16] at hB
  have hv3 : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  refine hFp.squareCost_nonneg_of_two_le_charge h4 hv3 hu fun hv R a ↦ ?_
  have h8 : 2 * (extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ X).ncard := by
    simp only [vertexSurplus] at hv; omega
  exact hpyr F (isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5]) h8) R a

/-- The square cost is nonnegative at every high node of a sixteen-vertex shore without full
pyramid facets. -/
private theorem pairLift_squareCost_nonneg [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (π : AntipodalPairs X 5) (hπ : 2 ≤ pairCharge π) :
    0 ≤ pairLift squareCost squareCost_neg π := by
  induction π using Quotient.inductionOn with
  | h G => exact squareCost_nonneg_of_ncard_eq_sixteen hX hfull hc h5 h16 hpyr G.2 hπ

/-- `K_high ≥ 0` for a sixteen-vertex shore without full pyramid facets. -/
private theorem K_high_nonneg [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    0 ≤ ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
      pairLift squareCost squareCost_neg π.1 :=
  finsum_nonneg fun π ↦ pairLift_squareCost_nonneg hX hfull hc h5 h16 hpyr π.1 π.2

/-- **The corollary `x(X) ≥ 32`** (sixteen slack (d)): if `X` is a
full-dimensional polytope centred at `0` in a five-dimensional space with sixteen vertices, no full
facet of type `Δ₃ × Δ₁` and no full pyramid facet, then `32 ≤ x(X)`. -/
theorem thirty_two_le_excess_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    32 ≤ excess X := by
  have h1 := sixteen_slack hX hfull hc h5 h16 hA
  have h2 := K_high_nonneg hX hfull hc h5 h16 hpyr
  have h3 : (0 : ℤ) ≤ incidenceSurplus X :=
    (hc.sublevel_ledger hX hfull h5).2.2.2.2.2.1
  have h4 : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  linarith

/-- **The equality consequences at `x(X) = 32`** (sixteen slack (d)): under the
hypotheses of `thirty_two_le_excess_of_ncard_eq_sixteen`, if `x(X) = 32` then `k(X) = 0`, there is
no simplex node (`σ(X) = 0`), `κ = 0` at every high node and `Σ_{X/±} ω = 2 V(X)`. -/
theorem eq_zero_of_excess_eq_thirty_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 32) :
    incidenceSurplus X = 0 ∧
      Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} = 0 ∧
      (∀ π : AntipodalPairs X 5, 2 ≤ pairCharge π →
        pairLift squareCost squareCost_neg π = 0) ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift squareWeight squareWeight_neg π =
        2 * polygonDefect X := by
  have hs := sixteen_slack hX hfull hc h5 h16 hA
  have hK := K_high_nonneg hX hfull hc h5 h16 hpyr
  have hk : (0 : ℤ) ≤ incidenceSurplus X := (hc.sublevel_ledger hX hfull h5).2.2.2.2.2.1
  have hσ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  rw [hx] at hs
  have hk0 : incidenceSurplus X = 0 := by linarith
  have hσ0 : (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) = 0 := by linarith
  have hK0 : ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
      pairLift squareCost squareCost_neg π.1 = 0 := by linarith
  refine ⟨hk0, by exact_mod_cast hσ0, ?_, ?_⟩
  · have := hX.finite_face
    have : Finite (AntipodalPairs X 5) := Quotient.finite _
    have : Fintype {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_eq_zero_iff_of_nonneg fun π _ ↦
        pairLift_squareCost_nonneg hX hfull hc h5 h16 hpyr π.1 π.2] at hK0
    intro π hπ
    exact hK0 ⟨π, hπ⟩ (Finset.mem_univ _)
  · have h1 := finsum_pairLift_squareCost_eq hX hfull hc h5
    have h2 := finsum_pairLift_squareCost_eq_of_ncard_eq_sixteen hX hfull hc h5 h16 hA
    have h5' : fv X 1 = 16 := by rw [hX.fv_one_eq_ncard_extremePoints, h16]; rfl
    rw [h5', hx, hk0] at h1
    rw [hσ0, hK0] at h2
    linarith

/-- **The strict form** (sixteen slack (e)): if `f₀(X) = 16` and `s(X) ≤ 239`, then
`32 ≤ x(X)`. Neither `hA` nor `hpyr` is assumed: a full facet of type `Δ₃ × Δ₁` forces
`243 ≤ s(X)` (`two_hundred_forty_three_le_faceCount_of_combEquiv_three_one`), and the residual
side facts hold for `s(X) ≤ 239` (`residualSide_of_faceCount_le`, `ResidualSide.noFullPyramid`). -/
theorem thirty_two_le_excess_of_faceCount_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) : 32 ≤ excess X := by
  have hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := fun F hF hT ↦ by
    have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hc hF hT
    omega
  have hR := hc.residualSide_of_faceCount_le hX hfull h5 h239
  exact thirty_two_le_excess_of_ncard_eq_sixteen hX hfull hc h5 h16 hA
    fun F hF R a ↦ hR.noFullPyramid h5 F hF R a

end CentralAt

end KalaiD5
