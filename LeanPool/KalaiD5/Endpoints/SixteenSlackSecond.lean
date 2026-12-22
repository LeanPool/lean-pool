/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SixteenSlack
public import LeanPool.KalaiD5.LocalGeometry.CorrectedPrice

/-!
# The sixteen-vertex slack: the second inequality `τ + σ ≤ x - 32`

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space, `τ = toricTau X`,
`k = incidenceSurplus X`, `x = excess X`, `σ` the number of nodes with `v = 0` and `K_high` the sum
of the square cost `κ` over the nodes with `u ≥ 2`. All values are integers.

* `CentralAt.toricTau_nonneg` (a): `0 ≤ τ`, from `τ = G_X + k`, `g ≥ 0` at the facets (dimension
  four) and `k ≥ 0` (`sublevel_ledger` (e)).
* (b), for `f₀(X) = 16`: a facet of charge `u ≤ 1` has `g = 0`
  (`toricG2_eq_zero_of_charge_le_one_of_ncard_eq_sixteen`); with no full pyramid facet, a facet of
  charge `u ≥ 2` has `3 g ≤ κ` (`three_mul_toricG2_le_squareCost_of_ncard_eq_sixteen`); hence
  `3 (τ - k) ≤ K_high` (`three_mul_toricTau_sub_incidenceSurplus_le`).
* `CentralAt.toricTau_add_le_excess_sub_of_ncard_eq_sixteen` (c): `τ + σ ≤ x - 32`, from
  `sixteen_slack` and (b); and `toricTau_eq_zero_of_excess_eq_thirty_two`: at `x = 32`,
  `τ = 0`, `k = 0` and `σ = 0`.
* (d) the same two statements under `faceCount X ≤ 239` instead of `hA` and `hpyr`.

No hypothesis bounds `g`, `κ`, `τ` or an excess.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- A facet of a full-dimensional polytope in a five-dimensional space is a nonempty polytope of
dimension four. -/
private theorem facet_finrank_eq_four [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    {F : Face X} (hF : F.rank = 5) :
    PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hr := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  exact ⟨F.isFaceOf.polytopeSet hX, by omega⟩

/-- A facet of a sixteen-vertex shore has `v ≤ 3`
(`two_mul_ncard_extremePoints_le_of_isFaceOf`). -/
private theorem vertexSurplus_le_three_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5) :
    vertexSurplus (F : Set E) ≤ 3 := by
  have h4 := (facet_finrank_eq_four hX hF).2
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hFP : (F : Set E) ≠ X := F.coe_ne_of_rank_eq_finrank (by rw [hF, hd]) (by omega)
  have hFf : IsFaceOf (F : Set E) X := F.isFaceOf
  have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hFf hFP
  rw [h16] at hB
  simp only [vertexSurplus]
  omega

/-- **Sixteen slack second (a)**: `0 ≤ τ(X)`. By `G_X = τ - k`, `g ≥ 0` at every facet
(a polytope of dimension four, `toricG2_nonneg`) and `k ≥ 0` (`sublevel_ledger` (e)). No
hypothesis beyond the setting. -/
theorem toricTau_nonneg [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) : 0 ≤ toricTau X := by
  have hG := finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  have hk : (0 : ℤ) ≤ incidenceSurplus X := (hc.sublevel_ledger hX hfull h5).2.2.2.2.2.1
  have hnn : 0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π := by
    refine finsum_nonneg fun π ↦ ?_
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨hFp, h4⟩ := facet_finrank_eq_four hX G.2
      exact hFp.toricG2_nonneg (by omega)
  linarith

/-- **Low nodes** (sixteen slack second (b)): on a sixteen-vertex shore, a facet of charge
`u ≤ 1` has `g = 0`. Indeed `4 g ≤ 2 u + v (v - 3) ≤ 2` since `0 ≤ v ≤ 3`
(`four_mul_toricG2_le_of_finrank_eq_four`, `vertexSurplus_nonneg`), and `g ≥ 0`. -/
theorem toricG2_eq_zero_of_charge_le_one_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5)
    (hu : charge (F : Set E) ≤ 1) : toricG2 (F : Set E) = 0 := by
  obtain ⟨hFp, h4⟩ := facet_finrank_eq_four hX hF
  have hv3 := vertexSurplus_le_three_of_ncard_eq_sixteen hX hfull hc h5 h16 hF
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hb := hFp.four_mul_toricG2_le_of_finrank_eq_four h4
  have hg := hFp.toricG2_nonneg (by omega)
  generalize vertexSurplus (F : Set E) = v at hv0 hv3 hb
  interval_cases v <;> omega

/-- **High nodes** (sixteen slack second (b)): on a sixteen-vertex shore with no full pyramid
facet, a facet of charge `u ≥ 2` has `3 g ≤ κ` (`three_mul_toricG2_le_squareCost`; if `v = 3` the
facet is full, `isFullFacet_of_two_mul_ncard_extremePoints_eq`, hence not a pyramid). -/
theorem three_mul_toricG2_le_squareCost_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) (hu : 2 ≤ charge (F : Set E)) :
    3 * toricG2 (F : Set E) ≤ squareCost (F : Set E) := by
  obtain ⟨hFp, h4⟩ := facet_finrank_eq_four hX hF
  have hv3 := vertexSurplus_le_three_of_ncard_eq_sixteen hX hfull hc h5 h16 hF
  refine hFp.three_mul_toricG2_le_squareCost h4 hv3 hu fun hv R a ↦ ?_
  have h8 : 2 * (extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ X).ncard := by
    simp only [vertexSurplus] at hv; omega
  exact hpyr F (isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5]) h8) R a

/-- **Node prices** (sixteen slack second (b)): on a sixteen-vertex shore with no full
pyramid facet, `3 (τ - k) ≤ K_high`. The low nodes have `g = 0`, so `G_X = τ - k` is the sum of `g`
over the high nodes, on which `3 g ≤ κ`. -/
theorem three_mul_toricTau_sub_incidenceSurplus_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    3 * (toricTau X - incidenceSurplus X) ≤
      ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
        pairLift squareCost squareCost_neg π.1 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  rw [← finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5]
  have hlow : ∀ π : AntipodalPairs X 5, ¬ 2 ≤ pairCharge π → pairLift toricG2 toricG2_neg π = 0
    := by
    intro π hπ
    induction π using Quotient.inductionOn with
    | h G =>
      exact toricG2_eq_zero_of_charge_le_one_of_ncard_eq_sixteen hX hfull hc h5 h16 G.2 (by
        change ¬ 2 ≤ charge ((G.1 : Face X) : Set E) at hπ; omega)
  have hhigh : ∀ π : AntipodalPairs X 5, 2 ≤ pairCharge π →
      3 * pairLift toricG2 toricG2_neg π ≤ pairLift squareCost squareCost_neg π := by
    intro π hπ
    induction π using Quotient.inductionOn with
    | h G =>
      exact three_mul_toricG2_le_squareCost_of_ncard_eq_sixteen hX hfull hc h5 h16 hpyr G.2 hπ
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π ↦ 2 ≤ pairCharge π),
    Finset.sum_eq_zero fun π hπ ↦ hlow π (Finset.mem_filter.1 hπ).2, add_zero,
    ← Finset.sum_subtype (Finset.univ.filter fun π : AntipodalPairs X 5 ↦ 2 ≤ pairCharge π)
      (by simp) (fun π ↦ pairLift squareCost squareCost_neg π),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun π hπ ↦ hhigh π (Finset.mem_filter.1 hπ).2

/-- **The second sixteen-vertex inequality** (sixteen slack second (c)): under the
hypotheses of `sixteen_slack` and no full pyramid facet, `τ + σ ≤ x - 32`, where `σ` counts the
nodes with `v = 0`. It combines `sixteen_slack`, `3 k + 3 σ + K_high ≤ 3 (x - 32)`, with
`3 (τ - k) ≤ K_high`. -/
theorem toricTau_add_le_excess_sub_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    toricTau X + (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤ excess X - 32 := by
  have h1 := sixteen_slack hX hfull hc h5 h16 hA
  have h2 := three_mul_toricTau_sub_incidenceSurplus_le hX hfull hc h5 h16 hpyr
  linarith

/-- **The second inequality at `x(X) = 32`** (sixteen slack second (c)):
under the hypotheses of `toricTau_add_le_excess_sub_of_ncard_eq_sixteen`, if `x(X) = 32` then
`τ = 0`, `k = 0` and `σ = 0`. -/
theorem toricTau_eq_zero_of_excess_eq_thirty_two [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 32) :
    toricTau X = 0 ∧ incidenceSurplus X = 0 ∧
      (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) = 0 := by
  have h1 := toricTau_add_le_excess_sub_of_ncard_eq_sixteen hX hfull hc h5 h16 hA hpyr
  have h2 := toricTau_nonneg hX hfull hc h5
  have h3 : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  have h4 := (eq_zero_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx).1
  rw [hx] at h1
  refine ⟨by linarith, h4, by linarith⟩

/-- The hypotheses `hA` and `hpyr` follow from `s(X) ≤ 239`
(`two_hundred_forty_three_le_faceCount_of_combEquiv_three_one`, `residualSide_of_faceCount_le`
with `ResidualSide.noFullPyramid`). -/
private theorem hA_hpyr_of_faceCount_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h239 : faceCount X ≤ 239) :
    (∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) ∧
    (∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) := by
  refine ⟨fun F hF hT ↦ ?_, ?_⟩
  · have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hc hF hT
    omega
  · have hR := hc.residualSide_of_faceCount_le hX hfull h5 h239
    exact fun F hF R a ↦ hR.noFullPyramid h5 F hF R a

/-- **The strict form** (sixteen slack second (d)): if `f₀(X) = 16` and `s(X) ≤ 239`, then
`τ + σ ≤ x - 32`. Neither `hA` nor `hpyr` is assumed. -/
theorem toricTau_add_le_excess_sub_of_faceCount_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) :
    toricTau X + (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤ excess X - 32 := by
  obtain ⟨hA, hpyr⟩ := hA_hpyr_of_faceCount_le hX hfull hc h5 h239
  exact toricTau_add_le_excess_sub_of_ncard_eq_sixteen hX hfull hc h5 h16 hA hpyr

/-- **The strict form at `x(X) = 32`** (sixteen slack second (d)): if `f₀(X) = 16`,
`s(X) ≤ 239` and `x(X) = 32`, then `τ = 0`, `k = 0` and `σ = 0`. -/
theorem toricTau_eq_zero_of_excess_eq_thirty_two_of_faceCount_le [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) (hx : excess X = 32) :
    toricTau X = 0 ∧ incidenceSurplus X = 0 ∧
      (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) = 0 := by
  obtain ⟨hA, hpyr⟩ := hA_hpyr_of_faceCount_le hX hfull hc h5 h239
  exact toricTau_eq_zero_of_excess_eq_thirty_two hX hfull hc h5 h16 hA hpyr hx

end CentralAt

end KalaiD5
