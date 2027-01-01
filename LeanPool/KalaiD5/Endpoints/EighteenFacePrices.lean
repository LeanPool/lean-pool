/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ReducedShore
public import LeanPool.KalaiD5.Endpoints.ShoreLocalPrices
public import LeanPool.KalaiD5.Endpoints.RowFourteen

/-!
# Opposite stress prices on an eighteen-vertex shore

For a shore `X ∈ {P, polar P}` with `f₀(X) = 18` and `X'` the other shore with `m'` vertices, write
`τ` for `toricTau`, `k = incidenceSurplus P` and `n_E` for the number of type-`E` nodes of `X`.
In `ℤ`:

* (L) `10 τ(X) - 6 τ(X') - 4 k + 8 n_E ≤ 21 ξ - 9 ξ' - 27 m' + 198` on a reduced shore;
* (2) if `m' ≤ 18` and no facet of `X'` has type `D`:
  `18 τ(X) + 64 n_E ≤ 3 (56 ξ - 15 ξ' - 69 m' + 336)`, and the face form
  `9 τ(X) + 32 n_E ≤ 3 (56 f₁ - 15 f₃ + 3 m' - 2352)`;
* (3) if `m' ≤ 20`: `6 τ(X) + 64 n_E ≤ 3 (56 ξ - 15 ξ' - 61 m' + 284)`, and
  `3 τ(X) + 32 n_E ≤ 3 (56 f₁ - 15 f₃ + 7 m' - 2378)`.

The orientation `X = polar P` is `CentralAt.eighteen_flag_ledger_polar`,
`CentralAt.eighteen_face_price_two_polar`, `CentralAt.eighteen_face_price_three_polar`; the
orientation `X = P` is `CentralAt.eighteen_flag_ledger`, `CentralAt.eighteen_face_price_two`,
`CentralAt.eighteen_face_price_three`. `polar (polar P)` is never identified with `P`.

Each proof collects the ingredients (`source_excess_price`, the pair sums, the
flag ledger, the local prices of `ShoreLocalPrices`) and closes with `linarith`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The stress sum `G_X` over the antipodal facet pairs of a polytope is nonnegative. -/
private theorem finsum_toricG2_nonneg' {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π :=
  finsum_nonneg fun π ↦ Quotient.inductionOn π fun G ↦ by
    obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
    exact hG.toricG2_nonneg (by rw [h4]; norm_num)

omit [FiniteDimensional ℝ E] in
/-- The polar setup: `polar P` is a full-dimensional polytope centred at `0` in a five-dimensional
space. -/
private theorem polar_shore' {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  exact ⟨hQ, hP.fullDim_polar, centralAt_polar hc, by rw [Subspace.dual_finrank_eq, h5]⟩

/-- Rank duality: `f_k(polar P) = f_j(P)` for `j + k = 6`. -/
private theorem fv_polar' {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {j k : ℕ} (hjk : j + k = 6) :
    fv (polar P) k = fv P j := by
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := j) (k := k) (by omega)

/-- The dictionary: twice the vertex and facet surplus sums over the nodes of each shore, in terms
of `k = incidenceSurplus P`, the vertex numbers and the excesses. -/
private theorem dict_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
        2 * incidenceSurplus P + 4 * (fv P 1 + fv P 5) - 8 - 5 * fv P 1 ∧
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
        2 * incidenceSurplus P + 4 * (fv P 1 + fv P 5) - 8 - 5 * fv P 5 ∧
    2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π = excess P ∧
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
        excess (polar P) := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have h1 := two_mul_finsum_pairLift_vertexSurplus_polar hP hfull hc h5
  have h2 := two_mul_finsum_pairLift_vertexSurplus hP hfull hc h5
  have h3 := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  have h4 := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have e1 := fv_polar' hP hfull hc h5 (j := 5) (k := 1) rfl
  have e2 := fv_polar' hP hfull hc h5 (j := 4) (k := 2) rfl
  simp only [flag04, fv, excess] at hk e1 e2 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- (L), orientation `X = polar P`: the flag ledger on a reduced eighteen-vertex shore `polar P`. -/
theorem eighteen_flag_ledger_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (hred : IsReducedShore (polar P)) :
    10 * toricTau (polar P) - 6 * toricTau P - 4 * incidenceSurplus P +
        8 * ((typeENodes (polar P)).ncard : ℤ) ≤
      21 * excess (polar P) - 9 * excess P - 27 * fv P 1 + 198 := by
  have hiii := (source_excess_price_polar hP hfull hc h5 hm hred).2.2
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have gP := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at gQ gP
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  linarith

/-- (2), orientation `X = polar P`: the opposite stress price when `f₁(P) ≤ 18` and no facet of
`P` has type `D`, in excess form and face form. -/
theorem eighteen_face_price_two_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (hred : IsReducedShore (polar P)) (hn : fv P 1 ≤ 18)
    (hD : ∀ F : Face P, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    18 * toricTau (polar P) + 64 * ((typeENodes (polar P)).ncard : ℤ) ≤
        3 * (56 * excess (polar P) - 15 * excess P - 69 * fv P 1 + 336) ∧
      9 * toricTau (polar P) + 32 * ((typeENodes (polar P)).ncard : ℤ) ≤
        3 * (56 * fv (polar P) 2 - 15 * fv (polar P) 4 + 3 * fv P 1 - 2352) := by
  have hL := eighteen_flag_ledger_polar hP hfull hc h5 hm hred
  have hst := four_mul_finsum_toricG2_le_three_mul hP hfull hc h5
    (by have := hP.fv_one_eq_ncard_extremePoints; omega) hD
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
  rw [← chargeSum] at gQ
  have g0 := finsum_toricG2_nonneg' (polar_shore' hP hfull hc h5).1
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  have e1 := fv_polar' hP hfull hc h5 (j := 5) (k := 1) rfl
  have e4 := fv_polar' hP hfull hc h5 (j := 2) (k := 4) rfl
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  constructor <;> linarith

/-- (3), orientation `X = polar P`: the opposite stress price when `f₁(P) ≤ 20`, in excess form and
face form. -/
theorem eighteen_face_price_three_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (hred : IsReducedShore (polar P)) (hn : fv P 1 ≤ 20) :
    6 * toricTau (polar P) + 64 * ((typeENodes (polar P)).ncard : ℤ) ≤
        3 * (56 * excess (polar P) - 15 * excess P - 61 * fv P 1 + 284) ∧
      3 * toricTau (polar P) + 32 * ((typeENodes (polar P)).ncard : ℤ) ≤
        3 * (56 * fv (polar P) 2 - 15 * fv (polar P) 4 + 7 * fv P 1 - 2378) := by
  have hL := eighteen_flag_ledger_polar hP hfull hc h5 hm hred
  have hst := four_mul_finsum_toricG2_le_three_mul_add hP hfull hc h5
    (by have := hP.fv_one_eq_ncard_extremePoints; omega)
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
  rw [← chargeSum] at gQ
  have g0 := finsum_toricG2_nonneg' (polar_shore' hP hfull hc h5).1
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  have e1 := fv_polar' hP hfull hc h5 (j := 5) (k := 1) rfl
  have e4 := fv_polar' hP hfull hc h5 (j := 2) (k := 4) rfl
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  constructor <;> linarith

/-- (L), orientation `X = P`: the flag ledger on a reduced eighteen-vertex shore `P`. -/
theorem eighteen_flag_ledger {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18)
    (hred : IsReducedShore P) :
    10 * toricTau P - 6 * toricTau (polar P) - 4 * incidenceSurplus P +
        8 * ((typeENodes P).ncard : ℤ) ≤
      21 * excess P - 9 * excess (polar P) - 27 * fv P 5 + 198 := by
  have hiii := (source_excess_price hP hfull hc h5 hn hred).2.2
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gQ := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have gP := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at gQ gP
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  linarith

/-- (2), orientation `X = P`: the opposite stress price when `f₄(P) ≤ 18` and no facet of
`polar P` has type `D`, in excess form and face form. -/
theorem eighteen_face_price_two {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18)
    (hred : IsReducedShore P) (hm : fv P 5 ≤ 18)
    (hD : ∀ F : Face (polar P), F.rank = 5 →
      ¬ CombEquiv (F : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2)) :
    18 * toricTau P + 64 * ((typeENodes P).ncard : ℤ) ≤
        3 * (56 * excess P - 15 * excess (polar P) - 69 * fv P 5 + 336) ∧
      9 * toricTau P + 32 * ((typeENodes P).ncard : ℤ) ≤
        3 * (56 * fv P 2 - 15 * fv P 4 + 3 * fv P 5 - 2352) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q⟩ := polar_shore' hP hfull hc h5
  have e1 := fv_polar' hP hfull hc h5 (j := 5) (k := 1) rfl
  have e2 := fv_polar' hP hfull hc h5 (j := 4) (k := 2) rfl
  have hL := eighteen_flag_ledger hP hfull hc h5 hn hred
  have hst := four_mul_finsum_toricG2_le_three_mul hQ hfQ hcQ h5Q
    (by have := hQ.fv_one_eq_ncard_extremePoints; omega) hD
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gP := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at gP
  have g0 := finsum_toricG2_nonneg' hP
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  constructor <;> linarith

/-- (3), orientation `X = P`: the opposite stress price when `f₄(P) ≤ 20`, in excess form and face
form. -/
theorem eighteen_face_price_three {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18)
    (hred : IsReducedShore P) (hm : fv P 5 ≤ 20) :
    6 * toricTau P + 64 * ((typeENodes P).ncard : ℤ) ≤
        3 * (56 * excess P - 15 * excess (polar P) - 61 * fv P 5 + 284) ∧
      3 * toricTau P + 32 * ((typeENodes P).ncard : ℤ) ≤
        3 * (56 * fv P 2 - 15 * fv P 4 + 7 * fv P 5 - 2378) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q⟩ := polar_shore' hP hfull hc h5
  have e1 := fv_polar' hP hfull hc h5 (j := 5) (k := 1) rfl
  have e2 := fv_polar' hP hfull hc h5 (j := 4) (k := 2) rfl
  have hL := eighteen_flag_ledger hP hfull hc h5 hn hred
  have hst := four_mul_finsum_toricG2_le_three_mul_add hQ hfQ hcQ h5Q
    (by have := hQ.fv_one_eq_ncard_extremePoints; omega)
  have tQ := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  have tP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have gP := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at gP
  have g0 := finsum_toricG2_nonneg' hP
  obtain ⟨d1, d2, d3, d4⟩ := dict_polar hP hfull hc h5
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  constructor <;> linarith

end CentralAt

end KalaiD5
