/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.EighteenFacePrices
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger

/-!
# The two coupled eighteen-vertex potentials and larger opposite shores

Notation: `P` is a full-dimensional polytope
centred at `0` in a five-dimensional space, `Q = polar P`, `N = fv P 1 + fv P 5`,
`E = excess P + excess (polar P)`, `k = incidenceSurplus P`, `r = chargeSum P`,
`s = chargeSum (polar P)`, and `n_E(X) = (typeENodes X).ncard`. All quantities are in `ℤ`.

* `CentralAt.coupled_eighteen_potential_polar` (`m = 18`, `Q` reduced): `75 x ≥ 3E + 1914 - 36 n +
30 k + 8 n_E(Q)` and
  `15 E ≥ 10 N + 230 + 10 k + 5 r + 10 (2 r - s) + 9 n_E(Q) ≥ 10 N + 230`. The two linear identities
  `75 x - 3E - 1914 + 36 n - 30 k - 8 n_E = 48 h + 4 D' + 20 (2r - s) + 18 G_P` and
  `2 (15E - 10N - 230 - 10k - 5r - 10 (2r - s) - 9 n_E) = 8 π + 12 h + 5 D'` hold with
  `h = 2 S_Q + A_Q - B_Q`, `D' = 4V + 4s - 2r - 12 A_Q - 2 n_E` and
  `π = 6 A_Q - n_E - 3 S_Q - B_Q + 5 s`; `h, D', π, 2r - s, G_P ≥ 0` are proved lemmas.
* `CentralAt.coupled_eighteen_potential` (`n = 18`, `P` reduced): the same with `P` and `Q`
  exchanged.
* `CentralAt.fv_one_lt_of_fv_five_eq_eighteen`, `CentralAt.fv_five_lt_of_fv_one_eq_eighteen`
  (larger opposite shores (a), (b)): at most `243` faces and one shore with `18` vertices force the
  other to have fewer than `22`. Reducedness is derived from `isReducedShore_of_excess_lt`.

The role of `r` and `s` matches the eighteen-vertex ledger: `r = chargeSum P`, `s = chargeSum (polar
P)`,
and for the shore `Q` the nonnegative moment is `2r - s` (`chargeSum_polar_le_two_mul`).
`polar (polar P)` is never identified with `P`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- Rank duality: `f_k(polar P) = f_j(P)` for `j + k = 6`. -/
private theorem fv_polar'' {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {j k : ℕ} (hjk : j + k = 6) :
    fv (polar P) k = fv P j := by
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := j) (k := k) (by omega)

/-- The polar `Q = P°` is a full-dimensional polytope centred at `0` in the five-dimensional space
`Module.Dual ℝ E`, with `f₀(Q) = fv P 5`. -/
private theorem polar_setup' {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧
      ((extremePoints ℝ (polar P)).ncard : ℤ) = fv P 5 := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  refine ⟨hQ, hP.fullDim_polar, centralAt_polar hc, by rw [Subspace.dual_finrank_eq, h5], ?_⟩
  rw [← hQ.fv_one_eq_ncard_extremePoints]
  exact fv_polar'' hP hfull hc h5 (by omega)

omit [FiniteDimensional ℝ E] in
/-- The excess of a full-dimensional five-polytope is nonnegative:
`5 f₀ ≤ 2 f₁` (`PolytopeSet.finrank_mul_ncard_le_two_mul_natCard`). -/
private theorem excess_nonneg' {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) : 0 ≤ excess X := by
  have h := hX.finrank_mul_ncard_le_two_mul_natCard
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h
  have h1 := hX.fv_one_eq_ncard_extremePoints
  simp only [excess, fv] at h1 ⊢
  omega

/-- **Coupled eighteen-vertex potential**, shore `Q = P°`: if `m = f₀(Q) = 18` and `Q`
is reduced, then, with no face-count hypothesis,
`75 x ≥ 3E + 1914 - 36 n + 30 k + 8 n_E(Q)` and
`15 E ≥ 10 N + 230 + 10 k + 5 r + 10 (2 r - s) + 9 n_E(Q) ≥ 10 N + 230`.
The identities `75 x - 3E - 1914 + 36 n - 30 k - 8 n_E = 48 h + 4 D' + 20 (2r - s) + 18 G_P` and
`2 (15E - 10N - 230 - 10k - 5r - 10 (2r - s) - 9 n_E) = 8 π + 12 h + 5 D'` are linear
consequences of the ledger (`sublevel_ledger`, `two_mul_polygonDefect_eq`, the pair sums of
`PairSums`); `h ≥ 0` is `finsum_vertexSurplus_le_two_mul_add` (a reduced `Q` has no facet of type
`D`), `D' ≥ 0` is `source_incidence_budget_polar` with all source pairs, `π ≥ 0` is
`palette_sum_le`, `2r - s ≥ 0` is `chargeSum_polar_le_two_mul` and `G_P ≥ 0` is
`finsum_pairLift_toricG2_nonneg`. -/
theorem coupled_eighteen_potential_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (hred : IsReducedShore (polar P)) :
    3 * (excess P + excess (polar P)) + 1914 - 36 * fv P 1 + 30 * incidenceSurplus P +
        8 * ((typeENodes (polar P)).ncard : ℤ) ≤ 75 * excess P ∧
      10 * (fv P 1 + fv P 5) + 230 + 10 * incidenceSurplus P + 5 * chargeSum P +
          10 * (2 * chargeSum P - chargeSum (polar P)) + 9 * ((typeENodes (polar P)).ncard : ℤ) ≤
        15 * (excess P + excess (polar P)) ∧
      10 * (fv P 1 + fv P 5) + 230 ≤ 15 * (excess P + excess (polar P)) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, h18Q⟩ := polar_setup' hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by omega
  have hh := finsum_vertexSurplus_le_two_mul_add hQ hfQ hcQ h5Q h18.le fun F hF ↦ (hred F hF).1
  have hpal := palette_sum_le hQ hfQ hcQ h5Q h18.le hred
  have hD := source_incidence_budget_polar hP hfull hc h5 hm {π | IsSourcePair π} fun _ h ↦ h
  have hnE : (0 : ℤ) ≤ (typeENodes (polar P)).ncard := Nat.cast_nonneg _
  have hZ := chargeSum_polar_le_two_mul hP hfull hc h5
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  obtain ⟨-, -, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hr0, -⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hg := hc.finsum_pairLift_toricG2 hP hfull h5
  have hg0 := hP.finsum_pairLift_toricG2_nonneg
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  have hBP := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hSP := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have e1 := fv_polar'' hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar'' hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS hBP hSP hm hD hZ hV hr0 hpal e1 e2 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Coupled eighteen-vertex potential**, shore `P`: if `n = f₀(P) = 18` and `P` is reduced, then,
with no face-count hypothesis,
`75 y ≥ 3E + 1914 - 36 m + 30 k + 8 n_E(P)` and
`15 E ≥ 10 N + 230 + 10 k + 5 s + 10 (2 s - r) + 9 n_E(P) ≥ 10 N + 230`. This is
`coupled_eighteen_potential_polar` with `P` and `Q` exchanged: the same two identities with
`h = 2 S_P + A_P - B_P` (`finsum_vertexSurplus_le_two_mul_add` on `P`), `D' = 4V + 4r - 2s - 12 A_P`
(`source_incidence_budget`), `π = 6 A_P - n_E - 3 S_P - B_P + 5 r` (`palette_sum_le` on `P`),
`2s - r ≥ 0` (`chargeSum_le_two_mul_polar`) and `G_Q ≥ 0`
(`finsum_pairLift_toricG2_nonneg` on `polar P`). -/
theorem coupled_eighteen_potential {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18)
    (hred : IsReducedShore P) :
    3 * (excess P + excess (polar P)) + 1914 - 36 * fv P 5 + 30 * incidenceSurplus P +
        8 * ((typeENodes P).ncard : ℤ) ≤ 75 * excess (polar P) ∧
      10 * (fv P 1 + fv P 5) + 230 + 10 * incidenceSurplus P + 5 * chargeSum (polar P) +
          10 * (2 * chargeSum (polar P) - chargeSum P) + 9 * ((typeENodes P).ncard : ℤ) ≤
        15 * (excess P + excess (polar P)) ∧
      10 * (fv P 1 + fv P 5) + 230 ≤ 15 * (excess P + excess (polar P)) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, -⟩ := polar_setup' hP hfull hc h5
  have h18 : (extremePoints ℝ P).ncard ≤ 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hh := finsum_vertexSurplus_le_two_mul_add hP hfull hc h5 h18 fun F hF ↦ (hred F hF).1
  have hpal := palette_sum_le hP hfull hc h5 h18 hred
  have hD := source_incidence_budget hP hfull hc h5 hn {π | IsSourcePair π} fun _ h ↦ h
  have hnE : (0 : ℤ) ≤ (typeENodes P).ncard := Nat.cast_nonneg _
  have hZ := chargeSum_le_two_mul_polar hP hfull hc h5
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  obtain ⟨-, -, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨-, hs0⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hg := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have hg0 := hQ.finsum_pairLift_toricG2_nonneg
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  have hBP := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hSP := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have e1 := fv_polar'' hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar'' hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS hBP hSP hn hD hZ hV hs0 hpal e1 e2 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Larger opposite shores -/

/-- **Larger opposite shores (a)**: if `s(P) ≤ 243` and `m = 18`, then `n < 22`.
Suppose `n ≥ 22`, so `N ≥ 40`. Then `4q = 243 - s(P) ≥ 0` and `E = 240 - 5N - 4q ≤ 40`
(`CentralAt.sublevel_ledger`); as `x ≥ 0`, `y = E - x ≤ 40 < 42`, so `Q` is reduced
(`isReducedShore_of_excess_lt`), and `coupled_eighteen_potential_polar` gives
`10 N + 230 ≤ 15 E`, hence `85 N + 60 q ≤ 3370 < 3400`, a contradiction. Reducedness is derived,
not assumed; only `q ≥ 0` is used. -/
theorem fv_one_lt_of_fv_five_eq_eighteen {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hm : fv P 5 = 18) : fv P 1 < 22 := by
  by_contra hn
  obtain ⟨hq, hE, -, -, -, -, -, -, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hQ, hfQ, hcQ, h5Q, h18Q⟩ := polar_setup' hP hfull hc h5
  have hx := excess_nonneg' hP hfull h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by omega
  have hred : IsReducedShore (polar P) := by
    refine isReducedShore_of_excess_lt hQ hfQ hcQ h5Q h18 ?_
    omega
  have h := (coupled_eighteen_potential_polar hP hfull hc h5 hm hred).2.2
  omega

/-- **Larger opposite shores (b)**: if `s(P) ≤ 243` and `n = 18`, then `m < 22`.
The same with the shores exchanged: `N ≥ 40`, `E ≤ 40`, `x = E - y ≤ 40 < 42` since `y ≥ 0`
(`excess_nonneg'` for `polar P`), so `P` is reduced (`isReducedShore_of_excess_lt`), and the case
`n = 18` of `coupled_eighteen_potential` gives `10 N + 230 ≤ 15 E`, the same contradiction. -/
theorem fv_five_lt_of_fv_one_eq_eighteen {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hn : fv P 1 = 18) : fv P 5 < 22 := by
  by_contra hm
  obtain ⟨hq, hE, -, -, -, -, -, -, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hQ, hfQ, hcQ, h5Q, -⟩ := polar_setup' hP hfull hc h5
  have hy := excess_nonneg' hQ hfQ h5Q
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hred : IsReducedShore P := by
    refine isReducedShore_of_excess_lt hP hfull hc h5 h18 ?_
    omega
  have h := (coupled_eighteen_potential hP hfull hc h5 hn hred).2.2
  omega

end CentralAt

end KalaiD5
