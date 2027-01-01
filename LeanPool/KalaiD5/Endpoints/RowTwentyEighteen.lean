/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Endpoints.ChargedNodeSums
public import LeanPool.KalaiD5.Endpoints.EighteenFacePrices
public import LeanPool.KalaiD5.Endpoints.IndependentSources
public import LeanPool.KalaiD5.Endpoints.ReducedShore
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SourceCapacity
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenPrices

/-!
# The strict rows `(20, 18)` and `(18, 20)`

This file discharges the conjuncts `StrictRow 20 18` and `StrictRow 18 20` of `StrictContracts`,
restricted to `q ≥ 1`. The proof is a chain of twelve integer steps (T1)-(T12).

* `arith_twenty_eighteen` (private): the integer core (T1)-(T12) in shore-generic letters, `X`
  the eighteen-vertex shore and `X'` the twenty-vertex shore, `N = 38`. Each hypothesis is named
  after the node that supplies it; the proof is a sequence of `omega` steps (a single `omega`
  call is not reliable here).
* `strictRow_twenty_eighteen`: the row `(20, 18)`, the core with `X = polar P`.
* `strictRow_eighteen_twenty`: the row `(18, 20)`, the core with `X = P`.

`Residual P` is used only through `ResidualSide.noFullPyramid` of the eighteen-vertex shore, for
the incidence–stress price (T8): the field `dual` for `X = polar P`, the field `primal` for `X = P`.
`polar (polar P)` is never identified with `P`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- `G_X ≥ 0`: the sum of `g₂^tor` over the antipodal facet pairs of a polytope is nonnegative
(`PolytopeSet.toricG2_nonneg` on each four-dimensional facet). -/
private theorem finsum_toricG2_nonneg_row {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π :=
  finsum_nonneg fun π ↦ Quotient.inductionOn π fun G ↦ by
    obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
    exact hG.toricG2_nonneg (by rw [h4]; norm_num)

variable [FiniteDimensional ℝ E]

/-- The polar setup: `polar P` is a full-dimensional polytope centred at `0` in a five-dimensional
space, and rank duality gives its vertex, ridge and facet numbers. -/
private theorem polar_shore_row {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 ∧
      fv (polar P) 5 = fv P 1 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, hP.fullDim_polar, centralAt_polar hc,
    by rw [Subspace.dual_finrank_eq, h5], ?_, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)

/-- The polygon defect `V` is nonnegative (cnt V). -/
private theorem polygonDefect_nonneg_row {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 0 ≤ polygonDefect P := by
  rw [polygonDefect_eq_finsum]
  exact hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)

/-- The integer core of row twenty eighteen, steps (T1)–(T12), in shore-generic letters:
`X` is the eighteen-vertex shore, `X'` the twenty-vertex shore, `N = 38`; `ξ = x(X)`,
`ξ' = x(X')`, `U = U_X`, `U' = U_X'`, `τ = τ(X)`, `τ' = τ(X')`, `B, S, G` the node sums of `X`,
`A = A_X`, `nE = n_E(X)`, `t = t_X`, `f1 = f₁(X)`, `sf = s(P)`. Each hypothesis is named after
the node that supplies it. -/
private theorem arith_twenty_eighteen {ξ ξ' q sf k f04 V U U' τ τ' B S G A nE t f1 : ℤ}
    (branch_239 : sf ≤ 239)
    (sublevel_ledger_a : 4 * q = 243 - sf)
    (sublevel_ledger_b : ξ + ξ' = 240 - 5 * 38 - 4 * q)
    (sublevel_ledger_c : (ξ - 18) % 4 = 0 ∧ (ξ' - 20) % 4 = 0)
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 38 + 8)
    (sublevel_ledger_f : τ + τ' + V = 4 * k + 10)
    (sublevel_ledger_g : 2 * U + 2 * U' + V + 6 * q = 378 - 9 * 38)
    (polygonDefect_nonneg : 0 ≤ V) (finsum_pairCharge_nonneg : 0 ≤ U ∧ 0 ≤ U')
    (two_mul_finsum_pairLift_vertexSurplus : 2 * B = f04 - 5 * 20)
    (two_mul_finsum_pairLift_facetSurplus : 2 * S = ξ')
    (finsum_pairLift_toricG2 : G = B - 3 * S + 2 * U')
    (finsum_pairLift_toricG2_eq_toricTau_sub : G = τ - k)
    (toricG2_nonneg : 0 ≤ G)
    (le_four_mul_chargeSum : 3 * ξ - 4 * 38 + 98 - 2 * k ≤ 4 * U)
    (resource_sum : 2 * U + 2 * k + 82 - 38 ≤ 3 * ξ')
    (eighteen_face_price_three : 6 * τ + 64 * nE ≤ 3 * (56 * ξ - 15 * ξ' - 61 * 20 + 284))
    (typeENodes_nonneg : 0 ≤ nE)
    (edges : 2 * f1 = ξ + 5 * 18)
    (incidence_stress_price : f1 ≤ 62 → B + G - 2 * U ≤ 3 * A)
    (source_excess_budget : 6 * A + nE ≤ 3 * (ξ + ξ' - 38 + 12) - 2 * U - 5 * U')
    (fourteen_le_coupling_sum : τ = 2 → 14 ≤ V + τ + τ')
    (toricTau_eq_ten : τ = 0 → V = 0)
    (natCard_eq_two_mul_natCard_antipodalPairs : 2 * t = 20) (sourcePairs_nonneg : 0 ≤ A)
    (natCard_sourcePairs_le_two : t ≤ 10 → V < 12 → A ≤ 2)
    (source_capacity : t ≤ 10 → 0 < A → A ≤ t - 5)
    (source_matching_payment : V < 16 → 6 * A + nE ≤ V + 2 * U - U') : False := by
  obtain ⟨hk0, hk⟩ := sublevel_ledger_e
  obtain ⟨hx4, hy4⟩ := sublevel_ledger_c
  obtain ⟨hU0, hU'0⟩ := finsum_pairCharge_nonneg
  -- (T1)
  have hq : 1 ≤ q := by omega
  have hB : B = k + 22 := by omega
  have ht : t = 10 := by omega
  -- (T3)
  have h16 : 16 ≤ ξ' := by omega
  -- (T4)
  have hcut : 213 * ξ' ≤ 5592 - 672 * q := by omega
  -- (T5), (T6), (T7)
  have h20 : ξ' = 20 ∧ q = 1 := by omega
  have hUk : U ≤ 8 - k := by omega
  have hGop : 12 ≤ 2 * U + k := by omega
  have hV : V = 30 - 2 * U' - 2 * U := by omega
  have hG : G = 2 * U' + k - 8 := by omega
  -- (T8)
  have h3A : 14 + 2 * U' + 2 * k - 2 * U ≤ 3 * A := by
    have := incidence_stress_price (by omega)
    omega
  have h3 : 3 * U' + 2 * k ≤ 16 := by omega
  -- (T9)
  have hU'4 : U' ≤ 4 := by
    by_contra h
    have := fourteen_le_coupling_sum (by omega)
    omega
  -- (T10)
  have hU'3 : U' ≤ 3 := by
    by_contra h
    rcases (show k = 0 ∨ 1 ≤ k by omega) with hk' | hk'
    · have := toricTau_eq_ten (by omega)
      omega
    · have := natCard_sourcePairs_le_two (by omega) (by omega)
      omega
  -- (T11)
  have hA : 0 < A := by omega
  -- (T12)
  have hcap := source_capacity (by omega) hA
  have hlast : U' = 3 ∧ k = 2 ∧ 5 ≤ U ∧ U ≤ 6 := by omega
  have := source_matching_payment (by omega)
  omega

end CentralAt

/-- **Row twenty eighteen, the row `(20, 18)`**: no residual centred five-polytope with
`s(P) ≤ 239` has twenty vertices and eighteen facets. The integer core with `X = polar P`. -/
theorem strictRow_twenty_eighteen : StrictRow 20 18 := by
  intro F _ _ _ P hP hfull hc h5 hR hs hn hm
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, hT, hslack⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, -, e5⟩ := CentralAt.polar_shore_row hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hred := CentralAt.isReducedShore_of_faceCount_le hQ hfQ hcQ h5Q h18
    (by rw [faceCount_polar_eq hP (hc.core_zero hP hfull)]; exact hs)
  have hd : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [← direction_affineSpan, hfQ, AffineSubspace.direction_top, finrank_top, h5Q]
  have ht := hcQ.natCard_eq_two_mul_natCard_antipodalPairs hQ (k := 5) (by norm_num) hd.ge
  have ht' : fv (polar P) 5 = 2 * (Nat.card (AntipodalPairs (polar P) 5) : ℤ) := by
    change ((Nat.card {K : Face (polar P) // K.rank = 5} : ℕ) : ℤ) = _
    exact_mod_cast ht
  have hVQ := CentralAt.polygonDefect_polar hP hfull hc h5
  have hAc : Nat.card {π : AntipodalPairs (polar P) 5 // IsSourcePair π} =
      {π : AntipodalPairs (polar P) 5 | IsSourcePair π}.ncard :=
    Nat.card_coe_set_eq {π : AntipodalPairs (polar P) 5 | IsSourcePair π}
  have hB : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 1 := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π =
      excess P := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  have hG := hc.finsum_pairLift_toricG2_polar hP hfull h5
  rw [← chargeSum] at hG
  obtain ⟨hr0, hs0⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  exact CentralAt.arith_twenty_eighteen (ξ := excess (polar P)) (ξ' := excess P)
    (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P) (f04 := flag04 P)
    (V := polygonDefect P) (U := chargeSum (polar P)) (U' := chargeSum P)
    (τ := toricTau (polar P)) (τ' := toricTau P)
    (B := ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π)
    (S := ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π)
    (G := ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π)
    (A := ({π : AntipodalPairs (polar P) 5 | IsSourcePair π}.ncard : ℤ))
    (nE := ((typeENodes (polar P)).ncard : ℤ))
    (t := (Nat.card (AntipodalPairs (polar P) 5) : ℤ)) (f1 := fv (polar P) 2)
    (branch_239 := by exact_mod_cast hs)
    (sublevel_ledger_a := hq)
    (sublevel_ledger_b := by omega)
    (sublevel_ledger_c := ⟨by omega, by omega⟩)
    (sublevel_ledger_e := ⟨hk0, by omega⟩)
    (sublevel_ledger_f := by omega)
    (sublevel_ledger_g := by omega)
    (polygonDefect_nonneg := CentralAt.polygonDefect_nonneg_row hP hfull hc h5)
    (finsum_pairCharge_nonneg := ⟨hs0, hr0⟩)
    (two_mul_finsum_pairLift_vertexSurplus := by omega)
    (two_mul_finsum_pairLift_facetSurplus := hS)
    (finsum_pairLift_toricG2 := hG)
    (finsum_pairLift_toricG2_eq_toricTau_sub :=
      CentralAt.finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5)
    (toricG2_nonneg := CentralAt.finsum_toricG2_nonneg_row hQ)
    (le_four_mul_chargeSum := by
      have := CentralAt.le_four_mul_chargeSum_polar_of_fv_five_eq hP hfull hc h5 hm
      omega)
    (resource_sum := by
      have := CentralAt.resource_sum_polar hP hfull hc h5 (by omega) (by omega) hm
      omega)
    (eighteen_face_price_three := by
      have := (CentralAt.eighteen_face_price_three_polar hP hfull hc h5 hm hred (by omega)).1
      omega)
    (typeENodes_nonneg := Nat.cast_nonneg _)
    (edges := by omega)
    (incidence_stress_price := fun h62 ↦ CentralAt.incidence_stress_price hQ hfQ hcQ h5Q h18
      h62 hred fun G hG R a ↦ hR.dual.noFullPyramid h5Q G hG R a)
    (source_excess_budget := by
      have := CentralAt.source_excess_budget_polar hP hfull hc h5 hm
      omega)
    (fourteen_le_coupling_sum := fun h ↦ by
      have := hc.fourteen_le_coupling_sum_of_toricTau_polar_eq_two hP hfull h5 h
      rw [← polygonDefect_eq_finsum] at this
      omega)
    (toricTau_eq_ten := fun h ↦ by
      have := (hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hP hfull h5 h).2
      rwa [← polygonDefect_eq_finsum] at this)
    (natCard_eq_two_mul_natCard_antipodalPairs := by omega)
    (sourcePairs_nonneg := Nat.cast_nonneg _)
    (natCard_sourcePairs_le_two := fun ht10 hV ↦ by
      have := CentralAt.natCard_sourcePairs_le_two hQ hfQ hcQ h5Q h18 (by omega)
        (by rw [hVQ]; exact hV)
      omega)
    (source_capacity := fun ht10 hA ↦ by
      obtain ⟨π, hπ⟩ := Set.nonempty_of_ncard_ne_zero
        (s := {π : AntipodalPairs (polar P) 5 | IsSourcePair π}) (by omega)
      have := CentralAt.source_capacity hQ hfQ hcQ h5Q h18 (by omega) ⟨π, hπ⟩
      omega)
    (source_matching_payment := fun hV ↦
      CentralAt.source_matching_payment_polar hP hfull hc h5 hm _ (fun _ h ↦ h) hV)

/-- **Row twenty eighteen, the row `(18, 20)`**: no residual centred five-polytope with
`s(P) ≤ 239` has eighteen vertices and twenty facets. The integer core with `X = P`. -/
theorem strictRow_eighteen_twenty : StrictRow 18 20 := by
  intro F _ _ _ P hP hfull hc h5 hR hs hn hm
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, hT, hslack⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨-, -, -, -, e1, e2, -⟩ := CentralAt.polar_shore_row hP hfull hc h5
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hred := CentralAt.isReducedShore_of_faceCount_le hP hfull hc h5 h18 hs
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have ht := hc.natCard_eq_two_mul_natCard_antipodalPairs hP (k := 5) (by norm_num) hd.ge
  have ht' : fv P 5 = 2 * (Nat.card (AntipodalPairs P 5) : ℤ) := by
    change ((Nat.card {K : Face P // K.rank = 5} : ℕ) : ℤ) = _
    exact_mod_cast ht
  have hAc : Nat.card {π : AntipodalPairs P 5 // IsSourcePair π} =
      {π : AntipodalPairs P 5 | IsSourcePair π}.ncard :=
    Nat.card_coe_set_eq {π : AntipodalPairs P 5 | IsSourcePair π}
  have hB : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 5 := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hS : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
      2 * fv P 4 - 5 * fv P 5 := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have hG := hc.finsum_pairLift_toricG2 hP hfull h5
  rw [← chargeSum] at hG
  obtain ⟨hr0, hs0⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hx : excess P = 2 * fv P 2 - 5 * fv P 1 := rfl
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  exact CentralAt.arith_twenty_eighteen (ξ := excess P) (ξ' := excess (polar P))
    (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P) (f04 := flag04 P)
    (V := polygonDefect P) (U := chargeSum P) (U' := chargeSum (polar P))
    (τ := toricTau P) (τ' := toricTau (polar P))
    (B := ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π)
    (S := ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π)
    (G := ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π)
    (A := ({π : AntipodalPairs P 5 | IsSourcePair π}.ncard : ℤ))
    (nE := ((typeENodes P).ncard : ℤ))
    (t := (Nat.card (AntipodalPairs P 5) : ℤ)) (f1 := fv P 2)
    (branch_239 := by exact_mod_cast hs)
    (sublevel_ledger_a := hq)
    (sublevel_ledger_b := by omega)
    (sublevel_ledger_c := ⟨by omega, by omega⟩)
    (sublevel_ledger_e := ⟨hk0, by omega⟩)
    (sublevel_ledger_f := by omega)
    (sublevel_ledger_g := by omega)
    (polygonDefect_nonneg := CentralAt.polygonDefect_nonneg_row hP hfull hc h5)
    (finsum_pairCharge_nonneg := ⟨hr0, hs0⟩)
    (two_mul_finsum_pairLift_vertexSurplus := by omega)
    (two_mul_finsum_pairLift_facetSurplus := by omega)
    (finsum_pairLift_toricG2 := hG)
    (finsum_pairLift_toricG2_eq_toricTau_sub :=
      CentralAt.finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5)
    (toricG2_nonneg := CentralAt.finsum_toricG2_nonneg_row hP)
    (le_four_mul_chargeSum := by
      have := CentralAt.le_four_mul_chargeSum_of_fv_one_eq hP hfull hc h5 hn
      omega)
    (resource_sum := by
      have := CentralAt.resource_sum hP hfull hc h5 (by omega) (by omega) hn
      omega)
    (eighteen_face_price_three := by
      have := (CentralAt.eighteen_face_price_three hP hfull hc h5 hn hred (by omega)).1
      omega)
    (typeENodes_nonneg := Nat.cast_nonneg _)
    (edges := by omega)
    (incidence_stress_price := fun h62 ↦ CentralAt.incidence_stress_price hP hfull hc h5 h18
      h62 hred fun G hG R a ↦ hR.primal.noFullPyramid h5 G hG R a)
    (source_excess_budget := by
      have := CentralAt.source_excess_budget hP hfull hc h5 hn
      omega)
    (fourteen_le_coupling_sum := fun h ↦ by
      have := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hP hfull h5 h
      rw [← polygonDefect_eq_finsum] at this
      omega)
    (toricTau_eq_ten := fun h ↦ by
      have := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hP hfull h5 h).2
      rwa [← polygonDefect_eq_finsum] at this)
    (natCard_eq_two_mul_natCard_antipodalPairs := by omega)
    (sourcePairs_nonneg := Nat.cast_nonneg _)
    (natCard_sourcePairs_le_two := fun ht10 hV ↦ by
      have := CentralAt.natCard_sourcePairs_le_two hP hfull hc h5 h18 (by omega) hV
      omega)
    (source_capacity := fun ht10 hA ↦ by
      obtain ⟨π, hπ⟩ := Set.nonempty_of_ncard_ne_zero
        (s := {π : AntipodalPairs P 5 | IsSourcePair π}) (by omega)
      have := CentralAt.source_capacity hP hfull hc h5 h18 (by omega) ⟨π, hπ⟩
      omega)
    (source_matching_payment := fun hV ↦
      CentralAt.source_matching_payment hP hfull hc h5 hn _ (fun _ h ↦ h) hV)

end KalaiD5
