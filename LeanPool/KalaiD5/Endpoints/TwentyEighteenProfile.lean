/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EighteenFacePrices
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.PolarShore
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.TwentyEighteenPrices

/-!
# The `q = 0` profile of the rows `(20, 18)` and `(18, 20)`

* `CentralAt.arith_excess_eq_of_twenty_eighteen`: the integer core, one `omega` chain.
* `CentralAt.excess_eq_of_twenty_eighteen`: `s(P) = 243`, `f₀(P) = 20`, `f₄(P) = 18` give
  `x(P) = 24` and `x(Q) = 26`.
* `CentralAt.excess_eq_of_eighteen_twenty`: `s(P) = 243`, `f₀(P) = 18`, `f₄(P) = 20` give
  `x(P) = 26` and `x(Q) = 24`.

The polar shore facts come from `CentralAt.polar_shore_facts`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of twenty eighteen profile: steps (T1)-(T5) of
row twenty eighteen read at `s(P) = 243`. `X` is the eighteen-vertex shore and `X'` the
twenty-vertex shore, `ξ = x(X)`, `ξ' = x(X')`, `U = U_X`, `τ = τ(X)`, `G = G_X`, `nE = n_E(X)`,
`sf = s(P)`. Each hypothesis is named after the node that supplies it. -/
theorem arith_excess_eq_of_twenty_eighteen {ξ ξ' q sf k f04 U τ G nE : ℤ}
    (branch_243 : sf = 243)
    (sublevel_ledger_a : 4 * q = 243 - sf)
    (sublevel_ledger_b : ξ + ξ' = 240 - 5 * 38 - 4 * q)
    (sublevel_ledger_c : (ξ - 18) % 4 = 0 ∧ (ξ' - 20) % 4 = 0)
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 38 + 8)
    (le_four_mul_chargeSum : 3 * ξ - 4 * 38 + 98 - 2 * k ≤ 4 * U)
    (resource_sum : 2 * U + 2 * k + 82 - 38 ≤ 3 * ξ')
    (finsum_pairLift_toricG2_eq_toricTau_sub : G = τ - k)
    (finsum_pairLift_toricG2_nonneg : 0 ≤ G)
    (typeENodes_nonneg : 0 ≤ nE)
    (eighteen_face_price_three :
      ξ < 42 → 6 * τ + 64 * nE ≤ 3 * (56 * ξ - 15 * ξ' - 61 * 20 + 284)) :
    q = 0 ∧ ξ' = 24 ∧ ξ = 26 := by
  obtain ⟨hk0, -⟩ := sublevel_ledger_e
  obtain ⟨-, hy4⟩ := sublevel_ledger_c
  -- (T1) at `s(P) = 243`: `q = 0`, `ξ + ξ' = 50`
  have hq : q = 0 := by omega
  subst hq
  -- (T3) with `G_{X'} ≥ 0`: `9 ξ' ≥ 184 + 2k`, so `ξ' ≥ 21` and `ξ ≤ 29 < 42`
  have h21 : 21 ≤ ξ' := by omega
  -- (T2), (T4): `X` is reduced, and the face price gives `71 ξ' ≤ 1864`
  have h26 : ξ' ≤ 26 := by
    have := eighteen_face_price_three (by omega)
    omega
  -- (T5): the congruence leaves `ξ' = 24`
  omega

/-- **Twenty eighteen profile**, the row `(20, 18)`: `s(P) = 243`, `f₀(P) = 20` and
`f₄(P) = 18` give `x(P) = 24` and `x(Q) = 26`. -/
theorem excess_eq_of_twenty_eighteen [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P = 243)
    (hn : fv P 1 = 20) (hm : fv P 5 = 18) : excess P = 24 ∧ excess (polar P) = 26 := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, -, -⟩ := polar_shore_facts hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, -, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨-, h1, h2⟩ := arith_excess_eq_of_twenty_eighteen (ξ := excess (polar P))
    (ξ' := excess P) (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P)
    (f04 := flag04 P) (U := chargeSum (polar P)) (τ := toricTau (polar P))
    (G := ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π)
    (nE := ((typeENodes (polar P)).ncard : ℤ))
    (by exact_mod_cast h243) hq (by omega) ⟨by omega, by omega⟩ ⟨hk0, by omega⟩
    (by have := le_four_mul_chargeSum_polar_of_fv_five_eq hP hfull hc h5 hm; omega)
    (by have := resource_sum_polar hP hfull hc h5 (by omega) (by omega) hm; omega)
    (finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5)
    hQ.finsum_pairLift_toricG2_nonneg (Nat.cast_nonneg _)
    (fun h42 ↦ by
      have := (eighteen_face_price_three_polar hP hfull hc h5 hm
        (isReducedShore_of_excess_lt hQ hfQ hcQ h5Q h18 h42) (by omega)).1
      omega)
  exact ⟨h1, h2⟩

/-- **Twenty eighteen profile**, the row `(18, 20)`: `s(P) = 243`, `f₀(P) = 18` and
`f₄(P) = 20` give `x(P) = 26` and `x(Q) = 24`. -/
theorem excess_eq_of_eighteen_twenty [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P = 243)
    (hn : fv P 1 = 18) (hm : fv P 5 = 20) : excess P = 26 ∧ excess (polar P) = 24 := by
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨hq, hE, hx4, hy4, -, hk0, hk, -, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨-, h1, h2⟩ := arith_excess_eq_of_twenty_eighteen (ξ := excess P)
    (ξ' := excess (polar P)) (q := deficit P) (sf := (faceCount P : ℤ)) (k := incidenceSurplus P)
    (f04 := flag04 P) (U := chargeSum P) (τ := toricTau P)
    (G := ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π)
    (nE := ((typeENodes P).ncard : ℤ))
    (by exact_mod_cast h243) hq (by omega) ⟨by omega, by omega⟩ ⟨hk0, by omega⟩
    (by have := le_four_mul_chargeSum_of_fv_one_eq hP hfull hc h5 hn; omega)
    (by have := resource_sum hP hfull hc h5 (by omega) (by omega) hn; omega)
    (finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5)
    hP.finsum_pairLift_toricG2_nonneg (Nat.cast_nonneg _)
    (fun h42 ↦ by
      have := (eighteen_face_price_three hP hfull hc h5 hn
        (isReducedShore_of_excess_lt hP hfull hc h5 h18 h42) (by omega)).1
      omega)
  exact ⟨h2, h1⟩

end CentralAt

end KalaiD5
