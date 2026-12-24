/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Endpoints.SixteenSlack

/-!
# The rows `(16, 22)` and `(22, 16)`

Notation as in `Assembly.lean`: `n = fv P 1`, `m = fv P 5`, `N = n + m`, `x = excess P`,
`y = excess (polar P)`. In both rows `N = 38`, so `x + y ≤ 46` by `CentralAt.sublevel_ledger`
(a), (b)
(as `q ≥ 1`).

* `strictRow_twentyTwo_sixteen : StrictRow 22 16`: `CentralAt.excess_bounds_of_facets_eq_sixteen`
  gives `2x ≥ 56 - 22`, and `CentralAt.thirty_two_le_excess_of_faceCount_le` at the polar `Q =
  polar P`
  (a full-dimensional polytope centred at `0` in `Dual ℝ E`, with `f₀(Q) = f₄(P) = 16` and
  `s(Q) = s(P)`) gives `y ≥ 32`; so `x + y ≥ 17 + 32 = 49 > 46`.
* `strictRow_sixteen_twentyTwo : StrictRow 16 22`: `CentralAt.excess_bounds_of_vertices_eq_sixteen`
  gives `2y ≥ 56 - 22`, and `CentralAt.thirty_two_le_excess_of_faceCount_le` at `P` gives `x ≥ 32`.

The hypothesis `Residual P` is introduced and not used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **The row `(22, 16)`** (row sixteen twentytwo): `StrictRow 22 16`. With `N = 38`,
`x + y ≤ 46` (`CentralAt.sublevel_ledger`, as `q ≥ 1`), while `2x ≥ 34`
(`CentralAt.excess_bounds_of_facets_eq_sixteen`) and `y ≥ 32`
(`CentralAt.thirty_two_le_excess_of_faceCount_le` at `polar P`). The hypothesis `Residual P` is not
used. -/
theorem strictRow_twentyTwo_sixteen : StrictRow 22 16 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨h1, -⟩ := hc.excess_bounds_of_facets_eq_sixteen hP hfull h5 h239 hm
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h16 : (extremePoints ℝ (polar P)).ncard = 16 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    have h2 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)
    omega
  have h32 := (centralAt_polar hc).thirty_two_le_excess_of_faceCount_le hQ hP.fullDim_polar h5'
    h16 (by rw [faceCount_polar hP hfull hc]; exact h239)
  omega

/-- **The row `(16, 22)`** (row sixteen twentytwo): `StrictRow 16 22`. With `N = 38`,
`x + y ≤ 46` (`CentralAt.sublevel_ledger`, as `q ≥ 1`), while `2y ≥ 34`
(`CentralAt.excess_bounds_of_vertices_eq_sixteen`) and `x ≥ 32`
(`CentralAt.thirty_two_le_excess_of_faceCount_le` at `P`). The hypothesis `Residual P` is not
used. -/
theorem strictRow_sixteen_twentyTwo : StrictRow 16 22 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨h1, -⟩ := hc.excess_bounds_of_vertices_eq_sixteen hP hfull h5 h239 hn
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have h2 := hP.fv_one_eq_ncard_extremePoints
    omega
  have h32 := hc.thirty_two_le_excess_of_faceCount_le hP hfull h5 h16 h239
  omega

end KalaiD5
