/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.PolarScalarCut
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.SixteenGap

/-!
# The rows `(16, 20)` and `(20, 16)`

For a full-dimensional polytope `X` centred at `0` in a five-dimensional space, with `n = f₄(X)`,
`x = x(X)`, `k = incidenceSurplus X`, `q = deficit X`, `G_X` and `G_Y` the `g₂^tor` pair sums over
`X` and over `Y = X°`:

* `CentralAt.nine_mul_excess_add_le_of_ncard_eq_sixteen` (a): if `f₀(X) = 16`,
  `24 n + 9 x + 2 k + 2 G_Y + 4 G_X + 24 q ≤ 824`, from `CentralAt.polar_scalar_cut` and clause (b)
  of `CentralAt.sublevel_ledger` (`x + y = 240 - 5 (16 + n) - 4 q`).
* `CentralAt.fv_five_lt_twenty_of_ncard_eq_sixteen` (b): if moreover `s(X) ≤ 239`, then `n < 20`.
  Here `q ≥ 1`, `k, G_X, G_Y ≥ 0` and `x ≥ 36` (`thirty_six_le_excess_of_faceCount_le`), so
  `24 n ≤ 824 - 324 - 24`.
* `strictRow_sixteen_twenty`, `strictRow_twenty_sixteen`: `StrictRow 16 20` and `StrictRow 20 16`;
  the second applies (b) to `X = polar P`.

The hypothesis `Residual P` of `StrictRow` is introduced and not used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable {X : Set E}

/-- **Sixteen large (a)**: for a full-dimensional polytope `X` centred at `0`
in a five-dimensional space with sixteen vertices, in `ℤ`,
`24 f₄(X) + 9 x(X) + 2 k + 2 G_Y + 4 G_X + 24 q ≤ 824`. Only the vertex count is assumed. -/
theorem nine_mul_excess_add_le_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) :
    24 * fv X 5 + 9 * excess X + 2 * incidenceSurplus X +
        2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift toricG2 toricG2_neg π +
        4 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π + 24 * deficit X ≤ 824 := by
  have hcut := polar_scalar_cut hX hfull hc h5 h16
  have hsum := (hc.sublevel_ledger hX hfull h5).2.1
  have h1 := hX.fv_one_eq_ncard_extremePoints
  rw [h16] at h1
  push_cast at h1
  linarith

/-- **Sixteen large (b)** (C 5160-5164, strict branch): for a full-dimensional polytope `X`
centred at `0` in a five-dimensional space with sixteen vertices and `s(X) ≤ 239`, `f₄(X) < 20`.
The branch inequality gives `q ≥ 1`; with `k, G_X, G_Y ≥ 0` and `x(X) ≥ 36`
(`thirty_six_le_excess_of_faceCount_le`), part (a) gives `24 f₄ ≤ 476`. -/
theorem fv_five_lt_twenty_of_ncard_eq_sixteen [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) : fv X 5 < 20 := by
  have ha := nine_mul_excess_add_le_of_ncard_eq_sixteen hX hfull hc h5 h16
  obtain ⟨hq, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hX hfull h5
  have h36 := hc.thirty_six_le_excess_of_faceCount_le hX hfull h5 h16 h239
  have hGX := hX.finsum_pairLift_toricG2_nonneg
  have hQ := hX.polytopeSet_polar (hc.core_zero hX hfull)
  have hGY := hQ.finsum_pairLift_toricG2_nonneg
  omega

end CentralAt

/-- **The row `(16, 20)`** (row sixteen twenty): `StrictRow 16 20`. By
`CentralAt.fv_five_lt_twenty_of_ncard_eq_sixteen` at `P`, `f₄(P) < 20`. The hypothesis `Residual P`
is not used. -/
theorem strictRow_sixteen_twenty : StrictRow 16 20 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have h2 := hP.fv_one_eq_ncard_extremePoints
    omega
  have := hc.fv_five_lt_twenty_of_ncard_eq_sixteen hP hfull h5 h16 h239
  omega

/-- **The row `(20, 16)`** (row sixteen twenty): `StrictRow 20 16`. By
`CentralAt.fv_five_lt_twenty_of_ncard_eq_sixteen` at the polar `Q = polar P`, a full-dimensional
polytope centred at `0` in `Dual ℝ F`, with `f₀(Q) = f₄(P) = 16`, `f₄(Q) = f₀(P) = 20` and
`s(Q) = s(P)`. The hypothesis `Residual P` is not used. -/
theorem strictRow_twenty_sixteen : StrictRow 20 16 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h0 : (extremePoints ℝ (polar P)).ncard = 16 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    have h2 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)
    omega
  have h4 : fv (polar P) 5 = 20 := by
    have h2 : fv (polar P) 5 = fv P 1 := by
      exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 1) (k := 5) (by omega)
    omega
  have := (centralAt_polar hc).fv_five_lt_twenty_of_ncard_eq_sixteen hQ hP.fullDim_polar h5' h0
    (by rw [faceCount_polar hP hfull hc]; exact h239)
  omega

end KalaiD5
