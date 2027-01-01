/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The flag ledger at sixteen vertices

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with `f₀(X) = 16`,
`n = f₄(X)` and `k = incidenceSurplus X`. Write `B_X`, `S_X`, `G_X` for the sums over the antipodal
facet pairs of `X` of `pairLift φ` with `φ` the vertex surplus, the facet surplus and `g₂^tor`, and
`B_Y`, `G_Y` for the same sums over the polar `Y = X°`. All quantities are in `ℤ`.

* `CentralAt.flag_ledger_of_ncard_eq_sixteen`: `2 B_X = 56 - n + 2 k`, `B_Y = 2 n - 12 + k`,
  `2 S_X = x(Y)` and `4 U_X = 2 G_Y - 2 B_Y + 3 x(X)`, with `U_X = chargeSum X`.
  The proof combines clause (e) of `CentralAt.sublevel_ledger` with the pair sums
  (loc facet sums (d)) and the face numbers of the polar (`natCard_rank_polar`).
* `PolytopeSet.finsum_pairLift_toricG2_nonneg`: `G_X ≥ 0` for any polytope, since `g₂^tor ≥ 0` on
  every facet (`PolytopeSet.toricG2_nonneg`). No dimension hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **`G_X ≥ 0`**: the pair sum of `g₂^tor` over the antipodal facet pairs of a polytope is
nonnegative, because `g₂^tor ≥ 0` on every facet (`PolytopeSet.toricG2_nonneg`). -/
theorem finsum_pairLift_toricG2_nonneg {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π :=
  finsum_nonneg fun π ↦ Quotient.inductionOn π fun G ↦ by
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    exact (G.val.isFaceOf.polytopeSet hX).toricG2_nonneg
      (by change 3 ≤ finrank ℝ (vectorSpan ℝ (G.val : Set E)); omega)

end PolytopeSet

namespace CentralAt

variable {X : Set E}

/-- **The flag ledger at sixteen vertices** (sixteen flag ledger): for a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with sixteen vertices,
`n = f₄(X)` and `k = incidenceSurplus X`, in `ℤ`:
`2 B_X = 56 - n + 2 k`, `B_Y = 2 n - 12 + k`, `2 S_X = x(Y)` and `4 U_X = 2 G_Y - 2 B_Y + 3 x(X)`,
where `B`, `S`, `G` are the pair sums of the vertex surplus, the facet surplus and `g₂^tor` over the
antipodal facet pairs of `X` and of its polar `Y`, and `U_X = chargeSum X`. -/
theorem flag_ledger_of_ncard_eq_sixteen [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) :
    2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
        56 - fv X 5 + 2 * incidenceSurplus X ∧
      ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift vertexSurplus vertexSurplus_neg π =
        2 * fv X 5 - 12 + incidenceSurplus X ∧
      2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
        excess (polar X) ∧
      4 * chargeSum X =
        2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift toricG2 toricG2_neg π -
          2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift vertexSurplus vertexSurplus_neg π +
          3 * excess X := by
  have hBX := hc.two_mul_finsum_pairLift_vertexSurplus hX hfull h5
  have hBY := hc.two_mul_finsum_pairLift_vertexSurplus_polar hX hfull h5
  have hSX := hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5
  have hSY := hc.two_mul_finsum_pairLift_facetSurplus_polar hX hfull h5
  have hGY := hc.finsum_pairLift_toricG2_polar hX hfull h5
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hc.sublevel_ledger hX hfull h5
  have h0 := hc.core_zero hX hfull
  have h42 : fv (polar X) 2 = fv X 4 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 4) (k := 2) (by omega)
  have h51 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have h1 : fv X 1 = 16 := by rw [hX.fv_one_eq_ncard_extremePoints, h16]; rfl
  change _ = _ - _ + 2 * chargeSum X at hGY
  simp only [excess, fv, flag04, incidenceSurplus, chargeSum] at hBX hBY hSX hSY hGY he h42 h51 h1 ⊢
  rw [h42, h51]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end CentralAt

end KalaiD5
