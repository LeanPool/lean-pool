/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.LocalGeometry.ResourcePrice

/-!
# The summed eight-vertex cap and the polar scalar cut

The scalar inequality follows from the cut `2s = G_P - V_P + 3y/2`, with the local resource price
(b).

For a full-dimensional polytope `X` centred at `0` in a five-dimensional real space, `B_X`, `S_X`,
`G_X` are the sums over the antipodal facet pairs of `pairLift φ` with `φ` the vertex surplus, the
facet surplus and `g₂^tor`, `G_Y` is the `g₂^tor` sum over the polar `Y = X°`, and `U_X =
chargeSum X`.
All quantities are in `ℤ`.

* `CentralAt.chargeSum_add_finsum_vertexSurplus_add_finsum_toricG2_le_three_mul` (a):
  `U_X + B_X + G_X ≤ 3 S_X` if `f₀(X) ≤ 16`. A facet has at most `8` vertices
  (`two_mul_ncard_facet_le`), so `v ≤ 3` and the eight-vertex cap
  `PolytopeSet.two_mul_toricG2_le_flagDefect_of_eight` applies.
* `CentralAt.polar_scalar_cut` (b): if `f₀(X) = 16`,
  `136 - 6 f₄(X) + 2 k + 2 G_Y + 4 G_X ≤ 6 x(Y) - 3 x(X)` with `k = incidenceSurplus X`, from (a)
  and
  the four clauses of `CentralAt.flag_ledger_of_ncard_eq_sixteen`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- A node-wise inequality between two functions on the antipodal facet pairs of a polytope
sums to the inequality of the sums. -/
private theorem finsum_le_of_forall {X : Set E} (hX : PolytopeSet X)
    (φ ψ : AntipodalPairs X 5 → ℤ) (h : ∀ π, φ π ≤ ψ π) : ∑ᶠ π, φ π ≤ ∑ᶠ π, ψ π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun π _ ↦ h π

/-- A `ℤ`-linear combination of node sums is the node sum of the combination. -/
private theorem finsum_add_add_mul {X : Set E} (hX : PolytopeSet X)
    (φ ψ χ : AntipodalPairs X 5 → ℤ) (a b c : ℤ) :
    ∑ᶠ π, (a * φ π + b * ψ π + c * χ π) = a * ∑ᶠ π, φ π + b * ∑ᶠ π, ψ π + c * ∑ᶠ π, χ π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Polar scalar (a), summed eight-vertex cap**: on a full-dimensional
polytope `X` centred at `0` in a five-dimensional space with at most sixteen vertices,
`U_X + B_X + G_X ≤ 3 S_X`. Every facet has at most `8` vertices, so `v ≤ 3` and
`2 g ≤ z` (`PolytopeSet.two_mul_toricG2_le_flagDefect_of_eight`); with `g ≥ 0` and
`g = v - 3e + z + u` (`PolytopeSet.toricG2_eq_of_finrank_eq_four`) this gives `u + v + g ≤ 3 e`. -/
theorem chargeSum_add_finsum_vertexSurplus_add_finsum_toricG2_le_three_mul [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard ≤ 16) :
    chargeSum X + ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      3 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π := by
  have h := finsum_le_of_forall hX
    (fun π ↦ 1 * pairCharge π + 1 * pairLift vertexSurplus vertexSurplus_neg π +
      1 * pairLift toricG2 toricG2_neg π)
    (fun π ↦ 3 * pairLift facetSurplus facetSurplus_neg π + 0 * pairCharge π +
      0 * pairCharge π) fun π ↦ by
      induction π using Quotient.inductionOn with
      | h G =>
        obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
        have h2 := two_mul_ncard_facet_le hX hfull hc h5 G
        have hv : vertexSurplus (G.1 : Set E) ≤ 3 := by unfold vertexSurplus; omega
        have hid := hG.toricG2_eq_of_finrank_eq_four h4
        have hg0 := hG.toricG2_nonneg (by omega)
        have hcap := hG.two_mul_toricG2_le_flagDefect_of_eight h4 hv
        change 1 * charge _ + 1 * vertexSurplus _ + 1 * toricG2 _ ≤
          3 * facetSurplus _ + 0 * charge _ + 0 * charge _
        omega
  rw [finsum_add_add_mul hX, finsum_add_add_mul hX] at h
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

/-- **Polar scalar (b), the polar scalar cut**: for a full-dimensional
polytope `X` centred at `0` in a five-dimensional space with sixteen vertices, in `ℤ`,
`136 - 6 f₄(X) + 2 k + 2 G_Y + 4 G_X ≤ 6 x(Y) - 3 x(X)` with `k = incidenceSurplus X`.
It combines part (a) with clauses (a)-(d) of `CentralAt.flag_ledger_of_ncard_eq_sixteen`. -/
theorem polar_scalar_cut [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) :
    136 - 6 * fv X 5 + 2 * incidenceSurplus X +
        2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift toricG2 toricG2_neg π +
        4 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      6 * excess (polar X) - 3 * excess X := by
  have ha := chargeSum_add_finsum_vertexSurplus_add_finsum_toricG2_le_three_mul hX hfull hc h5
    h16.le
  obtain ⟨hBX, hBY, hSX, hU⟩ := flag_ledger_of_ncard_eq_sixteen hX hfull hc h5 h16
  linarith

end CentralAt

end KalaiD5
