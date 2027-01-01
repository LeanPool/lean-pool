/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.LocalGeometry.ResourcePrice
public import LeanPool.KalaiD5.LocalGeometry.TenVertexStressPrice

/-!
# Shore sums of the local prices

For a full-dimensional polytope `X` centred at `0` in a five-dimensional real space, `B_X`, `S_X`,
`G_X` are the sums over the antipodal facet pairs of `pairLift φ` with `φ` the vertex surplus, the
facet surplus and `g₂^tor`, and `U_X = chargeSum X`. All quantities are in `ℤ`.

* `CentralAt.four_mul_finsum_toricG2_le_three_mul` (a): `4 G_X ≤ 3 U_X` if `f₀(X) ≤ 18` and no
  facet has type `Δ₂ × Δ₂` (`PolytopeSet.four_mul_toricG2_le_of_nine`).
* `CentralAt.chargeSum_add_finsum_vertexSurplus_le_three_mul` (b): `U_X + B_X ≤ 3 S_X` if
  `f₀(X) ≤ 18`, no facet has type `Δ₂ × Δ₂` and every facet has `u ≤ 8`
  (`PolytopeSet.resource_price_of_nine`).
* `CentralAt.four_mul_finsum_toricG2_le_three_mul_add` (c): `4 G_X ≤ 3 U_X + B_X` if `f₀(X) ≤ 20`
  (`PolytopeSet.four_mul_toricG2_le_of_ten`).

Each is proved facet by facet and summed over the nodes, one facet per node. A facet `F` has
`dim F = 4` and `2 f₀(F) ≤ f₀(X)` (`polytopeSet_facet`, `two_mul_ncard_facet_le`), so the vertex
surplus `v(F) = f₀(F) - 5` is at most `4` in (a), (b) and at most `5` in (c); no vertex bound on
`F` is assumed.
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

/-- A `ℤ`-linear combination of two node sums is the node sum of the combination. -/
private theorem finsum_add_mul {X : Set E} (hX : PolytopeSet X) (φ ψ : AntipodalPairs X 5 → ℤ)
    (a b : ℤ) : ∑ᶠ π, (a * φ π + b * ψ π) = a * ∑ᶠ π, φ π + b * ∑ᶠ π, ψ π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.mul_sum]

/-- **Shore local prices (a)**: on a full-dimensional polytope `X` centred at
`0` in a five-dimensional space with at most `18` vertices and no facet of type `Δ₂ × Δ₂`,
`4 G_X ≤ 3 U_X`. Every facet has at most `9` vertices, so `4 g ≤ 3 u + 4 δ`
(`PolytopeSet.four_mul_toricG2_le_of_nine`), and `δ = 0` as the facet is not of type `D`
(`PolytopeSet.vertexSurplus_eq_four_and_charge_eq_zero_iff`). -/
theorem four_mul_finsum_toricG2_le_three_mul {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    4 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤ 3 * chargeSum X := by
  have h := finsum_le_of_forall hX
    (fun π ↦ 4 * pairLift toricG2 toricG2_neg π + 0 * pairCharge π)
    (fun π ↦ 3 * pairCharge π + 0 * pairCharge π) fun π ↦ by
      induction π using Quotient.inductionOn with
      | h G =>
        obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
        have h2 := two_mul_ncard_facet_le hX hfull hc h5 G
        have hv : vertexSurplus (G.val : Set E) ≤ 4 := by unfold vertexSurplus; omega
        have := hG.four_mul_toricG2_le_of_nine h4 hv
        have hnD : ¬ (vertexSurplus (G.val : Set E) = 4 ∧ charge (G.val : Set E) = 0) := fun h ↦
          hD G.val G.property ((hG.vertexSurplus_eq_four_and_charge_eq_zero_iff h4).1 h)
        simp only [hnD, ↓reduceIte] at this
        change 4 * toricG2 _ + 0 * charge _ ≤ 3 * charge _ + 0 * charge _
        omega
  rw [finsum_add_mul hX, finsum_add_mul hX] at h
  simp only [zero_mul, add_zero] at h
  exact h

/-- **Shore local prices (b)**: on a full-dimensional polytope `X` centred at
`0` in a five-dimensional space with at most `18` vertices, no facet of type `Δ₂ × Δ₂` and
`u ≤ 8` on every facet, `U_X + B_X ≤ 3 S_X`. At a facet, `g ≤ z`
(`PolytopeSet.resource_price_of_nine`; its two exceptions are type `D` and `u = 9`, both
excluded), and `g = v - 3e + z + u` (`PolytopeSet.toricG2_eq_of_finrank_eq_four`). -/
theorem chargeSum_add_finsum_vertexSurplus_le_three_mul {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    (hu8 : ∀ F : Face X, F.rank = 5 → charge (F : Set E) ≤ 8) :
    chargeSum X + ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      3 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π := by
  have h := finsum_le_of_forall hX
    (fun π ↦ 1 * pairCharge π + 1 * pairLift vertexSurplus vertexSurplus_neg π)
    (fun π ↦ 3 * pairLift facetSurplus facetSurplus_neg π + 0 * pairCharge π) fun π ↦ by
      induction π using Quotient.inductionOn with
      | h G =>
        obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
        have h2 := two_mul_ncard_facet_le hX hfull hc h5 G
        have hv : vertexSurplus (G.val : Set E) ≤ 4 := by unfold vertexSurplus; omega
        have hid := hG.toricG2_eq_of_finrank_eq_four h4
        have h8 := hu8 G.val G.property
        change 1 * charge _ + 1 * vertexSurplus _ ≤ 3 * facetSurplus _ + 0 * charge _
        rcases hG.resource_price_of_nine h4 hv with h | h | h
        · omega
        · exact absurd h.2.2.2.2.2 (hD G.val G.property)
        · omega
  rw [finsum_add_mul hX, finsum_add_mul hX] at h
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

/-- **Shore local prices (c)**: on a full-dimensional polytope `X` centred at
`0` in a five-dimensional space with at most `20` vertices, `4 G_X ≤ 3 U_X + B_X`. Every facet has
at most `10` vertices, so `4 g ≤ 3 u + v` (`PolytopeSet.four_mul_toricG2_le_of_ten`). -/
theorem four_mul_finsum_toricG2_le_three_mul_add {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) :
    4 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      3 * chargeSum X + ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π := by
  have h := finsum_le_of_forall hX
    (fun π ↦ 4 * pairLift toricG2 toricG2_neg π + 0 * pairCharge π)
    (fun π ↦ 3 * pairCharge π + 1 * pairLift vertexSurplus vertexSurplus_neg π) fun π ↦ by
      induction π using Quotient.inductionOn with
      | h G =>
        obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
        have h2 := two_mul_ncard_facet_le hX hfull hc h5 G
        have hv : vertexSurplus (G.val : Set E) ≤ 5 := by unfold vertexSurplus; omega
        have := hG.four_mul_toricG2_le_of_ten h4 hv
        change 4 * toricG2 _ + 0 * charge _ ≤ 3 * charge _ + 1 * vertexSurplus _
        omega
  rw [finsum_add_mul hX, finsum_add_mul hX] at h
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

end CentralAt

end KalaiD5
