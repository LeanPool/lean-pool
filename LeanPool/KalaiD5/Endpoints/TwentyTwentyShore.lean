/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.BoundTwentyTwenty
public import LeanPool.KalaiD5.Endpoints.RowFourteen

/-!
# The saturated `(20,20)` shore: ledger and integer core

A saturated shore is a full-dimensional polytope `X` centred at `0` in a five-dimensional space with
`f₀ = f₄ = 20` and `x(X) = x(X°) = 20`.

* `CentralAt.arith_twenty_twenty_shore`: the integer core, Steps 1-9 of twenty twenty shore, in
  shore-generic integer letters; each hypothesis is named after the node that supplies it.
* `CentralAt.twenty_twenty_shore_ledger`: on a saturated shore, `q = 0`, `s(X) = 243`, `f₁ = 60`,
  `k ≥ 0`, `V ≥ 0`, the slack and coupling identities, `S_X = 10`, `G_X = 2s + k - 4 = τ - k`,
  `r, s ≥ 2`, and `u ≤ 2` at every node.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of twenty twenty shore, Steps 1-9, on a saturated shore `X` with
`r ≤ s`: `r = U_X`, `s = U_{X°}`, `k = k(X)`, `V = V(X)`, `τ = τ(X)`, `τ' = τ(X°)`, `G = G_X`,
`Gp = G_+`, `Xp = X_+`, `d`, `A`, `j` the numbers of `D` nodes, `A` nodes and nodes with
`(v, u) = (4, 1)`, and `U1` the proposition "every node of `X` has `u ≤ 1`". Each hypothesis is
named after the node that supplies it. -/
theorem arith_twenty_twenty_shore {k V r s τ τ' G Gp Xp d A j : ℤ} {U1 : Prop}
    (sublevel_ledger_e : 0 ≤ k)
    (polygonDefect_nonneg : 0 ≤ V)
    (sublevel_ledger_g : 2 * r + 2 * s + V = 18)
    (sublevel_ledger_f : τ + τ' + V = 4 * k + 10)
    (finsum_pairLift_toricG2 : G = 2 * s + k - 4)
    (finsum_pairLift_toricG2_eq_toricTau_sub : G = τ - k)
    (pairCharge_gap : 2 ≤ r)
    (orientation : r ≤ s)
    (budget_stress : 2 * Gp ≤ r)
    (budget_excess : Xp ≤ 2 * r)
    (charged_moment : 3 * Xp ≤ 5 * r + 2 * s - 6 * Gp)
    (carrier_stress : G = d + Gp)
    (carrier_excess : A + d + Xp = 10)
    (product_square_payment : d * ((d - 1 + A + 1) / 2) ≤ V)
    (core_capacity : s ≤ 3 → U1)
    (unit_stress : U1 → Gp = 0)
    (unit_excess : U1 → s = r → Xp = r + j)
    (large_nodes : 0 < d → A + d + j ≤ 7)
    (E2_typeD : 0 < j → d ≤ 2)
    (stress_gap_zero : τ = 0 → V = 0)
    (stress_gap_two : τ = 2 → 14 ≤ V + τ + τ') : False := by
  -- `w = ceil((9 - Xp) / 2)`, read as `(d - 1 + A + 1) / 2 = (10 - Xp) / 2`
  have hw : (d - 1 + A + 1) / 2 = (10 - Xp) / 2 := by congr 1; omega
  rw [hw] at product_square_payment
  -- Step 1: `Gp ≤ 1`
  have hG1 : Gp ≤ 1 := by
    by_contra h
    have hd : 2 ≤ d := by omega
    have hw2 : 2 ≤ (10 - Xp) / 2 := by omega
    have := mul_le_mul hd hw2 (by norm_num) (by omega)
    omega
  -- Step 2: `s ≤ 3`
  have hs3 : s ≤ 3 := by
    by_contra h
    have hd : 3 ≤ d := by omega
    have hw5 : 5 - r ≤ (10 - Xp) / 2 := by omega
    have := mul_le_mul hd hw5 (by omega) (by omega)
    omega
  -- Step 3: every node is a unit, so `Gp = 0`
  have hU := core_capacity hs3
  have hGp := unit_stress hU
  -- Step 4: `s = r`
  have hsr : s = r := by
    by_contra h
    have hw3 : 3 ≤ (10 - Xp) / 2 := by omega
    have := mul_le_mul_of_nonneg_left hw3 (show 0 ≤ d by omega)
    have := stress_gap_two (by omega)
    omega
  -- Step 5: `Xp = r + j`
  have hXp := unit_excess hU hsr
  -- Step 6: `d > 0`
  have hd0 : 0 < d := by
    by_contra h
    have := stress_gap_zero (by omega)
    omega
  -- Step 7: `r = s = 3`
  have h7 := large_nodes hd0
  -- Step 8: `k ≥ 1`, so `d ≥ 3`
  have hk : 1 ≤ k := by
    by_contra h
    have := stress_gap_two (by omega)
    omega
  -- Step 9: `j = 0`, and `V ≥ 3 d ≥ 9`
  have hj : ¬ 0 < j := fun h ↦ by
    have := E2_typeD h
    omega
  have hw3 : 3 ≤ (10 - Xp) / 2 := by omega
  have := mul_le_mul_of_nonneg_left hw3 (show 0 ≤ d by omega)
  omega

/-- **Twenty twenty shore ledger**: on a saturated shore `X` (`f₀ = f₄ = 20`,
`x(X) = x(X°) = 20`), `q(X) = 0`, `s(X) = 243`, `f₁(X) = 60`, `k ≥ 0`, `V ≥ 0`, the slack and
coupling identities, `S_X = 10`, `G_X = 2 s + k - 4 = τ(X) - k`, `r, s ≥ 2`, and `u ≤ 2` at every
node of `X`. -/
theorem twenty_twenty_shore_ledger [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20)
    (hm : fv X 5 = 20) (hx : excess X = 20) (hy : excess (polar X) = 20) :
    deficit X = 0 ∧ faceCount X = 243 ∧ fv X 2 = 60 ∧ 0 ≤ incidenceSurplus X ∧
      0 ≤ polygonDefect X ∧
      2 * chargeSum X + 2 * chargeSum (polar X) + polygonDefect X = 18 ∧
      toricTau X + toricTau (polar X) + polygonDefect X = 4 * incidenceSurplus X + 10 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π = 10 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
        2 * chargeSum (polar X) + incidenceSurplus X - 4 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
        toricTau X - incidenceSurplus X ∧
      2 ≤ chargeSum X ∧ 2 ≤ chargeSum (polar X) ∧
      ∀ π : AntipodalPairs X 5, pairCharge π ≤ 2 := by
  have h0 := hc.core_zero hX hfull
  obtain ⟨hq, hxy, -, -, -, hk0, -, hT, hB⟩ := hc.sublevel_ledger hX hfull h5
  rw [hn, hm] at hxy hB
  have hq0 : deficit X = 0 := by omega
  have hV : 0 ≤ polygonDefect X :=
    hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
  have hpol : ∀ {j k : ℕ}, j + k = 6 → fv (polar X) k = fv X j := fun hjk ↦ by
    exact_mod_cast natCard_rank_polar hX h0 (by omega)
  -- `2 S_X = 2 f₃ - 5 f₄ = x(X°) = 20`
  have hS : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      excess (polar X) := by
    rw [hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5, excess,
      hpol (j := 4) (k := 2) (by norm_num), hpol (j := 5) (k := 1) (by norm_num)]
  -- `G_X = B_X - 3 S_X + 2 s` with `B_X = 26 + k`, and `G_X = τ(X) - k`
  have hG := hc.finsum_pairLift_toricG2 hX hfull h5
  have hBX := hc.finsum_pairLift_vertexSurplus_twenty hX hfull h5 hn hm
  change _ = _ - _ + 2 * chargeSum (polar X) at hG
  have hGτ := finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  -- `r, s ≥ 2` (zero charge twenty (b), core capacity (f))
  have hgap : 2 ≤ chargeSum X ∧ 2 ≤ chargeSum (polar X) := by
    rcases hc.pairCharge_gap hX hfull h5 with h | h
    · exact absurd h (not_chargeSum_eq_zero_of_twenty hX hfull hc h5 hn hm)
    · exact h
  -- `u ≤ 2` at every node (loss charge three, `λ ≥ 0`, `Lambda_X = 14 - k`)
  have hrs : chargeSum X + chargeSum (polar X) ≤ 9 := by omega
  have hLam := hc.finsum_pairLift_facetLoss_twenty hX hfull h5 hn hm
  have hloss : ∀ π : AntipodalPairs X 5, 0 ≤ pairLift facetLoss facetLoss_neg π := fun π ↦ by
    induction π using Quotient.inductionOn with
    | h G => exact hc.facetLoss_nonneg_of_twenty hX hfull h5 hn hm G.val G.property
  have hu : ∀ π : AntipodalPairs X 5, pairCharge π ≤ 2 := fun π ↦ by
    have h3 := pairCharge_le_three hX hfull hc h5 hrs π
    by_contra h
    have h15 := fifteen_le_pairLift_facetLoss_of_pairCharge_eq_three hX hfull hc h5 hrs
      hn.le π (by omega)
    have := hX.finite_face
    have : Finite (AntipodalPairs X 5) := Quotient.finite _
    have hle := single_le_finsum π (Set.toFinite _) hloss
    omega
  have hx' : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  refine ⟨hq0, by omega, by omega, hk0, hV, by omega, hT, by omega, by omega, hGτ, hgap.1,
    hgap.2, hu⟩

end CentralAt

end KalaiD5
