/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Endpoints.MixedSimplexPrism
public import LeanPool.KalaiD5.Endpoints.ZeroChargeTwenty
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs

/-!
# Nonzero total charge, and a charge-three node

If the two representative charge sums have `r + s ≤ 9`, every local charge is at most three, and a
charge-three facet necessarily has `z = 9` and loss at least fifteen.

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space, `Q = polar P`,
`r = chargeSum P`, `s = chargeSum (polar P)`.

* `CentralAt.not_chargeSum_eq_zero_of_twenty`: at `n = m = 20`, `r = s = 0` is impossible. By
  the zero-charge theorem (a) (`combEquiv_prism_of_chargeSum_eq_zero`) every facet of `P` and of
  `Q` would have type `A`, against the mixed simplex-prism theorem (a)
  (`PolytopeSet.not_forall_combEquiv_prism`), with core point `0`.
* The loss-charge-three bounds, for `r + s ≤ 9` and a node `σ` of `Q`:
  `pairCharge_polar_le_three`, `u(σ) ≤ 3`; `eq_of_pairCharge_polar_eq_three`, if `u(σ) = 3` then
  `r = 6`, `s = 3` and `z(σ) = 9`; `pairCharge_polar_eq_zero_of_pairCharge_eq_three`, and then
  `σ` is the only node of `Q` with positive charge;
  `fifteen_le_pairLift_facetLoss_polar_of_pairCharge_eq_three`, if moreover `m ≤ 20` then
  `λ(σ) ≥ 15`. The exchanged forms on the nodes `π` of `P` are `pairCharge_le_three`,
  `eq_of_pairCharge_eq_three`, `pairCharge_eq_zero_of_pairCharge_eq_three` and
  `fifteen_le_pairLift_facetLoss_of_pairCharge_eq_three` (with `n ≤ 20`).

Route (proof of the loss-charge-three bounds). `2 u(σ) ≤ r` (core capacity (f),
`CentralAt.two_mul_pairLift_charge_polar_le`) and `u(σ) ≤ s`, a sum of nonnegative node charges
(`charge_nonneg_of_finrank_eq_four`); so `3 u(σ) ≤ 9`. If `u(σ) = 3`, then `r = 6` and `s = 3`.
Each node has `0 ≤ z ≤ 3 u` (`flagDefect_nonneg`, `flagDefect_le_three_mul_charge`), and
`Σ_{Q/±} z = 2 r - s = 9 = 3 s` (`finsum_pairLift_flagDefect_polar`), so the nonnegative terms
`3 u - z` sum to `0` and `z(σ) = 3 u(σ) = 9`. For (b), a facet of `Q` has at most `m / 2 ≤ 10`
vertices (`CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`, `natCard_rank_polar`), and
`u + 2 z = 21`; apply the loss bound (d) (`fifteen_le_facetLoss`). The exchanged forms use
`two_mul_pairLift_charge_le` and `finsum_pairLift_flagDefect`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Node bounds and the charge-three arithmetic -/

section Node

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set F}

/-- At every node, `0 ≤ u`, `0 ≤ z` and `z ≤ 3 u`. -/
private theorem node_bounds (hX : PolytopeSet X) (σ : AntipodalPairs X 5) :
    0 ≤ pairCharge σ ∧ 0 ≤ pairLift flagDefect flagDefect_neg σ ∧
      pairLift flagDefect flagDefect_neg σ ≤ 3 * pairCharge σ := by
  induction σ using Quotient.inductionOn with
  | h G =>
    have hG : PolytopeSet (G.val : Set F) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    exact ⟨hG.charge_nonneg_of_finrank_eq_four h4, hG.flagDefect_nonneg h4,
      hG.flagDefect_le_three_mul_charge h4⟩

/-- **The charge-three arithmetic** (proof of loss charge three (a)) on one shore `X`: if
`2 u(σ) ≤ R` at every node, `Σ z = 2 R - Σ u` and `R + Σ u ≤ 9`, then `u(σ) ≤ 3`, and `u(σ) = 3`
forces `R = 6`, `Σ u = 3`, `z(σ) = 9` and `u(τ) = 0` at every other node `τ`. -/
private theorem charge_three_aux (hX : PolytopeSet X) (R : ℤ)
    (hcap : ∀ σ : AntipodalPairs X 5, 2 * pairCharge σ ≤ R)
    (hz : ∑ᶠ σ : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg σ =
      2 * R - ∑ᶠ σ : AntipodalPairs X 5, pairCharge σ)
    (hRS : R + ∑ᶠ σ : AntipodalPairs X 5, pairCharge σ ≤ 9) (σ : AntipodalPairs X 5) :
    pairCharge σ ≤ 3 ∧ (pairCharge σ = 3 →
      R = 6 ∧ ∑ᶠ σ : AntipodalPairs X 5, pairCharge σ = 3 ∧
        pairLift flagDefect flagDefect_neg σ = 9 ∧
          ∀ τ : AntipodalPairs X 5, τ ≠ σ → pairCharge τ = 0) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype] at hz hRS ⊢
  have hu : pairCharge σ ≤ ∑ τ : AntipodalPairs X 5, pairCharge τ :=
    Finset.single_le_sum (f := fun τ : AntipodalPairs X 5 ↦ pairCharge τ)
      (fun τ _ ↦ (node_bounds hX τ).1) (Finset.mem_univ σ)
  have h2 := hcap σ
  refine ⟨by omega, fun h3 ↦ ?_⟩
  have hR : R = 6 := by omega
  have hS : ∑ τ : AntipodalPairs X 5, pairCharge τ = 3 := by omega
  -- the nonnegative terms `3 u - z` sum to `3 Σ u - Σ z = 0`
  have hw : 3 * pairCharge σ - pairLift flagDefect flagDefect_neg σ ≤
      ∑ τ : AntipodalPairs X 5, (3 * pairCharge τ - pairLift flagDefect flagDefect_neg τ) :=
    Finset.single_le_sum (f := fun τ : AntipodalPairs X 5 ↦ 3 * pairCharge τ - pairLift
      flagDefect flagDefect_neg τ)
      (fun τ _ ↦ by have := (node_bounds hX τ).2.2; omega) (Finset.mem_univ σ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hw
  have := (node_bounds hX σ).2.2
  refine ⟨hR, hS, by omega, fun τ hτ ↦ ?_⟩
  -- `u(σ) + u(τ) ≤ Σ u = 3 = u(σ)` and `u(τ) ≥ 0`
  have h2 : pairCharge σ + pairCharge τ ≤ ∑ τ : AntipodalPairs X 5, pairCharge τ :=
    Finset.add_le_sum (f := fun τ : AntipodalPairs X 5 ↦ pairCharge τ)
      (fun τ _ ↦ (node_bounds hX τ).1) (Finset.mem_univ σ) (Finset.mem_univ τ) hτ.symm
  have := (node_bounds hX τ).1
  omega

end Node

namespace CentralAt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- The facets of a full-dimensional polytope centred at `0` in dimension five with at most twenty
vertices have at most ten vertices (the facet section lemma (ii)), so `v ≤ 5`. This is the `n ≤ 20`
form of the twenty-vertex preamble (a) (`CentralAt.vertexSurplus_le_five_of_twenty`, stated at
`n = m = 20`). -/
private theorem vertexSurplus_le_five_of_le_twenty (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 ≤ 20)
    (G : Face X) (hG : G.rank = 5) : vertexSurplus (G : Set E) ≤ 5 := by
  have hGne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]; omega
  have hvs : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hr := G.rank_eq_finrank_vectorSpan_add_one hGne
  have hGX : (G : Set E) ≠ X := fun h ↦ by
    rw [h, hvs] at hr
    omega
  have h2 := hc.two_mul_ncard_extremePoints_le_of_isFaceOf (F := (G : Set E)) hX G.isFaceOf hGX
  have hn' := hX.fv_one_eq_ncard_extremePoints
  unfold vertexSurplus
  omega

/-- The loss bound (d) at a node: a node of a shore whose facets have at most ten vertices, with
`u = 3` and `z = 9`, has `λ ≥ 15`. -/
private theorem fifteen_le_of_node (hX : PolytopeSet X)
    (hv : ∀ G : Face X, G.rank = 5 → vertexSurplus (G : Set E) ≤ 5) (σ : AntipodalPairs X 5)
    (h3 : pairCharge σ = 3) (h9 : pairLift flagDefect flagDefect_neg σ = 9) :
    15 ≤ pairLift facetLoss facetLoss_neg σ := by
  induction σ using Quotient.inductionOn with
  | h G =>
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    refine hG.fifteen_le_facetLoss h4 (hv G.val G.property) ?_
    change charge _ = 3 at h3
    change flagDefect _ = 9 at h9
    omega

variable [FiniteDimensional ℝ E] {P : Set E}

/-- **Zero charge at twenty (b)**: a full-dimensional polytope centred at `0` in a
five-dimensional space with twenty vertices and twenty facets does not have `r = s = 0`. Otherwise
every facet of `P` and of `Q = P°` has type `A` (`combEquiv_prism_of_chargeSum_eq_zero`, part (a)),
against the mixed simplex-prism theorem (a) (`PolytopeSet.not_forall_combEquiv_prism`). -/
theorem not_chargeSum_eq_zero_of_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    ¬ (chargeSum P = 0 ∧ chargeSum (polar P) = 0) := fun ⟨hr, hs⟩ ↦ by
  obtain ⟨hF, hG⟩ := hc.combEquiv_prism_of_chargeSum_eq_zero hP hfull h5 hn hm hr hs
  exact hP.not_forall_combEquiv_prism (hc.core_zero hP hfull) h5 hF hG

/-- The charge-three arithmetic on the shore `Q = P°`. -/
private theorem charge_three_polar (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (σ : AntipodalPairs (polar P) 5) :
    pairCharge σ ≤ 3 ∧ (pairCharge σ = 3 → chargeSum P = 6 ∧ chargeSum (polar P) = 3 ∧
      pairLift flagDefect flagDefect_neg σ = 9 ∧
        ∀ τ : AntipodalPairs (polar P) 5, τ ≠ σ → pairCharge τ = 0) :=
  charge_three_aux (hP.polytopeSet_polar (hc.core_zero hP hfull)) (chargeSum P)
    (fun τ ↦ hc.two_mul_pairLift_charge_polar_le hP hfull h5 τ)
    (hc.finsum_pairLift_flagDefect_polar hP hfull h5) hrs σ

/-- The charge-three arithmetic on the shore `P`. -/
private theorem charge_three (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (π : AntipodalPairs P 5) :
    pairCharge π ≤ 3 ∧ (pairCharge π = 3 → chargeSum (polar P) = 6 ∧ chargeSum P = 3 ∧
      pairLift flagDefect flagDefect_neg π = 9 ∧
        ∀ τ : AntipodalPairs P 5, τ ≠ π → pairCharge τ = 0) :=
  charge_three_aux hP (chargeSum (polar P)) (fun τ ↦ hc.two_mul_pairLift_charge_le hP hfull h5 τ)
    (hc.finsum_pairLift_flagDefect hP hfull h5) (by rw [add_comm]; exact hrs) π

/-- **Loss charge three (a), bound**: if `r + s ≤ 9`, every antipodal facet pair `σ` of
`Q = P°` has charge `u(σ) ≤ 3`, since `2 u(σ) ≤ r` (core capacity (f)) and `u(σ) ≤ s`. -/
theorem pairCharge_polar_le_three (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (σ : AntipodalPairs (polar P) 5) : pairCharge σ ≤ 3 :=
  (charge_three_polar hP hfull hc h5 hrs σ).1

/-- **Loss charge three (a), equality**: if `r + s ≤ 9` and a node `σ` of `Q = P°` has
`u(σ) = 3`, then `r = 6`, `s = 3` and `z(σ) = 9`. -/
theorem eq_of_pairCharge_polar_eq_three (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (σ : AntipodalPairs (polar P) 5) (h3 : pairCharge σ = 3) :
    chargeSum P = 6 ∧ chargeSum (polar P) = 3 ∧ pairLift flagDefect flagDefect_neg σ = 9 :=
  let h := (charge_three_polar hP hfull hc h5 hrs σ).2 h3
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Loss charge three (a), uniqueness**: if `r + s ≤ 9` and a node `σ` of `Q = P°` has
`u(σ) = 3`, then `σ` is the only node of `Q` with positive charge: `u(τ) = 0` for `τ ≠ σ`, since
`Σ_{Q/±} u = s = 3`. -/
theorem pairCharge_polar_eq_zero_of_pairCharge_eq_three (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (σ : AntipodalPairs (polar P) 5) (h3 : pairCharge σ = 3) (τ : AntipodalPairs (polar P) 5)
    (hτ : τ ≠ σ) : pairCharge τ = 0 :=
  ((charge_three_polar hP hfull hc h5 hrs σ).2 h3).2.2.2 τ hτ

/-- **Loss charge three (b)**: if `r + s ≤ 9` and `m ≤ 20`, a node `σ` of `Q = P°` with
`u(σ) = 3` has loss `λ(σ) ≥ 15`: the facets of `Q` have at most `m / 2 ≤ 10` vertices, and
`u + 2 z = 21` (loss bound (d)). -/
theorem fifteen_le_pairLift_facetLoss_polar_of_pairCharge_eq_three (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hrs : chargeSum P + chargeSum (polar P) ≤ 9) (hm : fv P 5 ≤ 20)
    (σ : AntipodalPairs (polar P) 5) (h3 : pairCharge σ = 3) :
    15 ≤ pairLift facetLoss facetLoss_neg σ := by
  have h0 := hc.core_zero hP hfull
  have hm' : fv (polar P) 1 ≤ 20 := by
    have : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    omega
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact fifteen_le_of_node (hP.polytopeSet_polar h0)
    (vertexSurplus_le_five_of_le_twenty (hP.polytopeSet_polar h0) hP.fullDim_polar
      (centralAt_polar hc) h5' hm') σ h3
    (eq_of_pairCharge_polar_eq_three hP hfull hc h5 hrs σ h3).2.2

/-- **Loss charge three (a), bound, exchanged form**: if `r + s ≤ 9`, every antipodal facet
pair `π` of `P` has charge `u(π) ≤ 3`, since `2 u(π) ≤ s` and `u(π) ≤ r`. -/
theorem pairCharge_le_three (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (π : AntipodalPairs P 5) : pairCharge π ≤ 3 :=
  (charge_three hP hfull hc h5 hrs π).1

/-- **Loss charge three (a), equality, exchanged form**: if `r + s ≤ 9` and a node `π` of `P`
has `u(π) = 3`, then `s = 6`, `r = 3` and `z(π) = 9`. -/
theorem eq_of_pairCharge_eq_three (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (π : AntipodalPairs P 5) (h3 : pairCharge π = 3) :
    chargeSum (polar P) = 6 ∧ chargeSum P = 3 ∧ pairLift flagDefect flagDefect_neg π = 9 :=
  let h := (charge_three hP hfull hc h5 hrs π).2 h3
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Loss charge three (a), uniqueness, exchanged form**: if `r + s ≤ 9` and a node `π` of
`P` has `u(π) = 3`, then `u(τ) = 0` at every other node `τ` of `P`. -/
theorem pairCharge_eq_zero_of_pairCharge_eq_three (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hrs : chargeSum P + chargeSum (polar P) ≤ 9)
    (π : AntipodalPairs P 5) (h3 : pairCharge π = 3) (τ : AntipodalPairs P 5) (hτ : τ ≠ π) :
    pairCharge τ = 0 :=
  ((charge_three hP hfull hc h5 hrs π).2 h3).2.2.2 τ hτ

/-- **Loss charge three (b), exchanged form**: if `r + s ≤ 9` and `n ≤ 20`, a node `π` of
`P` with `u(π) = 3` has loss `λ(π) ≥ 15`. -/
theorem fifteen_le_pairLift_facetLoss_of_pairCharge_eq_three (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hrs : chargeSum P + chargeSum (polar P) ≤ 9) (hn : fv P 1 ≤ 20)
    (π : AntipodalPairs P 5) (h3 : pairCharge π = 3) :
    15 ≤ pairLift facetLoss facetLoss_neg π :=
  fifteen_le_of_node hP (vertexSurplus_le_five_of_le_twenty hP hfull hc h5 hn) π h3
    (eq_of_pairCharge_eq_three hP hfull hc h5 hrs π h3).2.2

end CentralAt

end KalaiD5
