/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Endpoints.RidgeSquarePrice
public import LeanPool.KalaiD5.Endpoints.SixteenSlackSecond
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyNodes
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyProfile
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs

/-!
# The stress cases `b = 0` and `b = 2` of the saturated `(16, 20)` shore

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space, with sixteen
vertices, twenty facets, `x(X) = 36`, `x(X°) = 24`, and no full facet of type `Δ₃ × Δ₁` or a pyramid
(the hypotheses (S)). Write `k = incidenceSurplus X`, `τ = toricTau X`, `Y = X°`,
and, at a node `π = {F, -F}` (an antipodal pair of facets), `v, u, e, g, κ` for the vertex surplus,
charge, facet surplus, `g₂^tor` and square cost of `F`. Let `p = 10` be the number of nodes,
`B = Σ v = 18 + k`, `S = Σ e = 12`, `U_X = Σ u`, `G_X = Σ g = τ - k`, `σ` the number of nodes with
`v = 0`, `H` the number of high nodes (`u ≥ 2`) and `K` the sum of `κ` over the high nodes.

`CentralAt.toricTau_eq_two_of_sixteen_twenty`: `τ = 2`, `k ≥ 1` and `H ≤ 2`.

The node clauses of `CentralAt.sixteen_twenty_facet` (sixteen twenty nodes (c)) give four
integer inequalities at every node (`node_arith`); the case split of the node trichotomy
and its integer steps are done there once. Summed over the nodes they read:

1. `U_X + B - 2 S - 2 G_X ≤ p` if `u ≤ 4` at every node (`sum_charge_add_le`);
2. `2 B + 3 σ ≤ S + 3 p` (`two_mul_sum_vertexSurplus_add_le`), the node-wise sum of
   `h ≥ 2σ + k - 2`, `h ≤ H` and `h + H ≤ 2 + σ` (`h` counts the full nodes);
3. `p + H + G_X ≤ S + σ` (`natCard_add_natCard_add_le`), the node-wise form of
   `Σ_high (e - 1) = 2 + σ` with `e ≥ g + 2` at high nodes;
4. `G_X ≤ 2 H` if `u ≤ 5` at every node (`finsum_toricG2_le_two_mul`).

* Step 1, `τ ≠ 0`: then `k = 0`, `τ(Y) = 10` (cnt stress gap (c)), `U_X = 18` and `U_Y = 9`;
  concentration `2 u ≤ U_Y` gives `u ≤ 4`, and (1) reads `36 - 24 ≤ 10`.
* Step 2, `k ≥ 1` and `3 σ + 2 k ≤ 6`: at `k = 0`, `τ ∈ {2, 4}` and `τ + τ(Y) + V = 10`;
  cnt stress gap (c), (d) and the polar scalar cut exclude every case. Then (2).
* Step 3, `τ ≠ 4`: then `σ = 0` (`τ + σ ≤ x - 32`), `G_X = 4 - k`, `1 ≤ k ≤ 3`, and `U_Y ≤ 10`
  gives `u ≤ 5`; (3) and (4) give `4 - k ≤ 2 H ≤ 2 k - 4`, so `k = 3`, `H = 1`, `G_X = 1`, and (3)
  is tight. `B = 21 > 2 p` gives a node with `v = 3`, a full facet. Tightness of (3) at a full facet
  gives `g ≥ e - 2 ≥ 1`, so `κ ≥ 3 g ≥ 3` (`squareCost_pos_of_eq`): this discharges `hκ` of
  `CentralAt.ridge_square_price`, whose part (iii) gives `3 σ + K ≥ S - p + G_X + 1 = 4`, against
  the square budget `3 k + 3 σ + K ≤ 12`, that is `3 σ + K ≤ 3`.
* Step 4: `τ = 2`, and (3) gives `H ≤ σ + k ≤ 2` by Step 2.

All arithmetic is in `ℤ`. No hypothesis supplies `τ`, `k`, `σ`, a node count or the conclusion.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Integer facts -/

/-- A subtype count of a finite type as a sum of indicators, in `ℤ`. -/
private theorem natCard_subtype_eq_sum {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : (Nat.card {a // p a} : ℤ) = ∑ a, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]

/-- **The node arithmetic.** At a node with the clauses of sixteen twenty nodes (c) (vertex
surplus `v`, charge `u`, facet surplus `e`, stress `g`): (1) `u + v - 2 e - 2 g ≤ 1` if `u ≤ 4`;
(2) `2 v + 3 [v = 0] ≤ e + 3`; (3) `1 + [u ≥ 2] + g ≤ e + [v = 0]`; (4) `g ≤ 2 [u ≥ 2]` if
`u ≤ 5`. The core is `e ≥ g + 2` at a high node (`u ≥ 2`): at `v = 1` by polar packing; at
`v = 2` by polar packing if `u ≥ 3`, and if `u = 2` diagonal packing gives `g = 0` and ridge packing
`e ≥ 2`; at `v = 3` by polar packing if `u ≥ 5`, and if `u ∈ {3, 4}` diagonal packing
(charge four gap at `u = 4`) gives `g ≤ 1` while the node is full, so `e ≥ 3`. -/
private theorem node_arith {v u e g : ℤ} (hv0 : 0 ≤ v) (hv3 : v ≤ 3) (hu0 : 0 ≤ u) (he0 : 0 ≤ e)
    (hg0 : 0 ≤ g) (hb : 4 * g ≤ 2 * u + v * v - 3 * v) (hr : 2 * g + 2 * u ≤ e * (e + 1))
    (hp : 2 * (g + u + v - e) ≤ v * (v + 1)) (hvu : v = 0 ↔ u = 0)
    (hz : v = 0 → e = 0 ∧ g = 0) (h1 : u = 1 → e = 1 ∧ g = 0 ∧ 1 ≤ v ∧ v ≤ 2)
    (h2 : 2 ≤ u → 1 ≤ v ∧ (u = 4 → g ≤ 1)) (h3 : v = 3 → 3 ≤ u ∧ 3 ≤ e) :
    (u ≤ 4 → u + v - 2 * e - 2 * g ≤ 1) ∧
      2 * v + 3 * (if v = 0 then 1 else 0) ≤ e + 3 ∧
      1 + (if 2 ≤ u then 1 else 0) + g ≤ e + (if v = 0 then 1 else 0) ∧
      (u ≤ 5 → g ≤ 2 * (if 2 ≤ u then 1 else 0)) := by
  rcases lt_or_ge u 2 with hu | hu
  · rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := hz (hvu.2 rfl)
      obtain rfl : v = 0 := hvu.2 rfl
      norm_num
    · obtain ⟨rfl, rfl, hv1, hv2⟩ := h1 rfl
      split_ifs <;> omega
  · obtain ⟨hv1, h4⟩ := h2 hu
    have he2 : 2 ≤ e := by nlinarith
    interval_cases v <;> split_ifs <;> omega

/-! ### Node sums -/

section Nodes

variable [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
  (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
  (h64 : fv X 2 < 64)
  (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
  (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
include hX hfull hc h5 h16 h64 hA hpyr

/-- The four node inequalities of `node_arith` at a node `π`, and `v ≤ 3`. -/
private theorem node_bounds (π : AntipodalPairs X 5) :
    (pairCharge π ≤ 4 → pairCharge π + pairLift vertexSurplus vertexSurplus_neg π -
        2 * pairLift facetSurplus facetSurplus_neg π - 2 * pairLift toricG2 toricG2_neg π ≤ 1) ∧
      2 * pairLift vertexSurplus vertexSurplus_neg π +
          3 * (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1 else 0) ≤
        pairLift facetSurplus facetSurplus_neg π + 3 ∧
      1 + (if 2 ≤ pairCharge π then 1 else 0) + pairLift toricG2 toricG2_neg π ≤
        pairLift facetSurplus facetSurplus_neg π +
          (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1 else 0) ∧
      (pairCharge π ≤ 5 →
        pairLift toricG2 toricG2_neg π ≤ 2 * (if 2 ≤ pairCharge π then 1 else 0)) ∧
      pairLift vertexSurplus vertexSurplus_neg π ≤ 3 := by
  induction π using Quotient.inductionOn with
  | h G =>
    obtain ⟨hv0, hv3, hu0, he0, hg0, -, -, hb, hr, hp, hvu, hz, h1, h2, -, h3⟩ :=
      hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr G.property
    obtain ⟨n1, n2, n3, n4⟩ := node_arith hv0 hv3 hu0 he0 hg0 hb hr hp hvu
      (fun h ↦ ⟨(hz h).1, (hz h).2.1⟩) (fun h ↦ ⟨(h1 h).1, (h1 h).2.1, (h1 h).2.2.2⟩)
      (fun h ↦ ⟨(h2 h).1, (h2 h).2.2.2⟩) h3
    exact ⟨n1, n2, n3, n4, hv3⟩

/-- **Sum (1)**: if `U_Y ≤ 9`, then `u ≤ 4` at every node (concentration,
`CentralAt.two_mul_pairLift_charge_le`) and `U_X + B - 2 S - 2 G_X ≤ p`. -/
private theorem sum_charge_add_le (hU : chargeSum (polar X) ≤ 9) :
    chargeSum X + ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
        2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      Nat.card (AntipodalPairs X 5) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hs := Finset.sum_le_sum fun (π : AntipodalPairs X 5) (_ : π ∈ Finset.univ) ↦
    (node_bounds hX hfull hc h5 h16 h64 hA hpyr π).1 (by
      have : 2 * pairCharge π ≤ chargeSum (polar X) := hc.two_mul_pairLift_charge_le hX hfull h5 π
      omega)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  rw [chargeSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact hs

/-- **Sum (2)**: `2 B + 3 σ ≤ S + 3 p`. -/
private theorem two_mul_sum_vertexSurplus_add_le :
    2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        3 * (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        3 * Nat.card (AntipodalPairs X 5) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hs := Finset.sum_le_sum fun (π : AntipodalPairs X 5) (_ : π ∈ Finset.univ) ↦
    (node_bounds hX hfull hc h5 h16 h64 hA hpyr π).2.1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  rw [natCard_subtype_eq_sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card]
  linarith

/-- The node sum of the slack of inequality (3), `e + [v = 0] - (1 + [u ≥ 2] + g)`, is
`S + σ - (p + H + G_X)`; every term is nonnegative. -/
private theorem sum_slack_three [Fintype (AntipodalPairs X 5)] :
    (∀ π : AntipodalPairs X 5, 0 ≤ pairLift facetSurplus facetSurplus_neg π +
        (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1 else 0) -
        (1 + (if 2 ≤ pairCharge π then 1 else 0) + pairLift toricG2 toricG2_neg π)) ∧
      ∑ π : AntipodalPairs X 5, (pairLift facetSurplus facetSurplus_neg π +
          (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1 else 0) -
          (1 + (if 2 ≤ pairCharge π then 1 else 0) + pairLift toricG2 toricG2_neg π)) =
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
            Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} -
          (Nat.card (AntipodalPairs X 5) + Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} +
            ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π) := by
  refine ⟨fun π ↦ sub_nonneg.2 (node_bounds hX hfull hc h5 h16 h64 hA hpyr π).2.2.1, ?_⟩
  rw [natCard_subtype_eq_sum, natCard_subtype_eq_sum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- **Sum (3)**: `p + H + G_X ≤ S + σ`. -/
private theorem natCard_add_natCard_add_le :
    (Nat.card (AntipodalPairs X 5) : ℤ) + Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} +
        ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  obtain ⟨h0, hsum⟩ := sum_slack_three hX hfull hc h5 h16 h64 hA hpyr
  have := Finset.sum_nonneg fun (π : AntipodalPairs X 5) (_ : π ∈ Finset.univ) ↦ h0 π
  linarith

/-- **Sum (4)**: if `U_Y ≤ 11`, then `u ≤ 5` at every node and `G_X ≤ 2 H`. -/
private theorem finsum_toricG2_le_two_mul (hU : chargeSum (polar X) ≤ 11) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤
      2 * (Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} : ℤ) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hs := Finset.sum_le_sum fun (π : AntipodalPairs X 5) (_ : π ∈ Finset.univ) ↦
    (node_bounds hX hfull hc h5 h16 h64 hA hpyr π).2.2.2.1 (by
      have : 2 * pairCharge π ≤ chargeSum (polar X) := hc.two_mul_pairLift_charge_le hX hfull h5 π
      omega)
  rw [← Finset.mul_sum] at hs
  rw [natCard_subtype_eq_sum, finsum_eq_sum_of_fintype]
  exact hs

/-- **A full facet**: if `B > 2 p`, some node has `v = 3`, and its facets are full. -/
private theorem exists_isFullFacet
    (h : 2 * (Nat.card (AntipodalPairs X 5) : ℤ) <
      ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π) :
    ∃ F : Face X, IsFullFacet F := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
  obtain ⟨π, -, hπ⟩ := Finset.exists_lt_of_sum_lt (s := (Finset.univ : Finset (AntipodalPairs X 5)))
    (f := fun _ ↦ (2 : ℤ))
    (g := fun π ↦ pairLift vertexSurplus vertexSurplus_neg π) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith)
  have hv3 := (node_bounds hX hfull hc h5 h16 h64 hA hpyr π).2.2.2.2
  induction π using Quotient.inductionOn with
  | h G =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfF, -⟩ :=
      hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr G.property
    change 2 < vertexSurplus _ at hπ
    change vertexSurplus _ ≤ 3 at hv3
    exact ⟨G.val, hfF.1 (by omega)⟩

/-- **Tight sum (3)**: if `S + σ = p + H + G_X`, every full facet has `g ≥ e - 2 ≥ 1`, hence
`κ ≥ 3 g > 0`. -/
private theorem squareCost_pos_of_eq
    (h : ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} =
      Nat.card (AntipodalPairs X 5) + Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} +
        ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π)
    (F : Face X) (hF : IsFullFacet F) : 0 < squareCost (F : Set E) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hF5 : F.rank = 5 := hF.1.trans h5
  obtain ⟨h0, hsum⟩ := sum_slack_three hX hfull hc h5 h16 h64 hA hpyr
  have hle := Finset.single_le_sum (fun (π : AntipodalPairs X 5) (_ : π ∈ Finset.univ) ↦ h0 π)
    (@Finset.mem_univ (AntipodalPairs X 5) _ (Quotient.mk _ ⟨F, hF5⟩))
  rw [hsum, h, sub_self] at hle
  simp only [pairCharge_eq_pairLift, pairLift_mk] at hle
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h2, hfF, h3⟩ :=
    hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hF5
  have hv : vertexSurplus (F : Set E) = 3 := hfF.2 hF
  obtain ⟨hu3, he3⟩ := h3 hv
  have hκ := (h2 (by omega)).2.1
  split_ifs at hle <;> omega

end Nodes

/-! ### The lemma -/

/-- **Sixteen twenty stress**: let `X` be a
full-dimensional polytope centred at `0` in a five-dimensional space with sixteen vertices, twenty
facets, `x(X) = 36` and `x(X°) = 24`, no full facet of type `Δ₃ × Δ₁` and no full pyramid facet.
Then `τ(X) = 2`, `k ≥ 1`, and at most two antipodal facet pairs have charge `u ≥ 2` (the high
nodes). Steps 1-3 exclude `τ = 0`, `k = 0` and `τ = 4`; see the module docstring. -/
theorem CentralAt.toricTau_eq_two_of_sixteen_twenty [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 20) (hx : excess X = 36)
    (hy : excess (polar X) = 24)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    toricTau X = 2 ∧ 1 ≤ incidenceSurplus X ∧
      Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2 := by
  obtain ⟨-, h58, hp, hB, hS, hU, hUY, hG, -, hk0, hkτ, hkτY, hcut, hT, hV⟩ :=
    hc.sixteen_twenty_ledger hX hfull h5 h16 hm hx hy
  have h64 : fv X 2 < 64 := by omega
  -- the square budget `3 k + 3 σ + K ≤ 3 (x - 32)` and `τ + σ ≤ x - 32`
  have hsq := hc.sixteen_slack hX hfull h5 h16 hA
  have hτσ := hc.toricTau_add_le_excess_sub_of_ncard_eq_sixteen hX hfull h5 h16 hA hpyr
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hX hfull h5
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hX hfull h5
  have hσ0 : (0 : ℤ) ≤ Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} := Nat.cast_nonneg _
  have hH0 : (0 : ℤ) ≤ Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} := Nat.cast_nonneg _
  have h2 := two_mul_sum_vertexSurplus_add_le hX hfull hc h5 h16 h64 hA hpyr
  have h3 := natCard_add_natCard_add_le hX hfull hc h5 h16 h64 hA hpyr
  -- Step 1: `τ ≠ 0`
  have hτ0 : toricTau X ≠ 0 := fun h0 ↦ by
    have hY := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hX hfull h5 h0).1
    have := sum_charge_add_le hX hfull hc h5 h16 h64 hA hpyr (by omega)
    omega
  -- Step 2: `k ≥ 1`
  have hk1 : 1 ≤ incidenceSurplus X := by
    by_contra hk
    have hτ2 : toricTau X ≠ 2 := fun h ↦ by
      have := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hX hfull h5 h
      rw [← polygonDefect_eq_finsum] at this
      omega
    have hY2 : toricTau (polar X) ≠ 2 := fun h ↦ by
      have := hc.fourteen_le_coupling_sum_of_toricTau_polar_eq_two hX hfull h5 h
      rw [← polygonDefect_eq_finsum] at this
      omega
    have hY0 : toricTau (polar X) ≠ 0 := fun h ↦ by
      have := (hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hX hfull h5 h).1
      omega
    omega
  -- Step 3: `τ ≠ 4`
  have hτ4 : toricTau X ≠ 4 := fun h4 ↦ by
    have h4' := finsum_toricG2_le_two_mul hX hfull hc h5 h16 h64 hA hpyr (by omega)
    obtain ⟨F₁, hF₁⟩ := exists_isFullFacet hX hfull hc h5 h16 h64 hA hpyr (by omega)
    have hκ := squareCost_pos_of_eq hX hfull hc h5 h16 h64 hA hpyr (by omega)
    have := (hc.ridge_square_price hX hfull h5 h16 hm.le (by omega) hA hpyr hκ).2 ⟨F₁, hF₁⟩
      (by omega)
    omega
  -- Step 4
  have hH : (Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} : ℤ) ≤ 2 := by omega
  exact ⟨by omega, hk1, by exact_mod_cast hH⟩

end KalaiD5
