/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.TwentyTwentyNodes

/-!
# Charged-node and product budgets on a saturated `(20,20)` shore

Clause (d) is not stated here: its consumer uses `CentralAt.ncard_typeD_mul_le_polygonDefect`.

A saturated shore is a full-dimensional polytope `X` centred at `0` in a five-dimensional space with
`f₀ = f₄ = 20` and `x(X) = x(X°) = 20`. A node is an antipodal facet pair `π`; write
`(v, u, z, e, g)` for `(vertexSurplus, pairCharge, flagDefect, facetSurplus, toricG2)` on it,
`r = chargeSum X`, `s = chargeSum X°`, and `G_+`, `X_+` for the sums of `g`, `e` over the charged
nodes (`u > 0`).

* `CentralAt.twenty_twenty_budgets` ((a)-(c), (e)): `2 G_+ ≤ r`, `X_+ ≤ 2 r`, `c + G_+ ≤ r`;
  `3 X_+ ≤ 5 r + 2 s - 6 G_+`; `G_X = d + G_+`, `S_X = A + d + X_+`; and if every node has `u ≤ 1`,
  `G_+ = 0`, and if moreover `s = r`, `X_+ = r + j`. Each is a node sum of a pointwise fact from
  `CentralAt.twenty_twenty_facet_signature` (twenty twenty nodes), with `u ≤ 2` from
  `CentralAt.twenty_twenty_shore_ledger` and `Σ z = 2 s - r` from
  `CentralAt.finsum_pairLift_flagDefect`; the node sums are split at `u > 0` as in
  `KalaiD5/Endpoints/ChargedNodeSums.lean`.
* `CentralAt.ncard_large_nodes_le_seven` ((f)): if `f₀(X) ≤ 20` and `X` has a `D` node, then
  `A + d + j ≤ 7`: the `A` nodes, the `D` nodes (`f₀ = 9`) and the nodes with `(v, u) = (4, 1)`
  (`f₀ = 9`) are disjoint sets of nodes with a facet of at least nine vertices or of type `A`, and
  there are at most seven such nodes (`CentralAt.natCard_nodes_le_seven_of_combEquiv_D`).

All values are integers.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- The number of elements with a property `p`, as the sum of its indicator. -/
private theorem natCast_ncard_eq_sum {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ({i : ι | p i}.ncard : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- The four kinds of node of a saturated shore (twenty twenty nodes, read on the node): a
simplex node, an `A` node and a `D` node, all three with `u = z = 0`, or a charged node, with
`u ≤ 2` (twenty twenty shore ledger (d)), `v ≤ 5`, `0 ≤ g ≤ u - 1`, `e ≤ 2 u` and
`3 e = v + z + u - g` (local identities). -/
private theorem node_cases [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20) (hm : fv X 5 = 20)
    (hx : excess X = 20) (hy : excess (polar X) = 20) (π : AntipodalPairs X 5) :
    (pairCharge π = 0 ∧ pairLift flagDefect flagDefect_neg π = 0 ∧
        pairLift vertexSurplus vertexSurplus_neg π = 0 ∧
        pairLift facetSurplus facetSurplus_neg π = 0 ∧ pairLift toricG2 toricG2_neg π = 0 ∧
        ¬ IsSourcePair π ∧ ¬ IsTypeDPair π) ∨
      (pairCharge π = 0 ∧ pairLift flagDefect flagDefect_neg π = 0 ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3 ∧
        pairLift facetSurplus facetSurplus_neg π = 1 ∧ pairLift toricG2 toricG2_neg π = 0 ∧
        IsSourcePair π ∧ ¬ IsTypeDPair π) ∨
      (pairCharge π = 0 ∧ pairLift flagDefect flagDefect_neg π = 0 ∧
        pairLift vertexSurplus vertexSurplus_neg π = 4 ∧
        pairLift facetSurplus facetSurplus_neg π = 1 ∧ pairLift toricG2 toricG2_neg π = 1 ∧
        ¬ IsSourcePair π ∧ IsTypeDPair π) ∨
      (0 < pairCharge π ∧ pairCharge π ≤ 2 ∧ ¬ IsSourcePair π ∧ ¬ IsTypeDPair π ∧
        pairLift vertexSurplus vertexSurplus_neg π ≤ 5 ∧ 0 ≤ pairLift toricG2 toricG2_neg π ∧
        pairLift toricG2 toricG2_neg π ≤ pairCharge π - 1 ∧
        pairLift facetSurplus facetSurplus_neg π ≤ 2 * pairCharge π ∧
        3 * pairLift facetSurplus facetSurplus_neg π =
          pairLift vertexSurplus vertexSurplus_neg π + pairLift flagDefect flagDefect_neg π +
            pairCharge π - pairLift toricG2 toricG2_neg π ∧
        (pairCharge π = 1 → pairLift flagDefect flagDefect_neg π ≤ 1) ∧
        (pairCharge π = 1 → pairLift flagDefect flagDefect_neg π = 1 →
          (pairLift vertexSurplus vertexSurplus_neg π = 1 ∧
              pairLift facetSurplus facetSurplus_neg π = 1) ∨
            (pairLift vertexSurplus vertexSurplus_neg π = 4 ∧
              pairLift facetSurplus facetSurplus_neg π = 2))) := by
  have hu2 := (twenty_twenty_shore_ledger hX hfull hc h5 hn hm hx hy).2.2.2.2.2.2.2.2.2.2.2.2 π
  induction π using Quotient.inductionOn with
  | h G =>
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    obtain ⟨h0, h1, h2, h3⟩ := twenty_twenty_facet_signature hX hfull hc h5 hn hm hx hy G.property
    have hid := hG.toricG2_eq_of_finrank_eq_four h4
    have hAv : CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1) →
        charge (G.val : Set E) = 0 ∧ vertexSurplus (G.val : Set E) = 3 := fun hA ↦
      ⟨(CombEquiv.signature_typeA hG h4 hA).2.2.1, (CombEquiv.signature_typeA hG h4 hA).2.1⟩
    have hDv : CombEquiv (G.val : Set E) (simplexModel 2 ×ˢ simplexModel 2) →
        charge (G.val : Set E) = 0 ∧ vertexSurplus (G.val : Set E) = 4 := fun hD ↦
      ⟨(CombEquiv.signature_typeD hG h4 hD).2.2.1, (CombEquiv.signature_typeD hG h4 hD).2.1⟩
    rw [pairCharge_eq_pairLift, pairLift_mk] at hu2
    simp only [pairCharge_eq_pairLift, pairLift_mk, isSourcePair_mk_iff, isTypeDPair_mk_iff]
    rcases (hG.charge_nonneg_of_finrank_eq_four h4).lt_or_eq with hu | hu
    · obtain ⟨hv5, hg0, hg1, -, he⟩ := h1 (by omega)
      refine Or.inr (Or.inr (Or.inr ⟨hu, hu2, fun hA ↦ ?_, fun hD ↦ ?_, hv5, hg0, hg1, he,
        by omega, h2, h3⟩))
      · have := (hAv hA).1
        omega
      · have := (hDv hD).1
        omega
    · obtain ⟨hz, ⟨hv, he, hg⟩ | ⟨hv, he, hg, hA⟩ | ⟨hv, he, hg, hD⟩⟩ := h0 hu.symm
      · refine Or.inl ⟨hu.symm, hz, hv, he, hg, fun hA ↦ ?_, fun hD ↦ ?_⟩
        · have := (hAv hA).2
          omega
        · have := (hDv hD).2
          omega
      · refine Or.inr (Or.inl ⟨hu.symm, hz, hv, he, hg, hA, fun hD ↦ ?_⟩)
        have := (hDv hD).2
        omega
      · refine Or.inr (Or.inr (Or.inl ⟨hu.symm, hz, hv, he, hg, fun hA ↦ ?_, hD⟩))
        have := (hAv hA).2
        omega

/-- **Twenty twenty budgets** (a)-(c), (e), with `G_+`, `X_+` the sums of `g`, `e` over the
charged nodes, `c` their number, `d`, `A` the numbers of `D` and `A` nodes, and `j` the number of
nodes with `(v, u) = (4, 1)`: (a) `2 G_+ ≤ r`, `X_+ ≤ 2 r`, `c + G_+ ≤ r`; (b)
`3 X_+ ≤ 5 r + 2 s - 6 G_+`; (c) `G_X = d + G_+`, `S_X = A + d + X_+`; (e) if every node has
`u ≤ 1`, then `G_+ = 0`, and if moreover `s = r`, then `X_+ = r + j`. -/
theorem twenty_twenty_budgets [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20)
    (hm : fv X 5 = 20) (hx : excess X = 20) (hy : excess (polar X) = 20) :
    2 * ∑ᶠ π : AntipodalPairs X 5,
        (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ≤ chargeSum X ∧
    ∑ᶠ π : AntipodalPairs X 5,
        (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) ≤
      2 * chargeSum X ∧
    ({π : AntipodalPairs X 5 | 0 < pairCharge π}.ncard : ℤ) +
        ∑ᶠ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ≤ chargeSum X ∧
    3 * ∑ᶠ π : AntipodalPairs X 5,
        (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) ≤
      5 * chargeSum X + 2 * chargeSum (polar X) -
        6 * ∑ᶠ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ∧
    ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) +
        ∑ᶠ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ∧
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) +
        ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) +
        ∑ᶠ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) ∧
    ((∀ π : AntipodalPairs X 5, pairCharge π ≤ 1) →
      ∑ᶠ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) = 0 ∧
      (chargeSum (polar X) = chargeSum X →
        ∑ᶠ π : AntipodalPairs X 5,
            (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) =
          chargeSum X + ({π : AntipodalPairs X 5 | pairCharge π = 1 ∧
            pairLift vertexSurplus vertexSurplus_neg π = 4}.ncard : ℤ))) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hnode := node_cases hX hfull hc h5 hn hm hx hy
  -- `r = Σ u` and `Σ z = 2 s - r` (loc facet sums (d))
  have hr : chargeSum X = ∑ π : AntipodalPairs X 5, pairCharge π := finsum_eq_sum_of_fintype _
  have hZ : ∑ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π =
      2 * chargeSum (polar X) - chargeSum X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hc.finsum_pairLift_flagDefect hX hfull h5
  simp only [finsum_eq_sum_of_fintype, natCast_ncard_eq_sum]
  rw [hr] at hZ ⊢
  -- (a): `2 g ≤ u`, `e ≤ 2 u` and `1 + g ≤ u` at the charged nodes
  have ha1 : 2 * ∑ π : AntipodalPairs X 5,
      (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ≤
      ∑ π : AntipodalPairs X 5, pairCharge π := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rcases hnode π with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, hu2, -, -, -, -, hg, -⟩ <;>
      simp only [hu, lt_irrefl, ite_false, ite_true] <;> omega
  have ha2 : ∑ π : AntipodalPairs X 5,
      (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) ≤
      2 * ∑ π : AntipodalPairs X 5, pairCharge π := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rcases hnode π with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -, -, -, -, -, -, he, -⟩ <;>
      simp only [hu, lt_irrefl, ite_false, ite_true] <;> omega
  have ha3 : ∑ π : AntipodalPairs X 5, (if 0 < pairCharge π then (1 : ℤ) else 0) +
      ∑ π : AntipodalPairs X 5,
        (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) ≤
      ∑ π : AntipodalPairs X 5, pairCharge π := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rcases hnode π with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -, -, -, -, -, hg, -⟩ <;>
      simp only [hu, lt_irrefl, ite_false, ite_true] <;> omega
  -- (b): `3 e = v + z + u - g ≤ 5 + z + u - g` at the charged nodes, and `z = 0` at the others
  have hb : 3 * ∑ π : AntipodalPairs X 5,
      (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) ≤
      5 * ∑ π : AntipodalPairs X 5, (if 0 < pairCharge π then (1 : ℤ) else 0) +
        ∑ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π +
        ∑ π : AntipodalPairs X 5, pairCharge π -
        ∑ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    rcases hnode π with ⟨hu, hz, -⟩ | ⟨hu, hz, -⟩ | ⟨hu, hz, -⟩ |
        ⟨hu, -, -, -, hv, -, -, -, hid, -⟩ <;>
      simp only [hu, lt_irrefl, ite_false, ite_true] <;> omega
  -- (c): `g = [D] + g [u > 0]` and `e = [A] + [D] + e [u > 0]` at every node
  have hc1 : ∑ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      ∑ π : AntipodalPairs X 5, (if IsTypeDPair π then (1 : ℤ) else 0) +
        ∑ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift toricG2 toricG2_neg π else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rcases hnode π with ⟨hu, -, -, -, hg, -, hD⟩ | ⟨hu, -, -, -, hg, -, hD⟩ |
        ⟨hu, -, -, -, hg, -, hD⟩ | ⟨hu, -, -, hD, -⟩ <;>
      simp only [hu, hD, lt_irrefl, ite_false, ite_true] <;> omega
  have hc2 : ∑ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      ∑ π : AntipodalPairs X 5, (if IsSourcePair π then (1 : ℤ) else 0) +
        ∑ π : AntipodalPairs X 5, (if IsTypeDPair π then (1 : ℤ) else 0) +
        ∑ π : AntipodalPairs X 5,
          (if 0 < pairCharge π then pairLift facetSurplus facetSurplus_neg π else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rcases hnode π with ⟨hu, -, -, he, -, hA, hD⟩ | ⟨hu, -, -, he, -, hA, hD⟩ |
        ⟨hu, -, -, he, -, hA, hD⟩ | ⟨hu, -, hA, hD, -⟩ <;>
      simp only [hu, hA, hD, lt_irrefl, ite_false, ite_true] <;> omega
  refine ⟨ha1, ha2, ha3, by linarith, hc1, hc2, fun h1 ↦ ⟨?_, fun hsr ↦ ?_⟩⟩
  -- (e): at `u ≤ 1`, `g = 0` at every charged node
  · refine Finset.sum_eq_zero fun π _ ↦ ?_
    have := h1 π
    split_ifs with hu
    · rcases hnode π with ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨-, -, -, -, -, hg0, hg, -⟩ <;> omega
    · rfl
  -- (e): at `s = r`, `Σ (u - z) = 0` with `u - z ≥ 0` at every node, so `z = u`
  · have hzu : ∀ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π = pairCharge π := by
      have h0 : ∑ π : AntipodalPairs X 5, (pairCharge π - pairLift flagDefect flagDefect_neg π) =
          0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      have hle : ∀ π ∈ Finset.univ,
          0 ≤ pairCharge π - pairLift flagDefect flagDefect_neg π := fun π _ ↦ by
        have := h1 π
        rcases hnode π with ⟨hu, hz, -⟩ | ⟨hu, hz, -⟩ | ⟨hu, hz, -⟩ |
            ⟨hu, -, -, -, -, -, -, -, -, hz1, -⟩
        · omega
        · omega
        · omega
        · have := hz1 (by omega)
          omega
      intro π
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 h0 π (Finset.mem_univ _)
      omega
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have := h1 π
    have hz := hzu π
    rcases hnode π with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -, -, -, -, -, -, -, -, -, hve⟩
    · simp only [hu, lt_irrefl, ite_false, zero_ne_one, false_and]
      omega
    · simp only [hu, lt_irrefl, ite_false, zero_ne_one, false_and]
      omega
    · simp only [hu, lt_irrefl, ite_false, zero_ne_one, false_and]
      omega
    · have hu1 : pairCharge π = 1 := by omega
      rcases hve hu1 (by omega) with ⟨hv, he⟩ | ⟨hv, he⟩ <;>
        simp only [hu1, hv, he, ite_true, true_and] <;> norm_num

/-- **Twenty twenty budgets (f)**: if `f₀(X) ≤ 20` and `X` has a `D` node, then
`A + d + j ≤ 7` (the product lemma (d)). -/
theorem ncard_large_nodes_le_seven {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20)
    (hd : 0 < {π : AntipodalPairs X 5 | IsTypeDPair π}.ncard) :
    ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) +
        ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) +
        ({π : AntipodalPairs X 5 | pairCharge π = 1 ∧
          pairLift vertexSurplus vertexSurplus_neg π = 4}.ncard : ℤ) ≤ 7 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  obtain ⟨-, F, -, hF⟩ := Set.nonempty_of_ncard_ne_zero hd.ne'
  have h7 := hc.natCard_nodes_le_seven_of_combEquiv_D hX hfull h5 h20 F.property hF
  set p : AntipodalPairs X 5 → Prop := fun π ↦ ∃ G : {G : Face X // G.rank = 5},
    Quotient.mk _ G = π ∧ (9 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∨
      CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1)) with hp
  have hT : ∑ π : AntipodalPairs X 5, (if p π then (1 : ℤ) else 0) ≤ 7 := by
    rw [← natCast_ncard_eq_sum, ← Nat.card_coe_set_eq]
    exact_mod_cast h7
  -- an `A` node has `(v, u) = (3, 0)`, a `D` node `(v, u) = (4, 0)` and `f₀ = 9`, and a node with
  -- `(v, u) = (4, 1)` has `f₀ = 9`
  have hA : ∀ π, IsSourcePair π →
      pairCharge π = 0 ∧ pairLift vertexSurplus vertexSurplus_neg π = 3 ∧ p π := by
    rintro π ⟨G, rfl, hA⟩
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    obtain ⟨-, hv, hu, -⟩ := CombEquiv.signature_typeA hG h4 hA
    exact ⟨hu, hv, G, rfl, Or.inr hA⟩
  have hD : ∀ π, IsTypeDPair π →
      pairCharge π = 0 ∧ pairLift vertexSurplus vertexSurplus_neg π = 4 ∧ p π := by
    rintro π ⟨G, rfl, hD⟩
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    obtain ⟨h9, hv, hu, -⟩ := CombEquiv.signature_typeD hG h4 hD
    exact ⟨hu, hv, G, rfl, Or.inl h9.ge⟩
  have hJ : ∀ π, pairLift vertexSurplus vertexSurplus_neg π = 4 → p π := by
    intro π hv
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk, vertexSurplus] at hv
      exact ⟨G, rfl, Or.inl (by omega)⟩
  simp only [natCast_ncard_eq_sum, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun π _ ↦ ?_) hT
  by_cases hπA : IsSourcePair π
  · obtain ⟨hu, hv, hpπ⟩ := hA π hπA
    have hπD : ¬ IsTypeDPair π := fun h ↦ by
      have := (hD π h).2.1
      omega
    rw [ite_eq_left hπA, ite_eq_right hπD, ite_eq_right (by omega), ite_eq_left hpπ]
    norm_num
  by_cases hπD : IsTypeDPair π
  · obtain ⟨hu, hv, hpπ⟩ := hD π hπD
    rw [ite_eq_right hπA, ite_eq_left hπD, ite_eq_right (by omega), ite_eq_left hpπ]
    norm_num
  by_cases hπJ : pairCharge π = 1 ∧ pairLift vertexSurplus vertexSurplus_neg π = 4
  · rw [ite_eq_right hπA, ite_eq_right hπD, ite_eq_left hπJ, ite_eq_left (hJ π hπJ.2)]
    norm_num
  · rw [ite_eq_right hπA, ite_eq_right hπD, ite_eq_right hπJ]
    split_ifs <;> norm_num

end CentralAt

end KalaiD5
