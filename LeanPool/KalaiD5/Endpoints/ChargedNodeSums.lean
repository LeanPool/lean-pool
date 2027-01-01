/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ChargedFacetPrices

/-!
# Charged nodes: the uncharged nodes and the exact node-sum identities

Charged facet prices, clauses (c) and (d).

For a full-dimensional polytope `X` centred at `0` in a five-dimensional space with
`f₀(X) ≤ 18` and no facet of type D:
* `CentralAt.node_trichotomy` (c): a node is charged (`u ≥ 1`, not a source pair, `v ≠ 0`), or a
  source pair with `(v, e, g) = (3, 1, 0)` and `u = 0`, or a simplex node with
  `(v, e, g) = (0, 0, 0)` and `u = 0`;
* `CentralAt.global_price_eq`, `CentralAt.incidence_stress_price_eq`,
  `CentralAt.facet_count_price_eq` (d): the three exact node-sum identities, with sums over the
  charged nodes, in terms of the node sums `B_X, S_X, G_X, U_X`, the number `A_X` of source pairs,
  the number `t_X` of nodes and the number `σ_X` of simplex nodes.

These use neither `f₁(X) ≤ 62`, nor the pyramid hypothesis, nor `[FiniteDimensional ℝ E]`, so that
instance stays out of the section variables. The last three declarations are the budgets:
`CentralAt.incidence_stress_price` (the second, `B_X + G_X - 2 U_X ≤ 3 A_X`),
`CentralAt.global_price` (the first, `S_X + B_X - 2 U_X - t_X + σ_X ≤ 3 A_X`) and
`CentralAt.facet_count_price` (the third, `B_X - S_X - t_X + σ_X ≤ A_X`); they add the
hypotheses of `ChargedFacetPrices` (`h62`, `hred`, `hpyr`, and `h18` with equality). All values are
integers.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- **Charged facet prices (c).** Every node of a shore with at most eighteen vertices and no
facet of type D is charged, or a source pair with `(v, e, g) = (3, 1, 0)`, or a simplex node with
`(v, e, g) = (0, 0, 0)`; the latter two have charge `0`. -/
theorem node_trichotomy (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    (π : AntipodalPairs X 5) :
    (0 < pairCharge π ∧ ¬ IsSourcePair π ∧ pairLift vertexSurplus vertexSurplus_neg π ≠ 0) ∨
      (pairCharge π = 0 ∧ IsSourcePair π ∧ pairLift vertexSurplus vertexSurplus_neg π = 3 ∧
        pairLift facetSurplus facetSurplus_neg π = 1 ∧ pairLift toricG2 toricG2_neg π = 0) ∨
      (pairCharge π = 0 ∧ ¬ IsSourcePair π ∧ pairLift vertexSurplus vertexSurplus_neg π = 0 ∧
        pairLift facetSurplus facetSurplus_neg π = 0 ∧ pairLift toricG2 toricG2_neg π = 0) := by
  induction π using Quotient.inductionOn with
  | h G =>
    have hG : PolytopeSet (G.val : Set E) := G.val.isFaceOf.polytopeSet hX
    have h4 := G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property
    have h9 : (extremePoints ℝ (G.val : Set E)).ncard ≤ 9 := by
      have : 2 * (extremePoints ℝ (G.val : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
        two_mul_ncard_extremePoints_le_of_isFaceOf hX hc G.val.isFaceOf fun h ↦ by
        change (G.val : Set E) = X at h
        rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
        omega
      omega
    have hS := isSourcePair_mk_iff G
    rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk, pairLift_mk, pairLift_mk]
    have hu0 := hG.charge_nonneg_of_finrank_eq_four h4
    rcases hu0.lt_or_eq with hpos | hzero
    · refine Or.inl ⟨hpos, fun hA ↦ ?_, fun hv ↦ ?_⟩
      · have := (CombEquiv.signature_typeA hG h4 (hS.1 hA)).2.2.1
        omega
      · have h1 := hG.four_mul_twoFaceExcess_add_le
        have h2 := hG.twoFaceExcess_nonneg
        simp only [vertexSurplus] at hv
        simp only [charge] at hpos
        have h5' : ((extremePoints ℝ (G.val : Set E)).ncard : ℤ) = 5 := by omega
        rw [h5'] at h1
        omega
    · rcases hG.reduced_palette_of_charge_eq_zero h4 h9 (hD G.val G.property) hzero.symm with
        ⟨-, hv, he, hg⟩ | ⟨hA, hv, he, hg⟩
      · refine Or.inr (Or.inr ⟨hzero.symm, fun h ↦ ?_, hv, he, hg⟩)
        have := (CombEquiv.signature_typeA hG h4 (hS.1 h)).2.1
        omega
      · exact Or.inr (Or.inl ⟨hzero.symm, hS.2 hA, hv, he, hg⟩)

open scoped Classical in
/-- A node sum split into its charged part, the source pairs and the simplex nodes. -/
private theorem finsum_split (hX : PolytopeSet X) (f : AntipodalPairs X 5 → ℤ) (cA cS : ℤ)
    (h : ∀ π, f π = (if 0 < pairCharge π then f π else 0) +
      cA * (if IsSourcePair π then 1 else 0) +
      cS * (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1 else 0)) :
    ∑ᶠ π, f π = ∑ᶠ π, (if 0 < pairCharge π then f π else 0) +
      cA * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) +
      cS * (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hA : ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) =
      ∑ π : AntipodalPairs X 5, if IsSourcePair π then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hσ : (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) =
      ∑ π : AntipodalPairs X 5,
        if pairLift vertexSurplus vertexSurplus_neg π = 0 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hσ, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun π _ ↦ h π

/-- The node sum of a linear combination of `u, e, v, g, 1`. -/
private theorem finsum_linear (hX : PolytopeSet X) (a b c d k : ℤ) :
    ∑ᶠ π : AntipodalPairs X 5, (a * pairCharge π + b * pairLift facetSurplus facetSurplus_neg π +
        c * pairLift vertexSurplus vertexSurplus_neg π + d * pairLift toricG2 toricG2_neg π + k) =
      a * chargeSum X + b * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        c * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        d * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π +
        k * (Nat.card (AntipodalPairs X 5) : ℤ) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [chargeSum, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
  ring

/-- **Charged facet prices (d), first identity**:
`∑_{u≥1} (2u + 1 - e - v) = 3 A_X - (S_X + B_X - 2 U_X - t_X + σ_X)`. -/
theorem global_price_eq (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π + 1 -
        pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π
        else 0) =
      3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) -
        (∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
          ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
          2 * chargeSum X - (Nat.card (AntipodalPairs X 5) : ℤ) +
          (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ)) := by
  classical
  have hs := finsum_split hX (fun π ↦ 2 * pairCharge π + 1 -
      pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π)
    (-3) 1 fun π ↦ by
      rcases node_trichotomy hX hfull hc h5 h18 hD π with
        ⟨hu, hA, hv⟩ | ⟨hu, hA, hv, he, hg⟩ | ⟨hu, hA, hv, he, hg⟩ <;>
        simp only [hu, hA, hv, ite_true, ite_false, lt_irrefl] <;> (try split_ifs) <;> omega
  have hl := finsum_linear hX 2 (-1) (-1) 0 1
  have hf : ∑ᶠ π : AntipodalPairs X 5, (2 * pairCharge π + 1 -
      pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π) =
      ∑ᶠ π : AntipodalPairs X 5, (2 * pairCharge π +
        (-1) * pairLift facetSurplus facetSurplus_neg π +
        (-1) * pairLift vertexSurplus vertexSurplus_neg π +
        0 * pairLift toricG2 toricG2_neg π + 1) :=
    finsum_congr fun π ↦ by ring
  linarith

/-- **Charged facet prices (d), second identity**:
`∑_{u≥1} (2u - v - g) = 3 A_X - (B_X + G_X - 2 U_X)`. -/
theorem incidence_stress_price_eq (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π -
        pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π else 0) =
      3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) -
        (∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
          ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π - 2 * chargeSum X) := by
  classical
  have hs := finsum_split hX (fun π ↦ 2 * pairCharge π -
      pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π)
    (-3) 0 fun π ↦ by
      rcases node_trichotomy hX hfull hc h5 h18 hD π with
        ⟨hu, hA, hv⟩ | ⟨hu, hA, hv, he, hg⟩ | ⟨hu, hA, hv, he, hg⟩ <;>
        simp only [hu, hA, hv, ite_true, ite_false, lt_irrefl] <;> (try split_ifs) <;> omega
  have hl := finsum_linear hX 2 0 (-1) (-1) 0
  have hf : ∑ᶠ π : AntipodalPairs X 5, (2 * pairCharge π -
      pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π) =
      ∑ᶠ π : AntipodalPairs X 5, (2 * pairCharge π +
        0 * pairLift facetSurplus facetSurplus_neg π +
        (-1) * pairLift vertexSurplus vertexSurplus_neg π +
        (-1) * pairLift toricG2 toricG2_neg π + 0) :=
    finsum_congr fun π ↦ by ring
  linarith

/-- **Charged facet prices (d), third identity**:
`∑_{u≥1} (e + 1 - v) = A_X - (B_X - S_X - t_X + σ_X)`. -/
theorem facet_count_price_eq (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
        pairLift vertexSurplus vertexSurplus_neg π else 0) =
      ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) -
        (∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
          ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
          (Nat.card (AntipodalPairs X 5) : ℤ) +
          (Nat.card {π : AntipodalPairs X 5 //
            pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ)) := by
  classical
  have hs := finsum_split hX (fun π ↦ pairLift facetSurplus facetSurplus_neg π + 1 -
      pairLift vertexSurplus vertexSurplus_neg π)
    (-1) 1 fun π ↦ by
      rcases node_trichotomy hX hfull hc h5 h18 hD π with
        ⟨hu, hA, hv⟩ | ⟨hu, hA, hv, he, hg⟩ | ⟨hu, hA, hv, he, hg⟩ <;>
        simp only [hu, hA, hv, ite_true, ite_false, lt_irrefl] <;> (try split_ifs) <;> omega
  have hl := finsum_linear hX 0 1 (-1) 0 1
  have hf : ∑ᶠ π : AntipodalPairs X 5, (pairLift facetSurplus facetSurplus_neg π + 1 -
      pairLift vertexSurplus vertexSurplus_neg π) =
      ∑ᶠ π : AntipodalPairs X 5, (0 * pairCharge π +
        1 * pairLift facetSurplus facetSurplus_neg π +
        (-1) * pairLift vertexSurplus vertexSurplus_neg π +
        0 * pairLift toricG2 toricG2_neg π + 1) :=
    finsum_congr fun π ↦ by ring
  linarith

/-- **Charged facet prices (d), second budget.** For a reduced eighteen-vertex shore with at
most `62` edges, none of whose full facets is a pyramid, `B_X + G_X - 2 U_X ≤ 3 A_X`, the
incidence–stress price. By `incidence_stress_price_eq`, each charged node contributes
`2u - v - g ≥ 0`, by (b′). -/
theorem incidence_stress_price [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π - 2 * chargeSum X ≤
      3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  have h := incidence_stress_price_eq hX hfull hc h5 h18.le fun F hF ↦ (hred F hF).1
  have h0 : 0 ≤ ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π -
      pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π else 0) := by
    refine finsum_nonneg fun π ↦ ?_
    split_ifs with hu
    · induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk] at hu
        rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk, pairLift_mk]
        have := vertexSurplus_add_toricG2_le_two_mul_charge hX hfull hc h5 h18 h62 hred hpyr
          G.property hu
        omega
    · exact le_rfl
  linarith

/-- **Charged facet prices (d), first budget**. For a reduced
eighteen-vertex shore with at most `62` edges, none of whose full facets is a pyramid,
`S_X + B_X - 2 U_X - t_X + σ_X ≤ 3 A_X`. By `global_price_eq`, each charged node contributes
`2u + 1 - e - v ≥ 0`, by (b). -/
theorem global_price [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
        2 * chargeSum X - (Nat.card (AntipodalPairs X 5) : ℤ) +
        (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤
      3 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  have h := global_price_eq hX hfull hc h5 h18.le fun F hF ↦ (hred F hF).1
  have h0 : 0 ≤ ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π + 1 -
      pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π
      else 0) := by
    refine finsum_nonneg fun π ↦ ?_
    split_ifs with hu
    · induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk] at hu
        rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk, pairLift_mk]
        have := charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr G.property hu
        omega
    · exact le_rfl
  linarith

/-- **Charged facet prices (d), third budget**. For a reduced
eighteen-vertex shore with at most `62` edges, none of whose full facets is a pyramid,
`B_X - S_X - t_X + σ_X ≤ A_X`. By `facet_count_price_eq`, each charged node contributes
`e + 1 - v ≥ 0`, by (b). -/
theorem facet_count_price [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (h62 : fv X 2 ≤ 62) (hred : IsReducedShore X)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
        ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
        (Nat.card (AntipodalPairs X 5) : ℤ) +
        (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) ≤
      ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  have h := facet_count_price_eq hX hfull hc h5 h18.le fun F hF ↦ (hred F hF).1
  have h0 : 0 ≤ ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
      pairLift facetSurplus facetSurplus_neg π + 1 -
      pairLift vertexSurplus vertexSurplus_neg π else 0) := by
    refine finsum_nonneg fun π ↦ ?_
    split_ifs with hu
    · induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk] at hu
        rw [pairLift_mk, pairLift_mk]
        have := charged_facet_prices hX hfull hc h5 h18 h62 hred hpyr G.property hu
        omega
    · exact le_rfl
  linarith

end CentralAt

end KalaiD5
