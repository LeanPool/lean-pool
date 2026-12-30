/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SevenSectionGapGraphs

/-!
# The saturated fourteen-vertex shore

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional real space with
`f₀(X) = 14`, `s(X) ≤ 243` and no pyramidal full facet. Then:

* `CentralAt.exists_isFullFacet_P0_polar_of_ncard_eq_fourteen`: if `f₄(X) ≤ 20`, some full facet `F`
  has `v = 2`, `u = 3`, `z = 4`, `e = 3`;
* `CentralAt.false_of_ncard_eq_fourteen_of_twenty_one_le`: `21 ≤ f₄(X)` is impossible.

Clause (a) of the lemma, the linear combination of the node sums, is inlined in both proofs. The
node sums run over `AntipodalPairs X 5` (`pairLift`, `pairCharge`), the facet bounds and the
node-sum identities come from the local-gap and ledger lemmas. All counts are compared in
`ℤ`; no hypothesis supplies a bound.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open CentralAt in
/-- A centrally symmetric five-polytope `X` with
`f₀ = 14`, `f₄ ≤ 20`, `s ≤ 243` and no pyramidal full facet has a full facet `F` with `v = 2`,
`u = 3`, `z = 4` and `e = 3`. -/
theorem CentralAt.exists_isFullFacet_P0_polar_of_ncard_eq_fourteen [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) (h20 : fv X 5 ≤ 20)
    (h243 : faceCount X ≤ 243)
    (hpyr : ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a) :
    ∃ F : Face X, IsFullFacet F ∧ vertexSurplus (F : Set E) = 2 ∧ charge (F : Set E) = 3 ∧
      flagDefect (F : Set E) = 4 ∧ facetSurplus (F : Set E) = 3 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have h20' : Nat.card {G : Face X // G.rank = 5} ≤ 20 := by exact_mod_cast h20
  have h266 : faceCount X ≤ 266 := by omega
  have hd5 : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have h4 : ∀ F : Face X, F.rank = 5 → finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    intro F hF
    have hne : (F : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]; omega
    have := F.rank_eq_finrank_vectorSpan_add_one hne
    omega
  have hg0 : ∀ F : Face X, F.rank = 5 → 0 ≤ toricG2 (F : Set E) := fun F hF ↦
    PolytopeSet.toricG2_nonneg (F.isFaceOf.polytopeSet hX : PolytopeSet (F : Set E))
      (by rw [h4 F hF]; norm_num)
  -- a full facet with `u = e = 3`: otherwise every node has `4 u + 6 e - 23 v + 13 ≥ 0`
  have key : ∃ F : Face X, F.rank = 5 ∧ IsFullFacet F ∧ charge (F : Set E) = 3 ∧
      facetSurplus (F : Set E) = 3 := by
    by_contra hno
    push Not at hno
    have hσ : ∀ σ : AntipodalPairs X 5, 0 ≤ 4 * pairCharge σ +
        6 * pairLift facetSurplus facetSurplus_neg σ -
        23 * pairLift vertexSurplus vertexSurplus_neg σ + 13 := by
      intro σ
      induction σ using Quotient.inductionOn with
      | h G =>
        obtain ⟨h5le, h7le, hiff⟩ :=
          CentralAt.ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 G.property
        obtain ⟨hb, hb'⟩ := CentralAt.vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid
          hX hfull hc h5 h14 G.property hpyr
        have hce :=
          CentralAt.vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
            hX hfull hc h5 h14 G.property hpyr
        have hg := hg0 G.val G.property
        change 0 ≤ 4 * charge ((G.val : Face X) : Set E) +
          6 * facetSurplus ((G.val : Face X) : Set E) - 23 * vertexSurplus ((G.val : Face X) : Set
            E) + 13
        rw [vertexSurplus] at hb hb' hce ⊢
        by_cases h7 : (extremePoints ℝ ((G.val : Face X) : Set E)).ncard = 7
        · have hfF := hiff.1 h7
          have hu := hb' hfF
          have hs :=
            vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
              hX hfull hc h5 h14 hpyr h266 h20' hfF
          rw [vertexSurplus] at hs
          rw [h7] at hu hs ⊢
          by_cases hu3 : charge ((G.val : Face X) : Set E) = 3
          · have := hno G.val G.property hfF hu3
            push_cast at hu hs ⊢
            omega
          · push_cast at hu hs ⊢
            omega
        · omega
    have hsum := finsum_nonneg hσ
    obtain ⟨hq, hxy, -, -, h30, hk, hk2, -, -⟩ := hc.sublevel_ledger hX hfull h5
    have hU := CentralAt.four_mul_chargeSum_sub_eq hX hfull hc h5
    have hS := CentralAt.two_mul_facetSurplus_gap_eq hX hfull hc h5
    have hG := CentralAt.finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
    have hB := CentralAt.two_mul_finsum_pairLift_vertexSurplus hX hfull hc h5
    have hN := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd5.ge
    obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hX hfull h5
    have hV := hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hX hfull)
    rw [← polygonDefect_eq_finsum] at hV
    have h1 := hX.fv_one_eq_ncard_extremePoints
    simp only [chargeSum, finsum_eq_sum_of_fintype] at hU hS hG hB hsum
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    unfold flag04 at hk2
    have hN' : (Nat.card {G : Face X // G.rank = 5} : ℤ) =
        2 * (Fintype.card (AntipodalPairs X 5) : ℤ) := by
      rw [hN, Nat.card_eq_fintype_card]; push_cast; ring
    simp only [fv] at *
    nlinarith
  obtain ⟨F, hF, hfF, hu, he⟩ := key
  obtain ⟨-, -, hiff⟩ := CentralAt.ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5
    h14 hF
  have hv : vertexSurplus (F : Set E) = 2 := by rw [vertexSurplus, hiff.2 hfF]; norm_num
  have hs :=
    vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
      hX hfull hc h5 h14 hpyr h266 h20' hfF
  have hg := hg0 F hF
  have hgz := PolytopeSet.toricG2_eq_of_finrank_eq_four
    (F.isFaceOf.polytopeSet hX : PolytopeSet (F : Set E)) (h4 F hF)
  refine ⟨F, hfF, hv, hu, ?_, he⟩
  omega

/-- A centrally symmetric five-polytope `X` with `f₀ = 14`,
`21 ≤ f₄`, `s ≤ 243` and no pyramidal full facet does not exist. -/
theorem CentralAt.false_of_ncard_eq_fourteen_of_twenty_one_le [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) (h21 : 21 ≤ fv X 5)
    (h243 : faceCount X ≤ 243)
    (hpyr : ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a) :
    False := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hd5 : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hσ : ∀ σ : AntipodalPairs X 5,
      2 * pairLift vertexSurplus vertexSurplus_neg σ ≤ pairCharge σ + 1 ∧
        pairLift vertexSurplus vertexSurplus_neg σ + pairLift toricG2 toricG2_neg σ ≤
          pairLift facetSurplus facetSurplus_neg σ := by
    intro σ
    induction σ using Quotient.inductionOn with
    | h G =>
      obtain ⟨h5le, h7le, hiff⟩ :=
        CentralAt.ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 G.property
      obtain ⟨hb, hb'⟩ := CentralAt.vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid
        hX hfull hc h5 h14 G.property hpyr
      refine ⟨?_,
        CentralAt.vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
          hX hfull hc h5 h14 G.property hpyr⟩
      change 2 * vertexSurplus ((G.val : Face X) : Set E) ≤ charge ((G.val : Face X) : Set E) + 1
      have h7 := hb' ∘ hiff.1
      rw [vertexSurplus] at hb h7 ⊢
      by_cases h : (extremePoints ℝ ((G.val : Face X) : Set E)).ncard = 7
      · have := h7 h; omega
      · omega
  have h1 : 2 * ∑ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
      ∑ σ : AntipodalPairs X 5, pairCharge σ + (Fintype.card (AntipodalPairs X 5) : ℤ) := by
    have h := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ (hσ σ).1
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    simpa using h
  have h2 : ∑ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ +
      ∑ σ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg σ ≤
      ∑ σ : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg σ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun σ _ ↦ (hσ σ).2
  obtain ⟨hq, hxy, -, -, h30, hk, hk2, -, -⟩ := hc.sublevel_ledger hX hfull h5
  have hU := CentralAt.four_mul_chargeSum_sub_eq hX hfull hc h5
  have hS := CentralAt.two_mul_facetSurplus_gap_eq hX hfull hc h5
  have hG := CentralAt.finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  have hB := CentralAt.two_mul_finsum_pairLift_vertexSurplus hX hfull hc h5
  have hN := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd5.ge
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hX hfull h5
  have hV := hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hX hfull)
  rw [← polygonDefect_eq_finsum] at hV
  have hfv1 := hX.fv_one_eq_ncard_extremePoints
  obtain ⟨b, hb⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  simp only [chargeSum, finsum_eq_sum_of_fintype] at hU hS hG hB
  unfold flag04 at hk2
  have hN' : (Nat.card {G : Face X // G.rank = 5} : ℤ) =
      2 * (Fintype.card (AntipodalPairs X 5) : ℤ) := by
    rw [hN, Nat.card_eq_fintype_card]; push_cast; ring
  simp only [fv] at *
  have hb' : (Nat.card {G : Face X // G.rank = 5} : ℤ) = b + b := by exact_mod_cast hb
  omega

end KalaiD5
