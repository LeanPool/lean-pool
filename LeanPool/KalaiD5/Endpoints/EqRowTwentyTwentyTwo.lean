/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.ProductSquarePayment
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SourceLedger
public import LeanPool.KalaiD5.LocalGeometry.SimpleTetrahedron

/-!
# The row `(20, 22)`: no polytope with `s(P) ≤ 243` and vertex–facet pair `{20, 22}`

* `CentralAt.fv_five_ne_twenty_of_fv_one_eq_twentyTwo`: a full-dimensional polytope `P` centred at
  `0` in a five-dimensional space with `s(P) ≤ 243` and `22` vertices does not have `20` facets.
* `CentralAt.fv_one_ne_twenty_of_fv_five_eq_twentyTwo`: the polar form.
* `eqRow_twenty_twentyTwo`: `EqRow 20 22 ∧ EqRow 22 20`.

Route. At `N = 42` the slack budget `2r + 2s + V + 6q = 378 - 9N`
(`CentralAt.sublevel_ledger`) and `r, s, V, q ≥ 0` give `r = s = V = q = 0`, so every facet of `P`
and of `Q = polar P` has charge `0`. On the twenty-vertex shore `Q`, the type-`D` square payment (e)
(`CentralAt.three_mul_ncard_typeD_le_polygonDefect`, with `polygonDefect_polar`) excludes facets of
type `D`; a simple facet with at most eleven vertices and positive stress has type `D`
(`PolytopeSet.combEquiv_typeD_of_toricG2_pos`), so `G_Q ≤ 0`. The gap sums
(`finsum_pairLift_toricG2_eq_toricTau_sub` and its polar form) with
`τ(P) + τ(Q) + V = 4k + 10` give `G_P + G_Q = 10 + 2k`. The ten nodes of `P` have `g ≤ 1`
(`PolytopeSet.toricG2_le_one_of_charge_eq_zero`), so `k = 0` and every node has `g = 1`, hence
type `D` and `v = 4`: `B_P = 40`. The incidence ledger `2 B_P = f₀₄ - 5 f₄`
(`CentralAt.two_mul_finsum_pairLift_vertexSurplus`) with `2k = f₀₄ - 4N + 8` gives `B_P = 30 + k`,
a contradiction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### One facet -/

/-- A facet `G` of a polytope `X` centred at `0` of dimension five is a four-polytope with at most
half the vertices of `X` (`CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`). -/
private theorem facet_facts {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (hd : finrank ℝ (vectorSpan ℝ X) = 5) (G : {G : Face X // G.rank = 5}) :
    PolytopeSet ((G : Face X) : Set E) ∧ finrank ℝ (vectorSpan ℝ ((G : Face X) : Set E)) = 4 ∧
      2 * (extremePoints ℝ ((G : Face X) : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
  ⟨G.val.isFaceOf.polytopeSet hX, Face.finrank_vectorSpan_of_rank_eq_add_one G.val G.property,
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX G.val.isFaceOf
      (G.val.coe_ne_of_rank_eq_finrank (by rw [G.property, hd]) (by omega))⟩

/-- If the charge sum of a polytope `X` centred at `0` of dimension five vanishes, every facet has
charge `0`: the charge of a four-polytope is nonnegative. -/
private theorem charge_eq_zero_of_chargeSum {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (hd : finrank ℝ (vectorSpan ℝ X) = 5) (hr : chargeSum X = 0) (G : Face X) (hG : G.rank = 5) :
    charge (G : Set E) = 0 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hnn : ∀ π ∈ Finset.univ, 0 ≤ pairCharge (π : AntipodalPairs X 5) := fun π _ ↦
    Quotient.inductionOn π fun G ↦
      (facet_facts hX hc hd G).1.charge_nonneg_of_finrank_eq_four (facet_facts hX hc hd G).2.1
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (by rw [← finsum_eq_sum_of_fintype]; exact hr) (Quotient.mk _ ⟨G, hG⟩) (Finset.mem_univ _)

/-! ### The row -/

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- Orientation `(n, m) = (22, 20)`: a full-dimensional
polytope `P` centred at `0` in a five-dimensional space with `s(P) ≤ 243` and `f₀(P) = 22` has
`f₄(P) ≠ 20`. -/
theorem fv_five_ne_twenty_of_fv_one_eq_twentyTwo {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h243 : faceCount P ≤ 243) (hn : fv P 1 = 22) : fv P 5 ≠ 20 := by
  classical
  intro hm
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hcQ := centralAt_polar hc
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hd : finrank ℝ (vectorSpan ℝ P) = 5 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, h5']
  -- the ledger at `N = 42`: `r = s = V = q = 0`
  obtain ⟨hq, -, -, -, -, hk, hk2, hT, hB⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨hr0, hs0⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hV0 : 0 ≤ polygonDefect P := by
    rw [polygonDefect_eq_finsum]
    exact hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
  rw [hn, hm] at hB
  change 0 ≤ chargeSum P at hr0
  change 0 ≤ chargeSum (polar P) at hs0
  have hr : chargeSum P = 0 := by omega
  have hs : chargeSum (polar P) = 0 := by omega
  have hV : polygonDefect P = 0 := by omega
  have huP := charge_eq_zero_of_chargeSum hP hc hd hr
  have huQ := charge_eq_zero_of_chargeSum hQ hcQ hdQ hs
  have hvP : (extremePoints ℝ P).ncard = 22 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hvQ : (extremePoints ℝ (polar P)).ncard = 20 := by
    have e1 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  -- the shore `Q`: no `D` node (type-`D` square payment (e)), so `G_Q ≤ 0`
  have hDQ := hcQ.three_mul_ncard_typeD_le_polygonDefect hQ hP.fullDim_polar h5' hvQ.le huQ
  rw [polygonDefect_polar hP hfull hc h5, hV] at hDQ
  have hfinQ : Finite (AntipodalPairs (polar P) 5) := by
    have := hQ.finite_face
    exact Quotient.finite _
  have hnoD : ∀ π : AntipodalPairs (polar P) 5, ¬ IsTypeDPair π := by
    intro π hπ
    have h1 : {π : AntipodalPairs (polar P) 5 | IsTypeDPair π}.ncard ≠ 0 :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨π, hπ⟩ |>.ne'
    omega
  have : Fintype (AntipodalPairs (polar P) 5) := Fintype.ofFinite _
  have hGQ : ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π ≤ 0 := by
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_nonpos fun π _ ↦ ?_
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk]
      by_contra hg
      obtain ⟨hG, h4, h2⟩ := facet_facts hQ hcQ hdQ G
      exact hnoD _ ((isTypeDPair_mk_iff G).2
        (hG.combEquiv_typeD_of_toricG2_pos h4 (huQ G.val G.property) (by omega) (by omega)).1)
  -- the common stress ledger at `V = 0`: `G_P + G_Q = 10 + 2k`
  have hGP := finsum_pairLift_toricG2_eq_toricTau_sub hP hfull hc h5
  have hGQ' := finsum_pairLift_toricG2_polar_eq_toricTau_sub hP hfull hc h5
  -- the shore `P`: ten nodes with `g ≤ 1`
  have : Finite (AntipodalPairs P 5) := by
    have := hP.finite_face
    exact Quotient.finite _
  have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
  have hcard : (Fintype.card (AntipodalPairs P 5) : ℤ) = 10 := by
    have h := hc.natCard_eq_two_mul_natCard_antipodalPairs hP (k := 5) (by norm_num) hd.ge
    rw [Nat.card_eq_fintype_card (α := AntipodalPairs P 5)] at h
    simp only [fv] at hm
    omega
  have hg1 : ∀ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π ≤ 1 := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk]
      obtain ⟨hG, h4, h2⟩ := facet_facts hP hc hd G
      exact hG.toricG2_le_one_of_charge_eq_zero h4 (huP G.val G.property) (by omega)
  have hsum1 : ∑ π : AntipodalPairs P 5, (1 : ℤ) = 10 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one, hcard]
  -- so `k = 0` and every node has `g = 1`
  rw [finsum_eq_sum_of_fintype] at hGP hGQ hGQ'
  have hle := Finset.sum_nonneg fun π (_ : π ∈ Finset.univ) ↦ sub_nonneg.2 (hg1 π)
  rw [Finset.sum_sub_distrib, hsum1] at hle
  have hk0 : incidenceSurplus P = 0 := by omega
  have hGP10 : ∑ π : AntipodalPairs P 5, (1 - pairLift toricG2 toricG2_neg π) = 0 := by
    rw [Finset.sum_sub_distrib, hsum1]
    omega
  have hgeq : ∀ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = 1 := fun π ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun π (_ : π ∈ Finset.univ) ↦
      sub_nonneg.2 (hg1 π)).1 hGP10 π (Finset.mem_univ _)
    omega
  -- all ten nodes have type `D`, `v = 4`: `B_P = 40`
  have hv4 : ∀ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π = 4 := by
    intro π
    have hπ := hgeq π
    induction π using Quotient.inductionOn with
    | h G =>
      rw [pairLift_mk] at hπ ⊢
      obtain ⟨hG, h4, h2⟩ := facet_facts hP hc hd G
      exact (hG.combEquiv_typeD_of_toricG2_pos h4 (huP G.val G.property) (by omega) (by omega)).2.1
  have hBP : ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π = 40 := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun π _ ↦ hv4 π, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    push_cast [hcard]
  -- the incidence ledger: `B_P = 30 + k`
  have hI := two_mul_finsum_pairLift_vertexSurplus hP hfull hc h5
  rw [hBP] at hI
  simp only [flag04, fv] at hk2 hI hn hm
  omega

/-- Orientation `(n, m) = (20, 22)`: a full-dimensional
polytope `P` centred at `0` in a five-dimensional space with `s(P) ≤ 243` and `f₄(P) = 22` has
`f₀(P) ≠ 20`. The first orientation applied to `polar P`. -/
theorem fv_one_ne_twenty_of_fv_five_eq_twentyTwo {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h243 : faceCount P ≤ 243) (hm : fv P 5 = 22) : fv P 1 ≠ 20 := by
  intro hn
  have h0 := hc.core_zero hP hfull
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : fv (polar P) 1 = fv P 5 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e5 : fv (polar P) 5 = fv P 1 := by
    exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  exact (centralAt_polar hc).fv_five_ne_twenty_of_fv_one_eq_twentyTwo (hP.polytopeSet_polar h0)
    hP.fullDim_polar h5' (by rw [faceCount_polar hP hfull hc]; exact h243) (by omega) (by omega)

end CentralAt

/-- The equality contracts `EqRow 20 22` and `EqRow 22 20`, from the two orientations above. The
residual hypothesis is not used. -/
theorem eqRow_twenty_twentyTwo : EqRow 20 22 ∧ EqRow 22 20 :=
  ⟨fun hP hfull hc h5 _ h243 hn hm ↦
      hc.fv_one_ne_twenty_of_fv_five_eq_twentyTwo hP hfull h5 h243.le hm hn,
    fun hP hfull hc h5 _ h243 hn hm ↦
      hc.fv_five_ne_twenty_of_fv_one_eq_twentyTwo hP hfull h5 h243.le hn hm⟩

end KalaiD5
