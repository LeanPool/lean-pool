/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Recognition.SectionFacet
public import LeanPool.KalaiD5.Rigidity.AntipodalSkeleton
public import LeanPool.KalaiD5.Rigidity.StressDimension
public import LeanPool.KalaiD5.LocalGeometry.StressPrices
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Hanner.Polar
public import LeanPool.KalaiD5.Counting.Coupling
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Recognition.FullProductsResidual
public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RidgeSquarePrice
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.RowSixteenEighteen
public import LeanPool.KalaiD5.Endpoints.SixteenGap
public import LeanPool.KalaiD5.Endpoints.SixteenSlack
public import LeanPool.KalaiD5.Endpoints.SixteenSlackSecond
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope

/-!
# Stress-price sum and full facets for the `(16, 18)` shore

* `CentralAt.two_mul_finsum_pairLift_toricG2_le_or_of_ncard_le_eighteen`: on a shore with at most
  eighteen vertices and no facet of type `Δ₂ × Δ₂`, `2 G_X ≤ U_X + 2` or `τ(X) ≥ 12`;
* `CentralAt.exists_isFullFacet_of_ncard_eq_sixteen_of_fv_five_le_eighteen`: a sixteen-vertex shore
  with at most eighteen facets has a full facet.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

namespace CentralAt

omit [FiniteDimensional ℝ E] in
/-- On a shore with at most eighteen vertices and no facet of
type `Δ₂ × Δ₂`, `2 G_X ≤ U_X + 2`, or `τ(X) ≥ 12`. -/
theorem two_mul_finsum_pairLift_toricG2_le_or_of_ncard_le_eighteen {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    2 * ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π ≤ chargeSum X + 2 ∨
      12 ≤ toricTau X := by
  classical
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  -- (a) the stress price at every facet, with `δ = 0`
  have hF : ∀ G : {G : Face X // G.rank = 5},
      2 * toricG2 ((G.val : Face X) : Set E) -
          2 * (if 3 ≤ toricG2 ((G.val : Face X) : Set E) then (1 : ℤ) else 0) ≤
        charge ((G.val : Face X) : Set E) := by
    intro G
    have hGne : ((G.val : Face X) : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, G.property]; omega
    have hGf : IsFaceOf ((G.val : Face X) : Set E) X := G.val.isFaceOf
    have hGp : PolytopeSet ((G.val : Face X) : Set E) := hGf.polytopeSet hX
    have hr := Face.rank_eq_finrank_vectorSpan_add_one G.val hGne
    have h4 : finrank ℝ (vectorSpan ℝ ((G.val : Face X) : Set E)) = 4 := by
      rw [G.property] at hr; omega
    have hGX : ((G.val : Face X) : Set E) ≠ X :=
      G.val.coe_ne_of_rank_eq_finrank (by rw [G.property, hd]) (by omega)
    have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hGf hGX
    have hv4 : vertexSurplus ((G.val : Face X) : Set E) ≤ 4 := by
      simp only [vertexSurplus]; omega
    have hδ : ¬ (vertexSurplus ((G.val : Face X) : Set E) = 4 ∧
        charge ((G.val : Face X) : Set E) = 0) := fun hvu ↦
      hD G.val G.property ((hGp.vertexSurplus_eq_four_and_charge_eq_zero_iff h4).1 hvu)
    have hp := hGp.charge_stress_price_of_nine h4 hv4
    simp only [hδ, ↓reduceIte] at hp
    linarith
  have hπ : ∀ π : AntipodalPairs X 5,
      2 * pairLift toricG2 toricG2_neg π -
          2 * (if 3 ≤ pairLift toricG2 toricG2_neg π then (1 : ℤ) else 0) ≤ pairCharge π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G => exact hF G
  by_cases hτ : 12 ≤ toricTau X
  · exact Or.inr hτ
  left
  -- (b) at most one node has `g ≥ 3`
  have hone : ∀ π π' : AntipodalPairs X 5, 3 ≤ pairLift toricG2 toricG2_neg π →
      3 ≤ pairLift toricG2 toricG2_neg π' → π = π' := by
    intro π π'
    induction π using Quotient.inductionOn with
    | h F =>
      induction π' using Quotient.inductionOn with
      | h G =>
        intro hF3 hG3
        by_contra hne
        have hGF : ((G.val : Face X) : Set E) ≠ F.val := fun h ↦ hne (Quotient.sound (Or.inl h))
        have hGnF : ((G.val : Face X) : Set E) ≠ -((F.val : Face X) : Set E) :=
          fun h ↦ hne (Quotient.sound (Or.inr h))
        obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hX hc (by omega)
        have h2 := PolytopeSet.two_mul_toricG2_add_toricG2_le_toricTau hX hc hd ha
          (by rw [F.property, hd]) (by rw [G.property, hd]) hGF hGnF
        change 3 ≤ toricG2 ((F.val : Face X) : Set E) at hF3
        change 3 ≤ toricG2 ((G.val : Face X) : Set E) at hG3
        omega
  -- (c) the sum over the nodes
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hcount : (∑ π : AntipodalPairs X 5,
      (if 3 ≤ pairLift toricG2 toricG2_neg π then (1 : ℤ) else 0)) ≤ 1 := by
    rw [Finset.sum_boole]
    have hc1 : (Finset.univ.filter fun π : AntipodalPairs X 5 ↦
        3 ≤ pairLift toricG2 toricG2_neg π).card ≤ 1 :=
      Finset.card_le_one.2 fun π hπ π' hπ' ↦
        hone π π' (Finset.mem_filter.1 hπ).2 (Finset.mem_filter.1 hπ').2
    exact_mod_cast hc1
  have hsum := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hπ π
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [chargeSum, finsum_eq_sum_of_fintype]
  linarith

/-- A sixteen-vertex shore with at most eighteen facets has a
full facet. -/
theorem exists_isFullFacet_of_ncard_eq_sixteen_of_fv_five_le_eighteen {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 ≤ 18) : ∃ F : Face X, IsFullFacet F := by
  by_contra hno
  have hno' : ∀ F : Face X, ¬ IsFullFacet F := fun F hF ↦ hno ⟨F, hF⟩
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  -- every node has `v ≤ 2`
  have hv : ∀ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤ 2 := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      have hGf : IsFaceOf ((G.val : Face X) : Set E) X := G.val.isFaceOf
      have hGX : ((G.val : Face X) : Set E) ≠ X :=
        G.val.coe_ne_of_rank_eq_finrank (by rw [G.property, hd]) (by omega)
      have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hGf hGX
      have hne : 2 * (extremePoints ℝ ((G.val : Face X) : Set E)).ncard ≠
          (extremePoints ℝ X).ncard := fun h ↦
        hno' G.val (isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [G.property,
                                                                                    h5]) h)
      change vertexSurplus ((G.val : Face X) : Set E) ≤ 2
      simp only [vertexSurplus]
      omega
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hsum : ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      2 * (Nat.card (AntipodalPairs X 5) : ℤ) := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    calc ∑ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π
        ≤ ∑ _π : AntipodalPairs X 5, (2 : ℤ) := Finset.sum_le_sum fun π _ ↦ hv π
      _ = 2 * (Fintype.card (AntipodalPairs X 5) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- `2 B_X = 2 k + 56 - f₄(X)`
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hX hfull h5
  have hp := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  obtain ⟨-, -, -, -, -, hk0, hk, -, -⟩ := hc.sublevel_ledger hX hfull h5
  have hn : fv X 1 = 16 := by rw [hX.fv_one_eq_ncard_extremePoints, h16]; rfl
  simp only [flag04, fv] at hk hn hm
  omega

/-- At `s(X) = 243`, an eighteen-vertex shore with sixteen facets,
residual on both sides, has `x(X) = 34`, `x(X°) = 36` and `q = 0`. -/
theorem sixteen_eighteen_profile {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (hm : fv X 5 = 16) (h243 : faceCount X = 243) (hR : ResidualSide X)
    (hR' : ResidualSide (polar X)) :
    excess X = 34 ∧ excess (polar X) = 36 ∧ deficit X = 0 := by
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hfQ := hX.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have e2 : fv (polar X) 2 = fv X 4 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 4) (k := 2) (by omega)
  have h16 : (extremePoints ℝ (polar X)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hsQ : faceCount (polar X) = 243 := by rw [faceCount_polar hX hfull hc]; exact h243
  -- (i) R4 on `X`; R6 and R4 on `Y = X°`
  have hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E),
      ¬ IsPyramid (F : Set E) R a := fun F hF R a ↦ hR.noFullPyramid h5 F hF R a
  have hAQ := hR'.not_combEquiv_three_one hQ hfQ hcQ h5Q hsQ.le
  have hpyrQ : ∀ F : Face (polar X), IsFullFacet F → ∀ (R : Set (Module.Dual ℝ E))
      (a : Module.Dual ℝ E), ¬ IsPyramid (F : Set (Module.Dual ℝ E)) R a :=
    fun F hF R a ↦ hR'.noFullPyramid h5Q F hF R a
  -- (ii) `y ≥ 36`, the ledger at `N = 34`, `q = 0`
  have hy := thirty_six_le_excess_of_ncard_eq_sixteen hQ hfQ hcQ h5Q h16 hAQ hpyrQ
  obtain ⟨hq, hE, -, hy4, -, hk0, -, hT, -⟩ := hc.sublevel_ledger hX hfull h5
  have hn : fv X 1 = 18 := by rw [hX.fv_one_eq_ncard_extremePoints, h18]; rfl
  have hs : (faceCount X : ℤ) = 243 := by exact_mod_cast h243
  have hq0 : deficit X = 0 := by omega
  -- (iii) reduced, `f₁(X) ≤ 62`
  have hx : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  have hred := isReducedShore_of_excess_lt hX hfull hc h5 h18 (by omega)
  have h62 : fv X 2 ≤ 62 := by omega
  -- `t_X = 8`
  have ht : Nat.card (AntipodalPairs X 5) = 8 := by
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
    have := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
    have hm' : (Nat.card {K : Face X // K.rank = 5} : ℤ) = 16 := hm
    omega
  -- (iv) the defect form, with `2 S_X = y`; (v) the identity; (vi) the square budget at `Y`
  have hD := global_price_defect hX hfull hc h5 h18 h62 hred hpyr
  have hS : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      excess (polar X) := by
    rw [show excess (polar X) = 2 * fv (polar X) 2 - 5 * fv (polar X) 1 from rfl, e2, e1]
    exact hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5
  have hVG := polygonDefect_add_finsum_pairLift_toricG2 hX hfull hc h5
  have hτ := toricTau_add_le_excess_sub_of_ncard_eq_sixteen hQ hfQ hcQ h5Q h16 hAQ hpyrQ
  have hG0 := hX.finsum_pairLift_toricG2_nonneg
  have hσ0 : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  have hσQ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs (polar X) 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  have hV0 : 0 ≤ polygonDefect X := by
    have := hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
    rwa [← polygonDefect_eq_finsum] at this
  -- (vii) the source envelope on eight nodes, and the stress gap at `h = 1`
  obtain ⟨hA3, hA2⟩ := source_envelope_of_natCard_le_eight_sourcePairs hX hfull hc h5 h18 ht.le
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hX hfull h5
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hX hfull h5
  have hy36 : excess (polar X) = 36 := by
    rcases Nat.lt_or_ge {π : AntipodalPairs X 5 | IsSourcePair π}.ncard 2 with h1 | h2
    · by_contra hne
      have hy40 : excess (polar X) = 40 := by omega
      have hk : incidenceSurplus X = 0 := by omega
      have hτY : toricTau (polar X) = 8 := by omega
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · have := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hX hfull h5 (by simpa using ha)).1
        omega
      · have := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hX hfull h5 (by simpa using ha)
        rw [← polygonDefect_eq_finsum] at this
        omega
    · have := hA2 h2
      omega
  exact ⟨by omega, hy36, hq0⟩

/-- No eighteen-vertex
shore with sixteen facets and `s(X) = 243` is residual on both sides. -/
theorem false_of_ncard_eq_eighteen_of_fv_five_eq_sixteen_of_faceCount_eq {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (hm : fv X 5 = 16) (h243 : faceCount X = 243)
    (hR : ResidualSide X) (hR' : ResidualSide (polar X)) : False := by
  obtain ⟨hx, hy, -⟩ := sixteen_eighteen_profile hX hfull hc h5 h18 hm h243 hR hR'
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hfQ := hX.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have e5 : fv (polar X) 5 = fv X 1 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 1) (k := 5) (by omega)
  have hn : fv X 1 = 18 := by rw [hX.fv_one_eq_ncard_extremePoints, h18]; rfl
  have h16 : (extremePoints ℝ (polar X)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hmQ : fv (polar X) 5 = 18 := by omega
  have hsQ : faceCount (polar X) = 243 := by rw [faceCount_polar hX hfull hc]; exact h243
  have hAQ := hR'.not_combEquiv_three_one hQ hfQ hcQ h5Q hsQ.le
  have hpyrQ : ∀ F : Face (polar X), IsFullFacet F → ∀ (R : Set (Module.Dual ℝ E))
      (a : Module.Dual ℝ E), ¬ IsPyramid (F : Set (Module.Dual ℝ E)) R a :=
    fun F hF R a ↦ hR'.noFullPyramid h5Q F hF R a
  -- Step 1: `f₁(Y) = 58`, `p_Y = 9`, `2 S_Y = x(X)`, and the gap sums
  have hyQ : excess (polar X) = 2 * fv (polar X) 2 - 5 * fv (polar X) 1 := rfl
  have h58 : fv (polar X) 2 = 58 := by omega
  have hdQ : finrank ℝ (vectorSpan ℝ (polar X)) = 5 := by
    rw [vectorSpan_eq_top_of_core hX.core_polar, finrank_top, h5Q]
  have hpQ := hcQ.natCard_eq_two_mul_natCard_antipodalPairs hQ (k := 5) (by norm_num) hdQ.ge
  have hmQ' : (Nat.card {K : Face (polar X) // K.rank = 5} : ℤ) = 18 := hmQ
  have hSY : 2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift facetSurplus facetSurplus_neg π =
      excess X := hc.two_mul_finsum_pairLift_facetSurplus_polar hX hfull h5
  have hGY := finsum_pairLift_toricG2_polar_eq_toricTau_sub hX hfull hc h5
  have hGY' := finsum_pairLift_toricG2_eq_toricTau_sub hQ hfQ hcQ h5Q
  have hGX := finsum_pairLift_toricG2_eq_toricTau_sub hX hfull hc h5
  obtain ⟨-, -, -, -, -, hk0, hk, hT, -⟩ := hc.sublevel_ledger hX hfull h5
  -- Step 2: the square budget at `Y`
  have hSL := sixteen_slack hQ hfQ hcQ h5Q h16 hAQ
  -- Step 3: a full facet of `Y`
  obtain ⟨F, hF⟩ :=
    exists_isFullFacet_of_ncard_eq_sixteen_of_fv_five_le_eighteen hQ hfQ hcQ h5Q h16 hmQ.le
  -- Step 4: the strict ridge-square price at `Y`
  have hRS := (ridge_square_price_of_fv_five_le_eighteen hQ hfQ hcQ h5Q h16 hmQ.le (by omega)
    hAQ hpyrQ).2 ⟨F, hF⟩ (by omega)
  -- Step 5: the stress gap, `τ(Y) = 0`, `τ(X) = 10`, `V = 0`
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hX hfull h5
  have hV0 : 0 ≤ polygonDefect X := by
    have := hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using h0)
    rwa [← polygonDefect_eq_finsum] at this
  have hτY : toricTau (polar X) = 0 := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simpa using hb
    · have := hc.fourteen_le_coupling_sum_of_toricTau_polar_eq_two hX hfull h5
        (by simpa using hb)
      rw [← polygonDefect_eq_finsum] at this
      omega
  obtain ⟨hτX, hV⟩ := hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hX hfull h5 hτY
  rw [← polygonDefect_eq_finsum] at hV
  -- Step 6: `U_X = 16`, `G_X = 10`
  have hBY := hc.two_mul_finsum_pairLift_vertexSurplus_polar hX hfull h5
  have hGYs := hc.finsum_pairLift_toricG2_polar hX hfull h5
  have hU : chargeSum X = ∑ᶠ π : AntipodalPairs X 5, pairCharge π := rfl
  -- Step 7: `X` is reduced (`x(X) = 34 < 42`), so no facet has type `D`; the stress prices on `X`
  have hred := isReducedShore_of_excess_lt hX hfull hc h5 h18 (by omega)
  rcases two_mul_finsum_pairLift_toricG2_le_or_of_ncard_le_eighteen hX hfull hc h5 h18.le
    (fun F hF ↦ (hred F hF).1) with h | h
  · simp only [flag04, fv] at hk hn hm
    omega
  · omega

end CentralAt

/-- The equality contracts `EqRow 16 18` and `EqRow 18 16`. -/
theorem eqRow_sixteen_eighteen : EqRow 16 18 ∧ EqRow 18 16 := by
  refine ⟨fun {F} _ _ _ {P} hP hfull hc h5 hR h243 hn hm ↦ ?_,
    fun {F} _ _ _ {P} hP hfull hc h5 hR h243 hn hm ↦ ?_⟩
  · -- `(16, 18)`: the eighteen-vertex shore is `X = P°`, with `X° = P°°`
    have h0 := hc.core_zero hP hfull
    have hQ := hP.polytopeSet_polar h0
    have hQfull := hP.fullDim_polar
    have hcQ := centralAt_polar hc
    have h5' : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
    have e1 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    have e5 : fv (polar P) 5 = fv P 1 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
    have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by
      have := hQ.fv_one_eq_ncard_extremePoints; omega
    have h243' : faceCount (polar P) = 243 := by rw [faceCount_polar hP hfull hc]; exact h243
    -- the residual facts for `P°°`, from the residual reduction on the equality branch: `P°°` is
    -- not Hanner
    have hQQ := hQ.polytopeSet_polar (hcQ.core_zero hQ hQfull)
    have h5'' : finrank ℝ (Module.Dual ℝ (Module.Dual ℝ F)) = 5 := by
      rw [Subspace.dual_finrank_eq, h5']
    have hH : ¬ Hanner (polar (polar P)) := by
      rw [hanner_polar_iff hQ (zero_mem_polar P)]
      exact hR.dual.not_hanner h5'
    have hRQQ := (centralAt_polar hcQ).residualSide_of_eq hQQ hQ.fullDim_polar h5''
      (by rw [faceCount_polar hQ hQfull hcQ]; exact h243') hH
    exact hcQ.false_of_ncard_eq_eighteen_of_fv_five_eq_sixteen_of_faceCount_eq hQ hQfull h5' h18
      (by omega) h243' hR.dual hRQQ
  · -- `(18, 16)`: `X = P`
    exact hc.false_of_ncard_eq_eighteen_of_fv_five_eq_sixteen_of_faceCount_eq hP hfull h5
      (by have := hP.fv_one_eq_ncard_extremePoints; omega) hm h243 hR.primal hR.dual

end KalaiD5
