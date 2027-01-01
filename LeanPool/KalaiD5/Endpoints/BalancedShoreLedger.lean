/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Endpoints.ChargedFacetPrices
public import LeanPool.KalaiD5.Endpoints.ChargedNodeSums
public import LeanPool.KalaiD5.Endpoints.FourSources
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.ReducedShoreFloors
public import LeanPool.KalaiD5.Endpoints.RowFourteen
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SourceEnvelope
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv

/-!
# The balanced shore ledger of the `(18, 18)` equality remainder

For a centred five-polytope `X` with `f₀ = f₄ = 18`, `x(X) = x(X°) = 30`, no full pyramidal facet
and `U_X ≤ U_X°`, the lemma gives `A_X ∈ {1, 2}`, no node with `v = 0`, `V = 4 A_X - 2`,
`τ(X) = 4`, `G_X = 5 - A_X`, and the three charged sums `∑ ε = 1`, `∑ d = 1`, `∑ ℓ = A_X`.

* `arith_balanced_shore` (private): the integer core, Steps 0-4 of the proof; every hypothesis is
  named after the lemma that supplies it.
* `polar_shore_numbers` (private): the polar of a centred full-dimensional polytope and its
  vertex and ridge numbers (a restatement of the private shore helper of
  `RowEighteenEighteen.lean` under a new name).
* `balanced_shore_ledger`: the lemma, Step 0 from `CentralAt.sublevel_ledger` and the pair sums,
  Step 1 from `CentralAt.global_price` and the three price identities, Step 2 from the source
  envelope and the stress gap, then the integer core.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The integer core of `balanced_shore_ledger`, Steps 0-4, for a shore `X`
with `U_X = r ≤ s = U_X°`: `B, S, G` and `B', S', G'` are the node sums of `X` and `X°`,
`τ = τ(X)`, `τ' = τ(X°)`, `A = A_X`, `t = t_X`, `σ = σ_X`, `I₁, I₂, I₃` the three charged sums of
the charged facet prices (d), and `Eps, L, D` the charged sums of `ε, ℓ, d`. -/
private theorem arith_balanced_shore {k f04 V r s B B' S S' G G' A t σ τ τ' I₁ I₂ I₃ Eps L D : ℤ}
    (sublevel_ledger_e : 0 ≤ k ∧ 2 * k = f04 - 4 * 36 + 8)
    (sublevel_ledger_f : τ + τ' + V = 4 * k + 10)
    (sublevel_ledger_g : 2 * r + 2 * s + V = 378 - 9 * 36)
    (orientation : r ≤ s)
    (polygonDefect_nonneg : 0 ≤ V)
    (two_mul_finsum_pairLift_vertexSurplus : 2 * B = f04 - 5 * 18 ∧ 2 * B' = f04 - 5 * 18)
    (two_mul_finsum_pairLift_facetSurplus : 2 * S = 30 ∧ 2 * S' = 30)
    (finsum_pairLift_toricG2 : G = B - 3 * S + 2 * s ∧ G' = B' - 3 * S' + 2 * r)
    (finsum_pairLift_toricG2_nonneg : 0 ≤ G')
    (finsum_pairLift_toricG2_eq_toricTau_sub : G = τ - k)
    (natCard_antipodalPairs : t = 9)
    (simplexNodes_nonneg : 0 ≤ σ)
    (global_price : S + B - 2 * r - t + σ ≤ 3 * A)
    (source_envelope_three_mul : A ≤ 4 ∧ (2 ≤ A → 3 * A ≤ V))
    (source_envelope_four_mul : 3 ≤ A → 4 * A ≤ V)
    (stress_gap : τ = 2 → 14 ≤ V + τ + τ')
    (global_price_eq : I₁ = 3 * A - (S + B - 2 * r - t + σ))
    (incidence_stress_price_eq : I₂ = 3 * A - (B + G - 2 * r))
    (facet_count_price_eq : I₃ = A - (B - S - t + σ))
    (sum_eps : 2 * Eps = I₁ + I₃) (sum_ell : L = I₂ - Eps) (sum_d : D = I₃ - Eps)
    (ell_nonneg : 0 ≤ L) :
    (A = 1 ∨ A = 2) ∧ r = 14 - A ∧ s = 14 - A ∧ k = A - 1 ∧ σ = 0 ∧ V = 4 * A - 2 ∧
      τ = 4 ∧ G = 5 - A ∧ Eps = 1 ∧ D = 1 ∧ L = A := by
  obtain ⟨hk0, hk⟩ := sublevel_ledger_e
  obtain ⟨hA4, hA2⟩ := source_envelope_three_mul
  obtain ⟨hB, hB'⟩ := two_mul_finsum_pairLift_vertexSurplus
  obtain ⟨hS, hS'⟩ := two_mul_finsum_pairLift_facetSurplus
  obtain ⟨hG, hG'⟩ := finsum_pairLift_toricG2
  -- Step 3, `A ∈ {3, 4}`: `V ≥ 4A`, the price, and `G_X° ≥ 0` with `r ≤ s`
  have hA3 : ¬ 3 ≤ A := fun h3 ↦ by
    have := source_envelope_four_mul h3
    omega
  -- Step 3, `A = 0`: the price gives `r ≥ 15`, against `r ≤ s` and `V ≥ 0`
  rcases (by omega : A = 1 ∨ A = 2) with rfl | rfl
  · -- Step 4, `A = 1`: `r = 13`, `k = σ = 0`; `∑ ℓ ≥ 0` is `r ≥ G + 8`, so `s = 13`
    omega
  · -- Step 4, `A = 2`: `V ≥ 6`, so `r = s = 12`, `V = 6`, `k + σ ≤ 1`; the stress gap excludes
    -- `k = 0`
    have hV := hA2 le_rfl
    have hk1 : k ≠ 0 := fun hk0' ↦ by
      have := stress_gap (by omega)
      omega
    omega

variable [FiniteDimensional ℝ E]

/-- The polar of a centred full-dimensional polytope in a five-dimensional space is a
full-dimensional polytope whose vertex and ridge numbers are the facet and ridge numbers of the
polytope. -/
private theorem polar_shore_numbers {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)

omit [FiniteDimensional ℝ E] in
/-- The three charged node sums are linear in the node sums: with `ε = u + 1 - v`,
`d = e - u`, `ℓ = u - 1 - g`, `2 ∑ ε = ∑ (2u + 1 - e - v) + ∑ (e + 1 - v)`, `∑ ℓ = ∑ (2u - v - g)
- ∑ ε`
and `∑ d = ∑ (e + 1 - v) - ∑ ε`, the sums being over the charged nodes. -/
private theorem charged_sums_linear {X : Set E} (hX : PolytopeSet X) :
    2 * ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) =
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π + 1 -
        pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π
        else 0) +
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
        pairLift vertexSurplus vertexSurplus_neg π else 0) ∧
    ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π - 1 - pairLift toricG2 toricG2_neg π else 0) =
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then 2 * pairCharge π -
        pairLift vertexSurplus vertexSurplus_neg π - pairLift toricG2 toricG2_neg π else 0) -
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) ∧
    ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π - pairCharge π else 0) =
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π + 1 -
        pairLift vertexSurplus vertexSurplus_neg π else 0) -
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_congr rfl fun π _ ↦ ?_, Finset.sum_congr rfl fun π _ ↦ ?_,
    Finset.sum_congr rfl fun π _ ↦ ?_⟩ <;> split_ifs <;> ring

/-- **The balanced shore ledger**: let `X` be a centred full-dimensional
five-polytope with eighteen vertices and eighteen facets, `x(X) = x(X°) = 30`, no full pyramidal
facet and `U_X ≤ U_X°`. Then the number `A_X` of source pairs is `1` or `2`, no node has `v = 0`
(`σ_X = 0`), `V = 4 A_X - 2`, `τ(X) = 4`, `G_X = 5 - A_X`, and the sums over the charged nodes of
`ε = u + 1 - v`, `d = e - u` and `ℓ = u - 1 - g` are `1`, `1` and `A_X`. -/
theorem balanced_shore_ledger {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hn : fv X 1 = 18) (hm : fv X 5 = 18) (hx : excess X = 30) (hy : excess (polar X) = 30)
    (hrs : chargeSum X ≤ chargeSum (polar X)) :
    (({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) = 1 ∨
        ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) = 2) ∧
      Nat.card {π : AntipodalPairs X 5 // pairLift vertexSurplus vertexSurplus_neg π = 0} = 0 ∧
      polygonDefect X = 4 * ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) - 2 ∧
      toricTau X = 4 ∧
      ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
        5 - ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) ∧
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π + 1 - pairLift vertexSurplus vertexSurplus_neg π else 0) = 1 ∧
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairLift facetSurplus facetSurplus_neg π - pairCharge π else 0) = 1 ∧
      ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
        pairCharge π - 1 - pairLift toricG2 toricG2_neg π else 0) =
        ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  -- Step 0: the ledger of `X`
  obtain ⟨hq, hE, -, -, -, hk0, hk, hT, hslack⟩ := hc.sublevel_ledger hX hfull h5
  obtain ⟨hQ, e1, e2⟩ := polar_shore_numbers hX hfull hc h5
  have hx' : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  have hy' : excess (polar X) = 2 * fv (polar X) 2 - 5 * fv (polar X) 1 := rfl
  have h18 : (extremePoints ℝ X).ncard = 18 := by
    have := hX.fv_one_eq_ncard_extremePoints
    omega
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have ht := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num) hd.ge
  have ht' : 2 * (Nat.card (AntipodalPairs X 5) : ℤ) = 18 := by
    have : fv X 5 = ((Nat.card {K : Face X // K.rank = 5} : ℕ) : ℤ) := rfl
    rw [ht] at this
    push_cast at this
    omega
  have hBP : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 X - 5 * fv X 5 := hc.two_mul_finsum_pairLift_vertexSurplus hX hfull h5
  have hBQ : 2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 X - 5 * fv X 1 := hc.two_mul_finsum_pairLift_vertexSurplus_polar hX hfull h5
  have hSP : 2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      2 * fv X 4 - 5 * fv X 5 := hc.two_mul_finsum_pairLift_facetSurplus hX hfull h5
  have hSQ : 2 * ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift facetSurplus facetSurplus_neg π =
      excess X := hc.two_mul_finsum_pairLift_facetSurplus_polar hX hfull h5
  have hGP := hc.finsum_pairLift_toricG2 hX hfull h5
  have hGQ := hc.finsum_pairLift_toricG2_polar hX hfull h5
  rw [← chargeSum] at hGP hGQ
  have hGτ := hc.finsum_pairLift_toricG2_eq_toricTau_sub hX hfull h5
  have hV0 : 0 ≤ polygonDefect X := by
    rw [polygonDefect_eq_finsum]
    exact hX.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hX hfull)
  -- Step 1: the prices
  have hred : IsReducedShore X := isReducedShore_of_excess_lt hX hfull hc h5 h18 (by omega)
  have hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun F hF ↦ (hred F hF).1
  have hpr := global_price hX hfull hc h5 h18 (by omega) hred hpyr
  have hσ : (0 : ℤ) ≤ (Nat.card {π : AntipodalPairs X 5 //
      pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) := Nat.cast_nonneg _
  have hI1 := global_price_eq hX hfull hc h5 h18.le hD
  have hI2 := incidence_stress_price_eq hX hfull hc h5 h18.le hD
  have hI3 := facet_count_price_eq hX hfull hc h5 h18.le hD
  obtain ⟨hs1, hs2, hs3⟩ := charged_sums_linear hX
  have hL0 : 0 ≤ ∑ᶠ π : AntipodalPairs X 5, (if 0 < pairCharge π then
      pairCharge π - 1 - pairLift toricG2 toricG2_neg π else 0) := by
    refine finsum_nonneg fun π ↦ ?_
    split_ifs with hu
    · induction π using Quotient.inductionOn with
      | h G =>
        rw [pairCharge_eq_pairLift, pairLift_mk] at hu
        rw [pairCharge_eq_pairLift, pairLift_mk, pairLift_mk]
        have := charged_facet_prices hX hfull hc h5 h18 (by omega) hred hpyr G.property hu
        omega
    · exact le_rfl
  -- Step 2: the envelope and the stress gap
  have ht9 : Nat.card (AntipodalPairs X 5) ≤ 9 := by omega
  obtain ⟨hA4, hA2, -⟩ := source_envelope_three_mul_sourcePairs hX hfull hc h5 h18 ht9
  have hA4' := source_envelope_four_mul_sourcePairs hX hfull hc h5 h18 ht9
  have hgap := fun h : toricTau X = 2 ↦ hc.fourteen_le_coupling_sum_of_toricTau_eq_two hX hfull h5 h
  rw [← polygonDefect_eq_finsum] at hgap
  have hGQ0 := hQ.finsum_pairLift_toricG2_nonneg
  -- the integer core
  obtain ⟨hA, -, -, -, hσ0, hV, hτ, hG, hEps, hDd, hL⟩ :=
    arith_balanced_shore (k := incidenceSurplus X) (f04 := flag04 X) (V := polygonDefect X)
      (r := chargeSum X) (s := chargeSum (polar X))
      (B := ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π)
      (B' := ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift vertexSurplus vertexSurplus_neg π)
      (S := ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π)
      (S' := ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift facetSurplus facetSurplus_neg π)
      (G := ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π)
      (G' := ∑ᶠ π : AntipodalPairs (polar X) 5, pairLift toricG2 toricG2_neg π)
      (A := ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ))
      (t := (Nat.card (AntipodalPairs X 5) : ℤ))
      (σ := (Nat.card {π : AntipodalPairs X 5 //
        pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ))
      (τ := toricTau X) (τ' := toricTau (polar X))
      (sublevel_ledger_e := ⟨hk0, by omega⟩)
      (sublevel_ledger_f := hT)
      (sublevel_ledger_g := by omega)
      (orientation := hrs)
      (polygonDefect_nonneg := hV0)
      (two_mul_finsum_pairLift_vertexSurplus := ⟨by omega, by omega⟩)
      (two_mul_finsum_pairLift_facetSurplus := ⟨by omega, by omega⟩)
      (finsum_pairLift_toricG2 := ⟨hGP, hGQ⟩)
      (finsum_pairLift_toricG2_nonneg := hGQ0)
      (finsum_pairLift_toricG2_eq_toricTau_sub := hGτ)
      (natCard_antipodalPairs := by omega)
      (simplexNodes_nonneg := hσ)
      (global_price := hpr)
      (source_envelope_three_mul := ⟨by exact_mod_cast hA4, fun h ↦ hA2 (by exact_mod_cast h)⟩)
      (source_envelope_four_mul := fun h ↦ hA4' (by exact_mod_cast h))
      (stress_gap := hgap)
      (global_price_eq := hI1) (incidence_stress_price_eq := hI2)
      (facet_count_price_eq := hI3)
      (sum_eps := hs1) (sum_ell := hs2) (sum_d := hs3)
      (ell_nonneg := hL0)
  exact ⟨hA, by exact_mod_cast hσ0, hV, hτ, hG, hEps, hDd, hL⟩

end CentralAt

end KalaiD5
