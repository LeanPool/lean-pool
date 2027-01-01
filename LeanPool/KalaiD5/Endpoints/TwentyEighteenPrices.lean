/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs
public import LeanPool.KalaiD5.Endpoints.ShoreLocalPrices
public import LeanPool.KalaiD5.Endpoints.SourceLedger
public import LeanPool.KalaiD5.Endpoints.SourceMatching
public import LeanPool.KalaiD5.Endpoints.SourcePath
public import LeanPool.KalaiD5.Endpoints.SourceSlots

/-!
# The charge cap and the matching payment at `N ≥ 38`

For a centrally symmetric five-dimensional polytope `P` with `s(P) ≤ 243` and `N = f₀(P) + f₀(P°)
≥ 38`, in `ℤ`:

* (a) every facet of `P` and every facet of `P°` has charge at most `6`
  (`charge_le_six_of_thirty_eight_le`);
* (b) if a shore `X ∈ {P, P°}` has eighteen vertices, with `X'` the other shore, then
  `2 S_X + 2 k + 82 - N ≤ 3 ξ'` (`resource_sum_polar` for `X = P°`, `resource_sum` for `X = P`);
* if `V < 16` and `𝒜` is a set of source pairs of an eighteen-vertex shore `X`, then
  `6 A + n_E(X) ≤ V + 2 S_X - S_X'` (`source_matching_payment` for `X = P`,
  `source_matching_payment_polar` for `X = P°`), from the one-shore form
  `source_matching_payment_of_shore`, where `4S - 2R` is written `3S - Z_X`.

`polar (polar P)` is never identified with `P`. The proofs collect the ingredients and
close with `omega` or `linarith`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- The polar setup: `polar P` is a full-dimensional polytope centred at `0` in a five-dimensional
space, and rank duality gives its vertex and ridge numbers. -/
private theorem polar_shore_te {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 ∧
      fv (polar P) 5 = fv P 1 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, hP.fullDim_polar, centralAt_polar hc,
    by rw [Subspace.dual_finrank_eq, h5], ?_, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)

/-- The polygon defect `V` is nonnegative (cnt V). -/
private theorem polygonDefect_nonneg_te {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 0 ≤ polygonDefect P := by
  rw [polygonDefect_eq_finsum]
  exact hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)

/-- **Thirty eight resource (a)**: at `N ≥ 38` and `s(P) ≤ 243`, every facet of `P` and of
`P°` has charge at most `6`. -/
theorem charge_le_six_of_thirty_eight_le {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hN : 38 ≤ fv P 1 + fv P 5) :
    (∀ F : Face P, F.rank = 5 → charge (F : Set E) ≤ 6) ∧
      ∀ G : Face (polar P), G.rank = 5 → charge (G : Set (Module.Dual ℝ E)) ≤ 6 := by
  obtain ⟨hq, -, -, -, -, -, -, -, hslack⟩ := hc.sublevel_ledger hP hfull h5
  have hV := polygonDefect_nonneg_te hP hfull hc h5
  have hZQ := chargeSum_polar_le_two_mul hP hfull hc h5
  have hZP := chargeSum_le_two_mul_polar hP hfull hc h5
  refine ⟨fun F hF ↦ ?_, fun G hG ↦ ?_⟩
  · have h : 2 * charge (F : Set E) ≤ chargeSum (polar P) :=
      two_mul_pairLift_charge_le hP hfull hc h5 (Quotient.mk _ ⟨F, hF⟩)
    omega
  · have h : 2 * charge (G : Set (Module.Dual ℝ E)) ≤ chargeSum P :=
      two_mul_pairLift_charge_polar_le hP hfull hc h5 (Quotient.mk _ ⟨G, hG⟩)
    omega

/-- **Thirty eight resource (b)**, shore `P°` with eighteen vertices:
`2s + 2k + 82 - N ≤ 3x`. -/
theorem resource_sum_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hN : 38 ≤ fv P 1 + fv P 5) (hm : fv P 5 = 18) :
    2 * chargeSum (polar P) + 2 * incidenceSurplus P + 82 - (fv P 1 + fv P 5) ≤
      3 * excess P := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, -, -⟩ := polar_shore_te hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hD : ∀ F : Face (polar P), F.rank = 5 →
      ¬ CombEquiv (F : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2) :=
    fun F hF hD ↦ by
      have := two_hundred_sixty_seven_le_faceCount_of_typeD hQ hfQ hcQ h5Q h18 hF hD
      rw [faceCount_polar_eq hP (hc.core_zero hP hfull)] at this
      omega
  have hu := (charge_le_six_of_thirty_eight_le hP hfull hc h5 h243 hN).2
  have h := chargeSum_add_finsum_vertexSurplus_le_three_mul hQ hfQ hcQ h5Q h18.le hD
    fun F hF ↦ (hu F hF).trans (by norm_num)
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hB : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 1 := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS : 2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π =
      excess P := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  omega

/-- **Thirty eight resource (b)**, shore `P` with eighteen vertices:
`2r + 2k + 82 - N ≤ 3y`. -/
theorem resource_sum {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P ≤ 243)
    (hN : 38 ≤ fv P 1 + fv P 5) (hn : fv P 1 = 18) :
    2 * chargeSum P + 2 * incidenceSurplus P + 82 - (fv P 1 + fv P 5) ≤
      3 * excess (polar P) := by
  obtain ⟨-, -, -, -, e1, e2, -⟩ := polar_shore_te hP hfull hc h5
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hD : ∀ F : Face P, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun F hF hD ↦ by
    have := two_hundred_sixty_seven_le_faceCount_of_typeD hP hfull hc h5 h18 hF hD
    omega
  have hu := (charge_le_six_of_thirty_eight_le hP hfull hc h5 h243 hN).1
  have h := chargeSum_add_finsum_vertexSurplus_le_three_mul hP hfull hc h5 h18.le hD
    fun F hF ↦ (hu F hF).trans (by norm_num)
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hB : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
      flag04 P - 5 * fv P 5 := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hS : 2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
      2 * fv P 4 - 5 * fv P 5 := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have hy : excess (polar P) = 2 * fv (polar P) 2 - 5 * fv (polar P) 1 := rfl
  omega

/-- **Source matching payment**, one shore: if `V < 16`, then
`12 A + 2 n_E ≤ 2V + 4S - 2R`, the moment `4S - 2R` written as `3S - Z_X`. -/
theorem source_matching_payment_of_shore {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hV : polygonDefect X < 16) :
    12 * (𝒜.ncard : ℤ) + 2 * ((typeENodes X).ncard : ℤ) ≤ 2 * polygonDefect X +
      (3 * chargeSum X - ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π) := by
  have h1 := source_ledger_matching hX hfull hc h5 h18 h𝒜
    (isSourceMatching_of_polygonDefect_lt_sixteen hX hfull hc h5 h18 h𝒜 hV)
  obtain ⟨-, h2, -⟩ := source_ledger hX hfull hc h5 h18 h𝒜
  have h3 := two_mul_ncard_selectedQP_add_le hX hfull hc h5 h18 h𝒜
  split_ifs at h1 <;> linarith

/-- **Source matching payment**, shore `P`: `6A + n_E ≤ V + 2r - s` if `V < 16`. -/
theorem source_matching_payment {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18)
    (𝒜 : Set (AntipodalPairs P 5)) (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hV : polygonDefect P < 16) :
    6 * (𝒜.ncard : ℤ) + ((typeENodes P).ncard : ℤ) ≤
      polygonDefect P + 2 * chargeSum P - chargeSum (polar P) := by
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h := source_matching_payment_of_shore hP hfull hc h5 h18 h𝒜 hV
  rw [hc.finsum_pairLift_flagDefect hP hfull h5] at h
  simp only [chargeSum] at h ⊢
  linarith

/-- **Source matching payment**, shore `P°`: `6A + n_E ≤ V + 2s - r` if `V < 16`. -/
theorem source_matching_payment_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18)
    (𝒜 : Set (AntipodalPairs (polar P) 5)) (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hV : polygonDefect P < 16) :
    6 * (𝒜.ncard : ℤ) + ((typeENodes (polar P)).ncard : ℤ) ≤
      polygonDefect P + 2 * chargeSum (polar P) - chargeSum P := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, e1, -, -⟩ := polar_shore_te hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hVQ := polygonDefect_polar hP hfull hc h5
  have h := source_matching_payment_of_shore hQ hfQ hcQ h5Q h18 h𝒜 (by rw [hVQ]; exact hV)
  rw [hc.finsum_pairLift_flagDefect_polar hP hfull h5, hVQ] at h
  simp only [chargeSum] at h ⊢
  linarith

end CentralAt

end KalaiD5
