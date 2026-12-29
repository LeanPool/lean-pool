/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.LocalGeometry.LossBound
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound

/-!
# The twenty-vertex preamble

Let `P` be a full-dimensional polytope centred at `0` in a five-dimensional space with
`n = fv P 1 = 20` vertices and `m = fv P 5 = 20` facets, `Q = polar P`. With
`B_P`, `B_Q` the sums of the vertex surplus `v`, `Λ_P`, `Λ_Q` the sums of the loss `λ = 4 e - v`
over the antipodal facet pairs, `x = excess P`, `y = excess (polar P)`, `k = incidenceSurplus P`:

* (a) `vertexSurplus_le_five_of_twenty` (`_polar`): every facet of `P` (of `Q`) has at most ten
  vertices, by `CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`; hence
  `facetLoss_nonneg_of_twenty` (`_polar`), `λ ≥ 0`, by `facetLoss_nonneg`;
* (b) `finsum_pairLift_vertexSurplus_twenty` (`_polar`): `B_P = B_Q = 26 + k`;
* (c) `finsum_pairLift_facetLoss_twenty` (`_polar`): `Λ_P = 2 y - 26 - k`, `Λ_Q = 2 x - 26 - k`;
* (d) `excess_twenty`: `x, y ≥ 16`, `x ≡ y ≡ 0 (mod 4)` and `x + y = 40 - 4 q`.

All quantities are in `ℤ` and no bound on `s(P)` is assumed.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The facet cap (a) -/

namespace CentralAt

/-- Facets of a full-dimensional polytope `X` centred at `0` in dimension five with twenty vertices
have at most ten vertices and nonnegative loss. -/
private theorem facet_cap_of_twenty {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20)
    (F : Face X) (hF : F.rank = 5) :
    vertexSurplus (F : Set E) ≤ 5 ∧ 0 ≤ facetLoss (F : Set E) := by
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hvs : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hr := F.rank_eq_finrank_vectorSpan_add_one hFne
  have hFX : (F : Set E) ≠ X := fun h ↦ by
    rw [h, hvs] at hr
    omega
  have h2 := hc.two_mul_ncard_extremePoints_le_of_isFaceOf (F := (F : Set E)) hX F.isFaceOf hFX
  have hn' := hX.fv_one_eq_ncard_extremePoints
  have hv : vertexSurplus (F : Set E) ≤ 5 := by
    unfold vertexSurplus
    omega
  refine ⟨hv, ?_⟩
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    omega
  exact (F.isFaceOf.polytopeSet hX).facetLoss_nonneg h4 hv

/-- The polar of a full-dimensional polytope with twenty facets has twenty vertices. -/
private theorem fv_polar_one_of_twenty [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 20) :
    fv (polar P) 1 = 20 := by
  rw [← hm]
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)

variable [FiniteDimensional ℝ E] {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- **Twenty preamble (a)**: at `n = 20`, every facet of `P` has at most ten vertices, so
`v ≤ 5`. -/
theorem vertexSurplus_le_five_of_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (_hm : fv P 5 = 20)
    (F : Face P) (hF : F.rank = 5) : vertexSurplus (F : Set E) ≤ 5 :=
  (facet_cap_of_twenty hP hfull hc h5 hn F hF).1

/-- **Twenty preamble (a)**: at `m = 20`, every facet of `Q = P°` has at most ten vertices,
so `v ≤ 5`. -/
theorem vertexSurplus_le_five_of_twenty_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (_hn : fv P 1 = 20) (hm : fv P 5 = 20)
    (G : Face (polar P)) (hG : G.rank = 5) : vertexSurplus (G : Set (Module.Dual ℝ E)) ≤ 5 := by
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact (facet_cap_of_twenty (hP.polytopeSet_polar (hc.core_zero hP hfull)) hP.fullDim_polar
    (centralAt_polar hc) h5' (fv_polar_one_of_twenty hP hfull hc h5 hm) G hG).1

omit [FiniteDimensional ℝ E] in
/-- **Twenty preamble (a)**: `λ ≥ 0` at every facet of `P` when `n = 20`
(`facetLoss_nonneg`). -/
theorem facetLoss_nonneg_of_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (_hm : fv P 5 = 20)
    (F : Face P) (hF : F.rank = 5) : 0 ≤ facetLoss (F : Set E) :=
  (facet_cap_of_twenty hP hfull hc h5 hn F hF).2

/-- **Twenty preamble (a)**: `λ ≥ 0` at every facet of `Q = P°` when `m = 20`
(`facetLoss_nonneg`). -/
theorem facetLoss_nonneg_of_twenty_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (_hn : fv P 1 = 20) (hm : fv P 5 = 20)
    (G : Face (polar P)) (hG : G.rank = 5) : 0 ≤ facetLoss (G : Set (Module.Dual ℝ E)) := by
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact (facet_cap_of_twenty (hP.polytopeSet_polar (hc.core_zero hP hfull)) hP.fullDim_polar
    (centralAt_polar hc) h5' (fv_polar_one_of_twenty hP hfull hc h5 hm) G hG).2

/-! ### The pair sums (b), (c) -/

/-- The face numbers of `Q = P°` in terms of those of `P` (cnt in polarity (d), rank form). -/
private theorem fv_polar_eq (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    {j k : ℕ} (hjk : j + k = 6) (h5 : finrank ℝ E = 5) : fv (polar P) k = fv P j := by
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := j) (k := k) (by omega)

/-- **Twenty preamble (b)**: `B_P = 26 + k`. -/
theorem finsum_pairLift_vertexSurplus_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
      26 + incidenceSurplus P := by
  have h := two_mul_finsum_pairLift_vertexSurplus hP hfull hc h5
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  simp only [incidenceSurplus, flag04, fv] at hn hm hk ⊢
  omega

/-- **Twenty preamble (b)**: `B_Q = 26 + k`. -/
theorem finsum_pairLift_vertexSurplus_twenty_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
      26 + incidenceSurplus P := by
  have h := two_mul_finsum_pairLift_vertexSurplus_polar hP hfull hc h5
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  simp only [incidenceSurplus, flag04, fv] at hn hm hk ⊢
  omega

/-- On the antipodal facet pairs of any polytope, `Λ = 4 Σ e - B`. -/
private theorem finsum_pairLift_facetLoss_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set F}
    (hX : PolytopeSet X) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π =
      4 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π -
        ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π =
      4 * pairLift facetSurplus facetSurplus_neg π - pairLift vertexSurplus vertexSurplus_neg π
        := by
    intro π
    induction π using Quotient.inductionOn with
    | h G => rfl
  simp only [finsum_eq_sum_of_fintype, hπ, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The sum of `pairLift facetLoss` over the antipodal facet pairs of a polytope is nonnegative
when `λ ≥ 0` at every facet. -/
private theorem finsum_pairLift_facetLoss_nonneg {F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Set F} (hX : PolytopeSet X) (h : ∀ G : Face X, G.rank = 5 → 0 ≤ facetLoss (G : Set F)) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift facetLoss facetLoss_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_nonneg fun π _ ↦ ?_
  induction π using Quotient.inductionOn with
  | h G => exact h G.val G.property

/-- **Twenty preamble (c)**: `Λ_P = 2 y - 26 - k`. -/
theorem finsum_pairLift_facetLoss_twenty (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift facetLoss facetLoss_neg π =
      2 * excess (polar P) - 26 - incidenceSurplus P := by
  have h := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have hB := finsum_pairLift_vertexSurplus_twenty hP hfull hc h5 hn hm
  rw [finsum_pairLift_facetLoss_eq hP, hB]
  have e1 := fv_polar_eq hP hfull hc (j := 4) (k := 2) (by omega) h5
  have e2 := fv_polar_eq hP hfull hc (j := 5) (k := 1) (by omega) h5
  simp only [excess, fv] at hm e1 e2 ⊢
  omega

/-- **Twenty preamble (c)**: `Λ_Q = 2 x - 26 - k`. -/
theorem finsum_pairLift_facetLoss_twenty_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetLoss facetLoss_neg π =
      2 * excess P - 26 - incidenceSurplus P := by
  have h := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  have hB := finsum_pairLift_vertexSurplus_twenty_polar hP hfull hc h5 hn hm
  rw [finsum_pairLift_facetLoss_eq (hP.polytopeSet_polar (hc.core_zero hP hfull)), hB]
  simp only [excess, fv] at hn h ⊢
  omega

/-! ### The excesses (d) -/

/-- **Twenty preamble (d)**: at `n = m = 20`, `x, y ≥ 16`, `x ≡ y ≡ 0 (mod 4)` and
`x + y = 40 - 4 q`. -/
theorem excess_twenty (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (hn : fv P 1 = 20) (hm : fv P 5 = 20) :
    16 ≤ excess P ∧ 16 ≤ excess (polar P) ∧ excess P % 4 = 0 ∧ excess (polar P) % 4 = 0 ∧
      excess P + excess (polar P) = 40 - 4 * deficit P := by
  obtain ⟨-, hsum, hx, hy, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hΛP := finsum_pairLift_facetLoss_nonneg hP fun F hF ↦
    facetLoss_nonneg_of_twenty hP hfull hc h5 hn hm F hF
  have hΛQ := finsum_pairLift_facetLoss_nonneg (hP.polytopeSet_polar (hc.core_zero hP hfull))
    fun G hG ↦ facetLoss_nonneg_of_twenty_polar hP hfull hc h5 hn hm G hG
  rw [finsum_pairLift_facetLoss_twenty hP hfull hc h5 hn hm] at hΛP
  rw [finsum_pairLift_facetLoss_twenty_polar hP hfull hc h5 hn hm] at hΛQ
  omega

end CentralAt

end KalaiD5
