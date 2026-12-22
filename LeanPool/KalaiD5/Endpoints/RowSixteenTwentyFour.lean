/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.Recognition.FullProducts
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# The rows `(16, 24)` and `(24, 16)`

## Facets of a sixteen-vertex shore (sixteen facets)

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with `f₀(X) = 16`
and let `F` be a facet of `X` (a face of rank `5`), with signature `(v, u, z, e, g)`.

* (a) `f₀(F) ≤ 8`, that is `v ≤ 3` (`CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`); a step
  inside (b);
* `CentralAt.vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen` (b): either `v ≤ 2u` and
  `v ≤ 2e`, or `F` is a full facet combinatorially equivalent to `Δ₃ × Δ₁`;
* `CentralAt.vertexSurplus_le_of_ncard_eq_sixteen` (c): if `s(X) ≤ 239`, then `v ≤ 2u` and
  `v ≤ 2e`, since a full facet of type `Δ₃ × Δ₁` forces `243 ≤ s(X)`
  (`CentralAt.two_hundred_forty_three_le_faceCount_of_combEquiv_three_one`).

* Equality form: `CentralAt.vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA` replaces
  `h239` by the only fact it supplies, no full facet of type `Δ₃ × Δ₁`; (c) is derived from it.

Clause (d) is not a separate declaration: consumers apply (c) to `X = P` or to `X = polar P`.

Route (proof of (b)). If `u = 0`, then `f₀(F) ≤ 8 ≤ 10` and
`PolytopeSet.combEquiv_of_charge_eq_zero`
gives type `Δ₄` (`v = 0 = e`), `Δ₃ × Δ₁` (`v = 3`, `e = 1`, and `2 f₀(F) = 16 = f₀(X)` makes `F`
full by `CentralAt.isFullFacet_of_two_mul_ncard_extremePoints_eq`) or `Δ₂ × Δ₂` (`9` vertices,
excluded). If `u ≥ 1` and `v ≤ 2`, then `v ≤ 2 ≤ 2u`, and `e = 0` would give `5 = 4 + 1` facets and
`v = 0`. If `u = 1` and `v = 3`, `PolytopeSet.signature_of_charge_eq_one` gives `v ≤ 2`. If `u ≥ 2`
and `v = 3`, the identity `g = v - 3e + z + u` and `4g ≤ 2u + v² - 3v` give `e ≥ 2`. All counts
with a subtraction are in `ℤ`.

## Excess bounds on a sixteen-vertex shore (sixteen excess)

Write `B_X`, `S_X`, `G_X` for the sums over the antipodal facet pairs `σ : AntipodalPairs X 5` of
`pairLift φ hφ σ`, with `φ` the vertex surplus `v`, the facet surplus `e` and `g₂^tor`; `x`, `y`
are `excess P`, `excess (polar P)`, `r`, `s` are `chargeSum P`, `chargeSum (polar P)`, and `V` is
`polygonDefect P`.

* (a) `CentralAt.three_mul_excess_polar_sub_eq` and `CentralAt.three_mul_excess_sub_eq`: the exact
  identities `3 (y - N + 12) = 2V + 2 (G_Q + 2s - B_Q)` and `3 (x - N + 12) = 2V + 2 (G_P + 2r -
  B_P)`,
  with no face-count hypothesis;
* (b) `CentralAt.finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen`: if `f₀(X) = 16` and
  `s(X) ≤ 239`, then `B_X ≤ 2 S_X` and `B_X ≤ G_X + 2 U_X`, summing the facet bounds of (c) of
  sixteen facets and `g ≥ 0`;
* (c) `CentralAt.excess_bounds_of_facets_eq_sixteen`: if `s(P) ≤ 239` and `m = 16`, then
  `56 - n ≤ 2x` and `N - 12 ≤ y`, from (b) at `X = polar P`;
* (d) `CentralAt.excess_bounds_of_vertices_eq_sixteen`: if `s(P) ≤ 239` and `n = 16`, then
  `56 - m ≤ 2y` and `N - 12 ≤ x`, from (b) at `X = P`.

Equality forms use `CentralAt.finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA`
in (b), `CentralAt.excess_bounds_of_facets_eq_sixteen_of_noFullA` (c) and
`CentralAt.excess_bounds_of_vertices_eq_sixteen_of_noFullA` (d) replace `s ≤ 239` by the hypothesis
that no full facet (of `polar P` in (c)) has type `Δ₃ × Δ₁`; (b), (c), (d) above are derived from
them.

No double polar is identified with `P`: (c) uses only the polar form of the pair sums.

## The rows (row sixteen twentyfour)

`strictRow_twentyFour_sixteen : StrictRow 24 16` and `strictRow_sixteen_twentyFour : StrictRow 16
24`.
By `CentralAt.sublevel_ledger` (a), (b), `q ≥ 1` and `x + y ≤ 36`, while (c), resp. (d), gives
`x + y ≥ 44`. The `Residual P` hypothesis is not used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- **Facets of a sixteen-vertex shore** (sixteen facets (b), with (a) as a step): for a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with `16` vertices and a
facet `F` of `X`, either `v ≤ 2u` and `v ≤ 2e`, or `F` is a full facet of type `Δ₃ × Δ₁`. -/
theorem vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5) :
    (vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) ∧
        vertexSurplus (F : Set E) ≤ 2 * facetSurplus (F : Set E)) ∨
      (IsFullFacet F ∧ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) := by
  have hFne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hFf : IsFaceOf (F : Set E) X := F.isFaceOf
  have hFp : PolytopeSet (F : Set E) := hFf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    omega
  have hFP : (F : Set E) ≠ X := fun h ↦ by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at this
    omega
  -- (a): `f₀(F) ≤ 8`
  have hB := two_mul_ncard_extremePoints_le_of_isFaceOf hX hc hFf hFP
  rw [h16] at hB
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have hz0 := hFp.flagDefect_nonneg h4
  have he0 := hFp.facetSurplus_nonneg h4
  have hid := hFp.toricG2_eq_of_finrank_eq_four h4
  have hbd := hFp.four_mul_toricG2_le_of_finrank_eq_four h4
  have hvle : vertexSurplus (F : Set E) ≤ 3 := by simp only [vertexSurplus]; omega
  by_cases hu : charge (F : Set E) = 0
  · -- `u = 0`: the types `S`, `A`, `D`
    rcases hFp.combEquiv_of_charge_eq_zero h4 hu (by omega) with hS | hA | hD
    · obtain ⟨-, hv, -, -, he, -⟩ := hS.signature_simplex hFp h4
      exact Or.inl ⟨by omega, by omega⟩
    · obtain ⟨h8, -⟩ := hA.signature_typeA hFp h4
      refine Or.inr ⟨?_, hA⟩
      exact isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5])
        (by omega)
    · obtain ⟨h9, -⟩ := hD.signature_typeD hFp h4
      omega
  · left
    have hu1 : 1 ≤ charge (F : Set E) := by omega
    by_cases hv3 : vertexSurplus (F : Set E) = 3
    · by_cases hu2 : charge (F : Set E) = 1
      · obtain ⟨-, -, hv | hv⟩ := hFp.signature_of_charge_eq_one h4 hu2 (by omega) <;> omega
      · rw [hv3] at hbd hid
        norm_num at hbd
        omega
    · refine ⟨by omega, ?_⟩
      by_cases hv0' : vertexSurplus (F : Set E) = 0
      · omega
      · have hf1 : facetSurplus (F : Set E) ≠ 0 := fun he ↦ by
          have := hFp.ncard_extremePoints_of_natCard_facets_eq_add_one hFne h4
            (by simp only [facetSurplus] at he; omega)
          simp only [vertexSurplus] at hv0'
          omega
        omega

/-- **Facets of a sixteen-vertex shore, equality form** (sixteen facets (c)): sibling of
`vertexSurplus_le_of_ncard_eq_sixteen` in which `h239 : faceCount X ≤ 239` is replaced by the only
fact it supplies, namely that no full facet of `X` is combinatorially equivalent to `Δ₃ × Δ₁`.
The non-equality form is derived from this one. -/
theorem vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5)
    (hA : ∀ G : Face X, IsFullFacet G →
      ¬ CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) ∧
      vertexSurplus (F : Set E) ≤ 2 * facetSurplus (F : Set E) := by
  rcases vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull hc h5 h16 hF with
    h | ⟨hfF, hT⟩
  · exact h
  · exact absurd hT (hA F hfF)

/-- **Facets of a sixteen-vertex shore** (sixteen facets (c)): if moreover `s(X) ≤ 239`, every
facet `F` of `X` satisfies `v ≤ 2u` and `v ≤ 2e`. The second alternative of (b), a full facet of
type `Δ₃ × Δ₁`, would give `243 ≤ s(X)`. Derived from the sibling
`vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA`, with `hA` discharged from `h239`. -/
theorem vertexSurplus_le_of_ncard_eq_sixteen [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5)
    (h239 : faceCount X ≤ 239) :
    vertexSurplus (F : Set E) ≤ 2 * charge (F : Set E) ∧
      vertexSurplus (F : Set E) ≤ 2 * facetSurplus (F : Set E) := by
  refine vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA hX hfull hc h5 h16 hF fun G hG hT ↦ ?_
  have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hc hG hT
  omega

/-! ### Excess bounds (sixteen excess) -/

/-- The face numbers of `Q = P°` in terms of those of `P` (cnt in polarity (d), rank form). -/
private theorem fv_polar_of_add_eq_six [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {j k : ℕ} (hjk : j + k = 6) :
    fv (polar P) k = fv P j := by
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := j) (k := k) (by omega)

/-- `V ≥ 0` for the polygon defect (cnt V (b)). -/
private theorem polygonDefect_nonneg [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : 0 ≤ polygonDefect P :=
  hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)

/-- **Exact potential for `Q`** (sixteen excess (a)): in `ℤ`,
`3 (y - N + 12) = 2 V + 2 (G_Q + 2 s - B_Q)`, with `y = excess (polar P)`, `N = f₀ + f₄`,
`V = polygonDefect P`, `s = chargeSum (polar P)` and `B_Q`, `G_Q` the pair sums of the vertex
surplus and of `g₂^tor` over the antipodal facet pairs of `polar P`. No face-count hypothesis. -/
theorem three_mul_excess_polar_sub_eq [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    3 * (excess (polar P) - (fv P 1 + fv P 5) + 12) =
      2 * polygonDefect P +
        2 * (∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg σ +
          2 * chargeSum (polar P) -
          ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg σ) := by
  have hE := (hc.excess_eq_deficit hP hfull h5).2
  have hB := hc.slack_budget hP hfull h5
  have hg := finsum_pairLift_toricG2_polar hP hfull hc h5
  have hx := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  change _ = _ - _ + 2 * chargeSum P at hg
  simp only [excess, fv, polygonDefect, chargeSum] at hg hB hE ⊢
  linarith

/-- **Exact potential for `P`** (sixteen excess (a)): in `ℤ`,
`3 (x - N + 12) = 2 V + 2 (G_P + 2 r - B_P)`, with `x = excess P`, `r = chargeSum P` and `B_P`,
`G_P` the pair sums of the vertex surplus and of `g₂^tor` over the antipodal facet pairs of `P`.
The identity uses `2 Σ_{P/±} e = 2 f₃ - 5 f₄ = y` (`natCard_rank_polar` at `(4, 2)` and `(5,
1)`). -/
theorem three_mul_excess_sub_eq [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    3 * (excess P - (fv P 1 + fv P 5) + 12) =
      2 * polygonDefect P +
        2 * (∑ᶠ σ : AntipodalPairs P 5, pairLift toricG2 toricG2_neg σ + 2 * chargeSum P -
          ∑ᶠ σ : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg σ) := by
  have hE := (hc.excess_eq_deficit hP hfull h5).2
  have hB := hc.slack_budget hP hfull h5
  have hg := finsum_pairLift_toricG2 hP hfull hc h5
  have hy := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have e1 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
  change _ = _ - _ + 2 * chargeSum (polar P) at hg
  simp only [excess, fv, polygonDefect, chargeSum] at hg hB hE e1 e2 ⊢
  linarith

/-- **Node sums for a sixteen-vertex shore, equality form** (sixteen excess (b)): sibling of
`finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen` in which `h239 : faceCount X ≤ 239` is
replaced by the only fact it supplies, namely that no full facet of `X` is combinatorially
equivalent to `Δ₃ × Δ₁`. The conclusion is the same: `B_X ≤ 2 S_X` and `B_X ≤ G_X + 2 U_X`. -/
theorem finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
    (hA : ∀ G : Face X, IsFullFacet G →
      ¬ CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
        2 * ∑ᶠ σ : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg σ ∧
      ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
        ∑ᶠ σ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg σ + 2 * chargeSum X := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hσ : ∀ σ : AntipodalPairs X 5,
      pairLift vertexSurplus vertexSurplus_neg σ ≤ 2 * pairLift facetSurplus facetSurplus_neg σ ∧
        pairLift vertexSurplus vertexSurplus_neg σ ≤
          pairLift toricG2 toricG2_neg σ + 2 * pairCharge σ := by
    intro σ
    induction σ using Quotient.inductionOn with
    | h G =>
      obtain ⟨hu, he⟩ := vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA hX hfull hc h5 h16 G.2 hA
      have hFp : PolytopeSet (G.1 : Set E) := G.1.isFaceOf.polytopeSet hX
      have hg := hFp.toricG2_nonneg (by
        rw [G.1.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.2]
        norm_num)
      exact ⟨he, by change vertexSurplus _ ≤ toricG2 _ + 2 * charge _; omega⟩
  simp only [chargeSum, finsum_eq_sum_of_fintype]
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ ↦ (hσ σ).1
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ (hσ σ).2

/-- **Node sums for a sixteen-vertex shore** (sixteen excess (b)): let `X` be a
full-dimensional polytope centred at `0` in a five-dimensional space with `f₀(X) = 16` and
`s(X) ≤ 239`. Then `B_X ≤ 2 S_X` and `B_X ≤ G_X + 2 U_X`, the sums over the antipodal facet pairs
of the vertex surplus, the facet surplus, `g₂^tor` and the charge. Each pair satisfies `v ≤ 2e`
and `v ≤ 2u` (`vertexSurplus_le_of_ncard_eq_sixteen`) and `g ≥ 0`. Derived from the sibling
`finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA`, with `hA` discharged from
`h239`. -/
theorem finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h239 : faceCount X ≤ 239) :
    ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
        2 * ∑ᶠ σ : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg σ ∧
      ∑ᶠ σ : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg σ ≤
        ∑ᶠ σ : AntipodalPairs X 5, pairLift toricG2 toricG2_neg σ + 2 * chargeSum X := by
  refine finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA hX hfull hc h5 h16
    fun G hG hT ↦ ?_
  have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hc hG hT
  omega

/-- **`Q` has sixteen vertices, equality form** (sixteen excess (c)): sibling of
`excess_bounds_of_facets_eq_sixteen` in which `h239 : faceCount P ≤ 239` is replaced by the only
fact it supplies, no full facet of `polar P` of type `Δ₃ × Δ₁` (`hA` on `polar P`). -/
theorem excess_bounds_of_facets_eq_sixteen_of_noFullA [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hA : ∀ G : Face (polar P), IsFullFacet G →
      ¬ CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1))
    (hm : fv P 5 = 16) :
    56 - fv P 1 ≤ 2 * excess P ∧ fv P 1 + fv P 5 - 12 ≤ excess (polar P) := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h16 : (extremePoints ℝ (polar P)).ncard = 16 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    have h2 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
    omega
  obtain ⟨hB1, hB2⟩ := finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA hQ
    hP.fullDim_polar (centralAt_polar hc) h5' h16 hA
  have hB := two_mul_finsum_pairLift_vertexSurplus_polar hP hfull hc h5
  have hx := two_mul_finsum_pairLift_facetSurplus_polar hP hfull hc h5
  have hA := three_mul_excess_polar_sub_eq hP hfull hc h5
  have hV := polygonDefect_nonneg hP hfull hc h5
  have hk := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  simp only [excess, fv] at hA hm hV ⊢
  refine ⟨by linarith, by linarith⟩

/-- **`Q` has sixteen vertices** (sixteen excess (c)): if `s(P) ≤ 239` and `m = f₄ = 16`,
then `56 - n ≤ 2x` and `N - 12 ≤ y`, where `n = f₀`, `N = n + m`, `x = excess P` and
`y = excess (polar P)`. Node sums (b) at `X = polar P`; no double polar is identified with `P`.
Derived from the sibling `excess_bounds_of_facets_eq_sixteen_of_noFullA`, with `hA` on `polar P`
discharged from `h239` via `faceCount_polar`. -/
theorem excess_bounds_of_facets_eq_sixteen [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h239 : faceCount P ≤ 239) (hm : fv P 5 = 16) :
    56 - fv P 1 ≤ 2 * excess P ∧ fv P 1 + fv P 5 - 12 ≤ excess (polar P) := by
  refine excess_bounds_of_facets_eq_sixteen_of_noFullA hP hfull hc h5 (fun G hG hT ↦ ?_) hm
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hQ hP.fullDim_polar
    (centralAt_polar hc) hG hT
  rw [faceCount_polar hP hfull hc] at this
  omega

/-- **`P` has sixteen vertices, equality form** (sixteen excess (d)): sibling of
`excess_bounds_of_vertices_eq_sixteen` in which `h239 : faceCount P ≤ 239` is replaced by the only
fact it supplies, no full facet of `P` of type `Δ₃ × Δ₁` (`hA` on `P`). -/
theorem excess_bounds_of_vertices_eq_sixteen_of_noFullA [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hA : ∀ F : Face P, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hn : fv P 1 = 16) :
    56 - fv P 5 ≤ 2 * excess (polar P) ∧ fv P 1 + fv P 5 - 12 ≤ excess P := by
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have h1 := hP.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨hB1, hB2⟩ :=
    finsum_pairLift_vertexSurplus_le_of_ncard_eq_sixteen_of_noFullA hP hfull hc h5 h16 hA
  have hB := two_mul_finsum_pairLift_vertexSurplus hP hfull hc h5
  have hy := two_mul_finsum_pairLift_facetSurplus hP hfull hc h5
  have hA := three_mul_excess_sub_eq hP hfull hc h5
  have hV := polygonDefect_nonneg hP hfull hc h5
  have hk := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  have e1 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, fv] at hA hn hV e1 e2 ⊢
  refine ⟨by linarith, by linarith⟩

/-- **`P` has sixteen vertices** (sixteen excess (d)): if `s(P) ≤ 239` and `n = f₀ = 16`,
then `56 - m ≤ 2y` and `N - 12 ≤ x`, where `m = f₄`, `N = n + m`, `x = excess P` and
`y = excess (polar P)`. Node sums (b) at `X = P`, and `2 Σ_{P/±} e = y` by rank duality. Derived
from the sibling `excess_bounds_of_vertices_eq_sixteen_of_noFullA`, with `hA` discharged from
`h239`. -/
theorem excess_bounds_of_vertices_eq_sixteen [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (h239 : faceCount P ≤ 239) (hn : fv P 1 = 16) :
    56 - fv P 5 ≤ 2 * excess (polar P) ∧ fv P 1 + fv P 5 - 12 ≤ excess P := by
  refine excess_bounds_of_vertices_eq_sixteen_of_noFullA hP hfull hc h5 (fun F hF hT ↦ ?_) hn
  have := two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hP hfull hc hF hT
  omega

end CentralAt

/-! ### The rows (row sixteen twentyfour) -/

/-- **The row `(24, 16)`** (row sixteen twentyfour): `StrictRow 24 16`. With `N = 40`,
`x + y = 40 - 4q ≤ 36` (`CentralAt.sublevel_ledger`, as `q ≥ 1`), while
`CentralAt.excess_bounds_of_facets_eq_sixteen` gives `2x ≥ 32` and `y ≥ 28`. The hypothesis
`Residual P` is not used. -/
theorem strictRow_twentyFour_sixteen : StrictRow 24 16 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨h1, h2⟩ := hc.excess_bounds_of_facets_eq_sixteen hP hfull h5 h239 hm
  omega

/-- **The row `(16, 24)`** (row sixteen twentyfour): `StrictRow 16 24`. With `N = 40`,
`x + y = 40 - 4q ≤ 36` (`CentralAt.sublevel_ledger`, as `q ≥ 1`), while
`CentralAt.excess_bounds_of_vertices_eq_sixteen` gives `2y ≥ 32` and `x ≥ 28`. The hypothesis
`Residual P` is not used. -/
theorem strictRow_sixteen_twentyFour : StrictRow 16 24 := by
  intro F _ _ _ P hP hfull hc h5 _hR h239 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  obtain ⟨h1, h2⟩ := hc.excess_bounds_of_vertices_eq_sixteen hP hfull h5 h239 hn
  omega

end KalaiD5
