/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.SourceLedger
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.FacetSurplusBounds
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.Recognition.FullProducts
public import LeanPool.KalaiD5.Recognition.SectionFacet
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Eighteen-vertex shores: the ledger, the shore sums and the common potential

Notation: `P` is a full-dimensional polytope
centred at `0` in a five-dimensional space, `Q = polar P`, `n = fv P 1`, `m = fv P 5`, `N = n + m`,
`x = excess P`, `y = excess (polar P)`, `E = x + y`, `k = incidenceSurplus P`,
`V = polygonDefect P`, `r = chargeSum P`, `s = chargeSum (polar P)`. For a shore `X`, `B_X`, `S_X`,
`G_X`, `Z_X` are the sums over the antipodal facet pairs of `pairLift φ` with `φ` the vertex
surplus,
the facet surplus, `g₂^tor` and the flag defect, and `A_X` is the number of source pairs. All
quantities are in `ℤ`.

* `CentralAt.two_hundred_sixty_seven_le_faceCount_of_typeD`: a facet of type
  `Δ₂ × Δ₂` of an eighteen-vertex shore is full, so `s(X) ≥ 267`.
* `CentralAt.two_mul_polygonDefect_eq` (ledger (e)): `2V = 3(E - N + 12) - 4r - 4s`.
* `CentralAt.chargeSum_polar_le_two_mul`, `CentralAt.chargeSum_le_two_mul_polar`
  (ledger (d)): `Z_Q = 2r - s ≥ 0` and `Z_P = 2s - r ≥ 0`.
* `CentralAt.le_four_mul_chargeSum_polar_of_fv_five_eq`,
`CentralAt.le_four_mul_chargeSum_of_fv_one_eq`
  (ledger (c)): `G ≥ 0` on the shore opposite to the eighteen-vertex one.
* `CentralAt.finsum_vertexSurplus_le_four_mul`, `CentralAt.finsum_vertexSurplus_le_two_mul_add`
  (shore sums (a), (b)): `B_X ≤ 4 S_X` and `B_X ≤ 2 S_X + A_X`, summing
  the facet surplus bounds over the nodes, with `2 f₀(F) ≤ f₀(X)` for every facet `F`.
* `CentralAt.common_eighteen_potential_polar`, `CentralAt.common_eighteen_potential`
  (common eighteen-vertex potential): `x + 2E ≥ N + 58` if `m = 18`, and `y + 2E ≥ N + 58` if
  `n = 18`, both under `s(P) ≤ 266`, from the exact identity
  `3(ξ' + 2E - N - 58) = 2 Z_{X'} + D + 6k + 12h + 6 G_X`.
* `strictRow_twentyTwo_eighteen`, `strictRow_eighteen_twentyTwo` the strict rows `(22, 18)` and
  `(18, 22)`.

The orientation `X = Q` uses the polar forms of the pair sums; `polar (polar P)` is never
identified with `P`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-! ### Facets of a shore -/

omit [FiniteDimensional ℝ E] in
/-- A facet (a face of rank `5`) of a polytope is a polytope of dimension `4`. -/
theorem polytopeSet_facet {X : Set E} (hX : PolytopeSet X)
    (G : {G : Face X // G.rank = 5}) :
    PolytopeSet (G.val : Set E) ∧ finrank ℝ (vectorSpan ℝ (G.val : Set E)) = 4 :=
  ⟨G.val.isFaceOf.polytopeSet hX, G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property⟩

omit [FiniteDimensional ℝ E] in
/-- A facet `F` of a full-dimensional polytope `X` centred at `0` in a five-dimensional space has
`2 f₀(F) ≤ f₀(X)` (`two_mul_ncard_extremePoints_le_of_isFaceOf`): `F ≠ X` by dimension. -/
theorem two_mul_ncard_facet_le {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (G : {G : Face X // G.rank = 5}) :
    2 * (extremePoints ℝ (G.val : Set E)).ncard ≤ (extremePoints ℝ X).ncard := by
  refine two_mul_ncard_extremePoints_le_of_isFaceOf hX hc G.val.isFaceOf fun h ↦ ?_
  have h4 := (polytopeSet_facet hX G).2
  rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at h4
  omega

omit [FiniteDimensional ℝ E] in
/-- A sum over the antipodal facet pairs of a function that is nonnegative on every facet is
nonnegative. -/
private theorem finsum_pairLift_nonneg {X : Set E} (φ : Set E → ℤ) (hφ : ∀ Y, φ (-Y) = φ Y)
    (h : ∀ G : {G : Face X // G.rank = 5}, 0 ≤ φ (G.val : Set E)) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift φ hφ π :=
  finsum_nonneg fun π ↦ Quotient.inductionOn π h

omit [FiniteDimensional ℝ E] in
/-- `G_X ≥ 0`: `g₂^tor ≥ 0` on every facet (`PolytopeSet.toricG2_nonneg`). -/
private theorem finsum_pairLift_toricG2_nonneg {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π :=
  finsum_pairLift_nonneg _ _ fun G ↦ by
    obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
    exact hG.toricG2_nonneg (by rw [h4]; norm_num)

omit [FiniteDimensional ℝ E] in
/-- `Z_X ≥ 0`: `z ≥ 0` on every facet (`PolytopeSet.flagDefect_nonneg`). -/
private theorem finsum_pairLift_flagDefect_nonneg {X : Set E} (hX : PolytopeSet X) :
    0 ≤ ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π :=
  finsum_pairLift_nonneg _ _ fun G ↦ by
    obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
    exact hG.flagDefect_nonneg h4

/-- The face numbers of `Q = P°` in terms of those of `P` (rank form). -/
private theorem fv_polar_of_add_eq_six {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {j k : ℕ} (hjk : j + k = 6) :
    fv (polar P) k = fv P j := by
  exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := j) (k := k) (by omega)

/-- The polar `Q = P°` is a full-dimensional polytope centred at `0` in the five-dimensional space
`Module.Dual ℝ E` (`PolytopeSet.polytopeSet_polar`, `PolytopeSet.fullDim_polar`, `centralAt_polar`),
with `f₀(Q) = fv P 5`. -/
private theorem polar_setup {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧
      ((extremePoints ℝ (polar P)).ncard : ℤ) = fv P 5 := by
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  refine ⟨hQ, hP.fullDim_polar, centralAt_polar hc, by rw [Subspace.dual_finrank_eq, h5], ?_⟩
  rw [← hQ.fv_one_eq_ncard_extremePoints]
  exact fv_polar_of_add_eq_six hP hfull hc h5 (by omega)

/-! ### Type `D` on an eighteen-vertex shore -/

/-- **A facet of type `D` on an eighteen-vertex shore**: if `X` is a full-dimensional polytope
centred at `0` in a five-dimensional space with
`18` vertices and a facet `F` of `X` has type `Δ₂ × Δ₂`, then `F` has `9` vertices
(`CombEquiv.signature_typeD`), so it is a full facet
(`isFullFacet_of_two_mul_ncard_extremePoints_eq`) and `s(X) ≥ 267`
(`CentralAt.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two`). -/
theorem two_hundred_sixty_seven_le_faceCount_of_typeD {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) : 267 ≤ faceCount X := by
  obtain ⟨h9, -⟩ := hD.signature_typeD (F.isFaceOf.polytopeSet hX)
    (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF)
  have h9' : (extremePoints ℝ (F : Set E)).ncard = 9 := h9
  exact hc.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two hX hfull
    (isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5]) (by omega)) hD

/-! ### The ledger -/

/-- **Ledger (e)**: `2V = 3(E - N + 12) - 4r - 4s`, from the slack budget
`2r + 2s + V + 6q = 378 - 9N` and `4q = 240 - 5N - E` (`CentralAt.sublevel_ledger` (b), (g)). -/
theorem two_mul_polygonDefect_eq {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * polygonDefect P = 3 * (excess P + excess (polar P) - (fv P 1 + fv P 5) + 12) -
      4 * chargeSum P - 4 * chargeSum (polar P) := by
  obtain ⟨-, hE, -, -, -, -, -, -, hB⟩ := hc.sublevel_ledger hP hfull h5
  linarith

/-- **Ledger (d)**, shore `Q`: `s ≤ 2r`, that is `Z_Q = 2r - s ≥ 0` (the moment
identity `CentralAt.finsum_pairLift_flagDefect_polar` and `z ≥ 0` on every facet of `Q`). -/
theorem chargeSum_polar_le_two_mul {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    chargeSum (polar P) ≤ 2 * chargeSum P := by
  have h := hc.finsum_pairLift_flagDefect_polar hP hfull h5
  have hz := finsum_pairLift_flagDefect_nonneg (polar_setup hP hfull hc h5).1
  simp only [chargeSum]
  linarith

omit [FiniteDimensional ℝ E] in
/-- **Ledger (d)**, shore `P`: `r ≤ 2s`, that is `Z_P = 2s - r ≥ 0` (the moment
identity `CentralAt.finsum_pairLift_flagDefect` and `z ≥ 0` on every facet of `P`). -/
theorem chargeSum_le_two_mul_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    chargeSum P ≤ 2 * chargeSum (polar P) := by
  have h := hc.finsum_pairLift_flagDefect hP hfull h5
  have hz := finsum_pairLift_flagDefect_nonneg hP
  simp only [chargeSum]
  linarith

/-- **Ledger (c)**, `X = Q`: if `m = 18`, then
`4s ≥ 3y - 4N + 98 - 2k`. From `G_P = B_P - 3 S_P + 2s ≥ 0` on the opposite shore `P`, with
`2B_P = f₀₄ - 5m`, `2S_P = y` and `2k = f₀₄ - 4N + 8`. -/
theorem le_four_mul_chargeSum_polar_of_fv_five_eq {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18) :
    3 * excess (polar P) - 4 * (fv P 1 + fv P 5) + 98 - 2 * incidenceSurplus P ≤
      4 * chargeSum (polar P) := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hg := hc.finsum_pairLift_toricG2 hP hfull h5
  have hg0 := finsum_pairLift_toricG2_nonneg hP
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have e1 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS e1 e2 hm ⊢
  linarith

/-- **Ledger (c)**, `X = P`: if `n = 18`, then `4r ≥ 3x - 4N + 98 - 2k`. From
`G_Q = B_Q - 3 S_Q + 2r ≥ 0` on the opposite shore `Q`, with `2B_Q = f₀₄ - 5n`, `2S_Q = x` and
`2k = f₀₄ - 4N + 8`. -/
theorem le_four_mul_chargeSum_of_fv_one_eq {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18) :
    3 * excess P - 4 * (fv P 1 + fv P 5) + 98 - 2 * incidenceSurplus P ≤ 4 * chargeSum P := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hg := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have hg0 := finsum_pairLift_toricG2_nonneg (polar_setup hP hfull hc h5).1
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS hn ⊢
  linarith

/-! ### Shore sums (a), (b) -/

omit [FiniteDimensional ℝ E] in
/-- **Shore sums (a)**: on a full-dimensional polytope `X` centred at `0` in a
five-dimensional space with at most `22` vertices, `B_X ≤ 4 S_X`. Every facet has at most `11`
vertices (`2 f₀(F) ≤ f₀(X)`), so `v ≤ 4e` on it
(`PolytopeSet.vertexSurplus_le_four_mul_facetSurplus`). -/
theorem finsum_vertexSurplus_le_four_mul {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h22 : (extremePoints ℝ X).ncard ≤ 22) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      4 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      4 * pairLift facetSurplus facetSurplus_neg π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
      have := two_mul_ncard_facet_le hX hfull hc h5 G
      exact hG.vertexSurplus_le_four_mul_facetSurplus h4 (by omega)
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ ↦ hπ π

omit [FiniteDimensional ℝ E] in
/-- **Shore sums (b)**: on a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with at most `18` vertices
and no facet of type `Δ₂ × Δ₂`, `B_X ≤ 2 S_X + A_X`, where `A_X` is the number of source pairs.
Every facet has at most `9` vertices, so `v ≤ 2e`, or the facet has type `Δ₃ × Δ₁` and
`(v, e) = (3, 1)` (`PolytopeSet.vertexSurplus_le_two_mul_facetSurplus_or_typeA`); in the second
case the node is a source pair (`isSourcePair_mk_iff`). -/
theorem finsum_vertexSurplus_le_two_mul_add {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    (hD : ∀ F : Face X, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      2 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π ≤
      2 * pairLift facetSurplus facetSurplus_neg π + if IsSourcePair π then 1 else 0 := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      obtain ⟨hG, h4⟩ := polytopeSet_facet hX G
      have := two_mul_ncard_facet_le hX hfull hc h5 G
      rcases hG.vertexSurplus_le_two_mul_facetSurplus_or_typeA h4 (by omega)
          (hD G.val G.property) with
        h | ⟨hA, hv, he⟩
      · have : (0 : ℤ) ≤ if IsSourcePair (Quotient.mk _ G) then 1 else 0 := by split_ifs <;> simp
        change vertexSurplus _ ≤ 2 * facetSurplus _ + _
        omega
      · simp only [(isSourcePair_mk_iff G).2 hA, ↓reduceIte]
        change vertexSurplus _ ≤ 2 * facetSurplus _ + 1
        omega
  have hA : ({π : AntipodalPairs X 5 | IsSourcePair π}.ncard : ℤ) =
      ∑ π : AntipodalPairs X 5, if IsSourcePair π then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [hA, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun π _ ↦ hπ π

/-! ### The common eighteen-vertex potential -/

/-- **The common eighteen-vertex potential**, shore `Q`: if `m = f₀(Q) = 18` and `s(P) ≤ 266`, then
`x + 2E ≥ N + 58`. Exact
identity `3(x + 2E - N - 58) = 2 Z_P + D + 6k + 12h + 6 G_Q`, with `Z_P = 2s - r ≥ 0`,
`D = 4V + 4s - 2r - 12 A_Q ≥ 2 n_E(Q) ≥ 0` (`CentralAt.source_incidence_budget_polar` with all
source pairs), `k ≥ 0`, `h = 2 S_Q + A_Q - B_Q ≥ 0` (`finsum_vertexSurplus_le_two_mul_add`; no facet
of `Q` has type `D`, as `s(Q) = s(P) ≤ 266`) and `G_Q ≥ 0`. -/
theorem common_eighteen_potential_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hm : fv P 5 = 18) (h266 : faceCount P ≤ 266) :
    fv P 1 + fv P 5 + 58 ≤ excess P + 2 * (excess P + excess (polar P)) := by
  obtain ⟨hQ, hfQ, hcQ, h5Q, h18Q⟩ := polar_setup hP hfull hc h5
  have h18 : (extremePoints ℝ (polar P)).ncard = 18 := by omega
  have hnoD : ∀ F : Face (polar P), F.rank = 5 →
      ¬ CombEquiv (F : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2) :=
    fun F hF hD ↦ by
      have := two_hundred_sixty_seven_le_faceCount_of_typeD hQ hfQ hcQ h5Q h18 hF hD
      rw [faceCount_polar hP hfull hc] at this
      omega
  have hh := finsum_vertexSurplus_le_two_mul_add hQ hfQ hcQ h5Q h18.le hnoD
  have hD := source_incidence_budget_polar hP hfull hc h5 hm {π | IsSourcePair π} fun _ h ↦ h
  have hnE : (0 : ℤ) ≤ (typeENodes (polar P)).ncard := Nat.cast_nonneg _
  have hZ := chargeSum_le_two_mul_polar hP hfull hc h5
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  obtain ⟨-, -, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hg := hc.finsum_pairLift_toricG2_polar hP hfull h5
  have hg0 := finsum_pairLift_toricG2_nonneg hQ
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS hm hD hZ hV ⊢
  linarith

/-- **The common eighteen-vertex potential**, shore `P`: if
`n = f₀(P) = 18` and `s(P) ≤ 266`, then `y + 2E ≥ N + 58`. Exact identity
`3(y + 2E - N - 58) = 2 Z_Q + D + 6k + 12h + 6 G_P`, with `Z_Q = 2r - s ≥ 0`,
`D = 4V + 4r - 2s - 12 A_P ≥ 2 n_E(P) ≥ 0` (`CentralAt.source_incidence_budget` with all source
pairs), `k ≥ 0`, `h = 2 S_P + A_P - B_P ≥ 0` (`finsum_vertexSurplus_le_two_mul_add`; no facet of `P`
has type `D`, as `s(P) ≤ 266`) and `G_P ≥ 0`. -/
theorem common_eighteen_potential {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hn : fv P 1 = 18) (h266 : faceCount P ≤ 266) :
    fv P 1 + fv P 5 + 58 ≤ excess (polar P) + 2 * (excess P + excess (polar P)) := by
  have h18 : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hnoD : ∀ F : Face P, F.rank = 5 →
      ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := fun F hF hD ↦ by
    have := two_hundred_sixty_seven_le_faceCount_of_typeD hP hfull hc h5 h18 hF hD
    omega
  have hh := finsum_vertexSurplus_le_two_mul_add hP hfull hc h5 h18.le hnoD
  have hD := source_incidence_budget hP hfull hc h5 hn {π | IsSourcePair π} fun _ h ↦ h
  have hnE : (0 : ℤ) ≤ (typeENodes P).ncard := Nat.cast_nonneg _
  have hZ := chargeSum_polar_le_two_mul hP hfull hc h5
  have hV := two_mul_polygonDefect_eq hP hfull hc h5
  obtain ⟨-, -, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hg := hc.finsum_pairLift_toricG2 hP hfull h5
  have hg0 := finsum_pairLift_toricG2_nonneg hP
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have e1 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, flag04, chargeSum, fv] at hk hg hB hS hn hD hZ hV e1 e2 ⊢
  linarith

end CentralAt

/-! ### The strict rows `(22, 18)` and `(18, 22)` -/

/-- **The strict row `(22, 18)`**: `s(P) ≤ 239` gives `4q ≥ 4`, so `E ≤ 36` for `N = 40`
(`CentralAt.sublevel_ledger`). The potential `x + 2E ≥ 98` (`common_eighteen_potential_polar`) and
`B_P ≤ 4 S_P` on the `22`-vertex shore `P` (`finsum_vertexSurplus_le_four_mul`) with
`2 B_P = 2k + 62`, `2 S_P = y` and `k ≥ 0` give `y ≥ 16`, so `3E ≥ 114 > 108`. The hypothesis
`Residual P` is not used. -/
theorem strictRow_twentyTwo_eighteen : StrictRow 22 18 := by
  intro F _ _ _ P hP hfull hc h5 _ hs hn hm
  obtain ⟨hq, hE, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hpot := hc.common_eighteen_potential_polar hP hfull h5 hm (by omega)
  have h22 : (extremePoints ℝ P).ncard ≤ 22 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have hB4 := CentralAt.finsum_vertexSurplus_le_four_mul hP hfull hc h5 h22
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus hP hfull h5
  have e1 := CentralAt.fv_polar_of_add_eq_six hP hfull hc h5 (j := 4) (k := 2) (by omega)
  have e2 := CentralAt.fv_polar_of_add_eq_six hP hfull hc h5 (j := 5) (k := 1) (by omega)
  simp only [excess, flag04, fv] at hq hE hk hB hS hn hm e1 e2 hpot ⊢
  omega

/-- **The strict row `(18, 22)`**: the polar of `strictRow_twentyTwo_eighteen`. The potential
`y + 2E ≥ 98` (`common_eighteen_potential`) and `B_Q ≤ 4 S_Q` on the `22`-vertex shore `Q = P°`
with `2 B_Q = 2k + 62`, `2 S_Q = x` and `k ≥ 0` give `x ≥ 16`, so `3E ≥ 114 > 108`. The hypothesis
`Residual P` is not used. -/
theorem strictRow_eighteen_twentyTwo : StrictRow 18 22 := by
  intro F _ _ _ P hP hfull hc h5 _ hs hn hm
  obtain ⟨hq, hE, -, -, -, hk0, hk, -⟩ := hc.sublevel_ledger hP hfull h5
  have hpot := hc.common_eighteen_potential hP hfull h5 hn (by omega)
  obtain ⟨hQ, hfQ, hcQ, h5Q, h22Q⟩ := CentralAt.polar_setup hP hfull hc h5
  have h22 : (extremePoints ℝ (polar P)).ncard ≤ 22 := by omega
  have hB4 := CentralAt.finsum_vertexSurplus_le_four_mul hQ hfQ hcQ h5Q h22
  have hB := hc.two_mul_finsum_pairLift_vertexSurplus_polar hP hfull h5
  have hS := hc.two_mul_finsum_pairLift_facetSurplus_polar hP hfull h5
  simp only [excess, flag04, fv] at hq hE hk hB hS hn hm hpot ⊢
  omega

end KalaiD5
