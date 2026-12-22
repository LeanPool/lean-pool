/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Hanner.Decomp
public import LeanPool.KalaiD5.Recognition.FacetEightyOne
public import LeanPool.KalaiD5.Recognition.FullJoin
public import LeanPool.KalaiD5.Recognition.SectionFacet
public import LeanPool.KalaiD5.Recognition.Stanley
public import LeanPool.KalaiD5.Recognition.TwelveVertices

/-!
# The residual regime

`ResidualSide X` collects, for `X = P` or `X = P°`, the geometric facts that the recognition
theorems give once `P` is excluded from every recognized case:
* R1 `vertices`: at least fourteen vertices;
* R2 `excess_ne`: the graph excess `x(X) = 2 f₁ - 5 f₀` is nonzero;
* R3 `noSegment`: no segment factor (`NoSegmentFactor`);
* R4 `noFullJoin`: no full facet is a nontrivial join (in particular no full pyramid,
  `ResidualSide.noFullPyramid`);
* R5 `facetCap`: every facet has at most `79` nonempty faces;
* R7 `noFactor`: `X` is no internal product or free sum of two positive-dimensional polytopes in
  complementary subspaces.

`ResidualSide.not_hanner`: in dimension five a residual side is
not Hanner, by `HannerIn.exists_decomp_of_two_le_finrank` and field R7.

`Residual P` is the conjunction of the residual facts for both sides, `P` and `P°`.

* `CentralAt.residualSide_of_faceCount_le`, `CentralAt.residual_of_strict`:
  a centred centrally symmetric five-polytope with `s(P) ≤ 239` is
  residual. Each field contradicts the bound `243 ≤ s(X)` of a recognition theorem.
* `CentralAt.residualSide_of_eq`, `CentralAt.residual_of_eq`:
  a centred centrally symmetric five-polytope with `s(P) = 243` that is not Hanner is residual.
  Each field fails only in a recognized case, where the Hanner form of the recognition theorem
  makes `X` Hanner; the polar side uses `faceCount_polar` and `hanner_polar_iff`.

`Residual P` is a conclusion, never a hypothesis of a public target.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Definitions -/

/-- `X` has no segment factor (see the segment-split and prism-split lemmas): no vertex `x`
admits a functional `φ` with `φ x = 1` that vanishes on every vertex other than `±x`. This is the
intrinsic form of "`CubeSection.coordSet v = ∅` for antipodal representatives `v`"
(`NoSegmentFactor.coordSet_eq_empty`). -/
def NoSegmentFactor (X : Set E) : Prop :=
  ∀ x ∈ extremePoints ℝ X, ∀ φ : Module.Dual ℝ E, φ x = 1 →
    ∃ y ∈ extremePoints ℝ X, y ≠ x ∧ y ≠ -x ∧ φ y ≠ 0

/-- The bridge to the consumers of `CubeSection.coordSet` (`IsAntipodalReps.faceCount_eq_three_mul`,
`CentralAt.faceCount_eq_three_mul_of_mem_coordSet_polar`, `CentralAt.hanner_of_mem_coordSet_polar`):
without a segment factor, `J_v = ∅` for every family `v` of antipodal representatives, with any
`DecidableEq` instance. -/
theorem NoSegmentFactor.coordSet_eq_empty {X : Set E} (h : NoSegmentFactor X) {ι : Type*}
    [DecidableEq ι] {v : ι → E} (hv : IsAntipodalReps X v) : CubeSection.coordSet v = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨φ, hφ⟩ := CubeSection.mem_coordSet_iff_exists_dual.1 hi
  have hxi : v i ∈ extremePoints ℝ X := by
    rw [hv.extremePoints_eq]; exact Or.inl ⟨i, rfl⟩
  obtain ⟨y, hy, hyx, hyx', hφy⟩ := h (v i) hxi φ (by simpa using hφ i)
  rw [hv.extremePoints_eq] at hy
  rcases hy with ⟨j, rfl⟩ | ⟨j, hj⟩
  · have hji : j ≠ i := fun hji => hyx (by rw [hji])
    exact hφy (by simpa [Pi.single_apply, hji] using hφ j)
  · have hy' : y = -v j := by rw [hj, neg_neg]
    have hji : j ≠ i := fun hji => hyx' (by rw [hy', hji])
    exact hφy (by rw [hy', map_neg]; simpa [Pi.single_apply, hji] using hφ j)

/-- The one-sided residual facts (fields R1–R5 and R7), for `X = P` or `X = P°`. Each
field is a geometric statement about `X`, proved in the strict branch by
`CentralAt.residualSide_of_faceCount_le`. -/
structure ResidualSide (X : Set E) : Prop where
  /-- R1: at least fourteen vertices. Ten vertices: `CentralAt.hannerIn_of_ncard_extremePoints_eq`;
  twelve: `CentralAt.two_hundred_forty_three_le_faceCount_of_ncard_eq_twelve`. -/
  vertices : 14 ≤ fv X 1
  /-- R2: the graph is not simple, `x(X) ≠ 0`
  (`CentralAt.two_hundred_forty_three_le_faceCount_of_two_mul_edges_eq`). -/
  excess_ne : excess X ≠ 0
  /-- R3: no segment factor (`IsAntipodalReps.faceCount_eq_three_mul`, with
  `CentralAt.eighty_one_le_faceCount_of_finrank_eq_four`). -/
  noSegment : NoSegmentFactor X
  /-- R4: no full facet is a nontrivial join `conv (F₁ ∪ F₂)` with `dim F₁ + dim F₂ = 3`
  (`CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_join`). -/
  noFullJoin : ∀ F : Face X, IsFullFacet F → ∀ F₁ F₂ : Set E, PolytopeSet F₁ → PolytopeSet F₂ →
    (F : Set E) = convexHull ℝ (F₁ ∪ F₂) →
    finrank ℝ (vectorSpan ℝ F₁) + finrank ℝ (vectorSpan ℝ F₂) ≠ 3
  /-- R5: every facet has at most `79` nonempty faces
  (`CentralAt.eighty_one_add_le_faceCount_of_isFaceOf` with
  `CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`). -/
  facetCap : ∀ F : Face X, F.rank = 5 → faceCount (F : Set E) ≤ 79
  /-- R7: `X` is no internal product `A + B` and no free sum `conv (A ∪ B)` of polytopes in
  complementary nonzero subspaces (`CentralAt.factor_of_isCompl`). -/
  noFactor : ∀ V W : Submodule ℝ E, IsCompl V W → V ≠ ⊥ → W ≠ ⊥ → ∀ A B : Set E,
    PolytopeSet A → PolytopeSet B → A ⊆ (V : Set E) → B ⊆ (W : Set E) →
    X ≠ A + B ∧ X ≠ convexHull ℝ (A ∪ B)

/-- The residual regime of `P`: the residual facts for `P` and for its polar `P°`.
It is constructed by `CentralAt.residual_of_strict` (from `s(P) ≤ 239`) and
`CentralAt.residual_of_eq` (from `s(P) = 243` and `¬ Hanner P`). -/
structure Residual (P : Set E) : Prop where
  /-- The residual facts for `P`. -/
  primal : ResidualSide P
  /-- The residual facts for the polar `P°`. -/
  dual : ResidualSide (polar P)

/-- R4 in pyramid form: in dimension five, no full facet of a
residual side is a pyramid. The pyramid `conv ({a} ∪ R)` is a join with `dim {a} + dim R = 3`. -/
theorem ResidualSide.noFullPyramid [FiniteDimensional ℝ E] {X : Set E} (h : ResidualSide X)
    (h5 : finrank ℝ E = 5) (F : Face X) (hF : IsFullFacet F) (R : Set E) (a : E) :
    ¬ IsPyramid (F : Set E) R a := by
  intro hpyr
  have hF12 : (F : Set E) = convexHull ℝ ({a} ∪ R) := by
    rw [← insert_eq]
    exact hpyr.eq_convexHull
  have hFne : (F : Set E).Nonempty := by
    rw [hF12]
    exact (singleton_nonempty a).mono (subset_union_left.trans (subset_convexHull ℝ _))
  have hr := F.rank_eq_finrank_vectorSpan_add_one hFne
  rw [hF.1, h5] at hr
  have hR : R.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [hF12, union_empty, convexHull_singleton, vectorSpan_singleton, finrank_bot] at hr
    omega
  rw [hpyr.finrank_vectorSpan hR] at hr
  refine h.noFullJoin F hF {a} R ⟨{a}, by simp⟩ hpyr.polytopeSet hF12 ?_
  rw [vectorSpan_singleton, finrank_bot]
  omega

/-- **A residual side is not Hanner**. In dimension five, a
residual side `X` is not a geometric Hanner polytope: by `HannerIn.exists_decomp_of_two_le_finrank`
a Hanner polytope is a product or free sum of polytopes in complementary nonzero subspaces,
which field R7 (`noFactor`) excludes. -/
theorem ResidualSide.not_hanner {X : Set E} (h : ResidualSide X) (h5 : finrank ℝ E = 5) :
    ¬ Hanner X := by
  intro hX
  obtain ⟨V₁, V₂, A₁, A₂, hd, hs, h₁, h₂, hA₁, hA₂, hX12⟩ :=
    HannerIn.exists_decomp_of_two_le_finrank hX (by rw [finrank_top, h5]; norm_num)
  obtain ⟨hne₁, hne₂⟩ := h.noFactor V₁ V₂ ⟨hd, codisjoint_iff.2 hs⟩ h₁ h₂ A₁ A₂
    hA₁.polytopeSet hA₂.polytopeSet hA₁.subset hA₂.subset
  rcases hX12 with hX12 | hX12
  · exact hne₁ hX12
  · exact hne₂ hX12

/-! ### The strict branch -/

/-- A segment factor gives a coordinate functional of antipodal representatives: if a vertex `x`
has `φ x = 1` and `φ` vanishes on the other vertices `≠ ±x`, then for representatives `v` some
`ψ = ±φ` satisfies `ψ (v j) = δᵢⱼ`. -/
private theorem IsAntipodalReps.exists_dual_of_not_noSegmentFactor {X : Set E} {ι : Type*}
    [DecidableEq ι] {v : ι → E} (hv : IsAntipodalReps X v) (h : ¬ NoSegmentFactor X) :
    ∃ i, ∃ ψ : Module.Dual ℝ E, ∀ j, ψ (v j) = (Pi.single i 1 : ι → ℝ) j := by
  simp only [NoSegmentFactor, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨x, hx, φ, hφx, hφ⟩ := h
  -- `φ (v j) = 0` for every representative `v j ≠ ±x`
  have hφj : ∀ j, v j ≠ x → v j ≠ -x → φ (v j) = 0 := fun j h₁ h₂ ↦
    hφ (v j) (by rw [hv.extremePoints_eq]; exact Or.inl ⟨j, rfl⟩) h₁ h₂
  have hne : ∀ i j, j ≠ i → v j ≠ v i ∧ v j ≠ -v i := fun i j hji ↦
    ⟨fun h ↦ hji (hv.injective h), fun h ↦ hv.disjoint.ne_of_mem ⟨j, rfl⟩
      (show v j ∈ -range v by rw [h, mem_neg, neg_neg]; exact ⟨i, rfl⟩) rfl⟩
  rw [hv.extremePoints_eq] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
  · refine ⟨i, φ, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hφx
    · rw [Pi.single_eq_of_ne hji]
      exact hφj j (hne i j hji).1 (hne i j hji).2
  · obtain rfl : x = -v i := by rw [hi, neg_neg]
    refine ⟨i, -φ, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hφx
    · rw [Pi.single_eq_of_ne hji, LinearMap.neg_apply, neg_eq_zero]
      exact hφj j (hne i j hji).2 (by rw [neg_neg]; exact (hne i j hji).1)

variable [FiniteDimensional ℝ E]

/-- R3 in the strict branch: a segment factor of a centred centrally
symmetric five-polytope gives `s(X) = 3 s(R)` for the four-dimensional slice `R = X ∩ ker φ`,
and `81 ≤ s(R)`. -/
private theorem CentralAt.two_hundred_forty_three_le_faceCount_of_not_noSegmentFactor {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h : ¬ NoSegmentFactor X) : 243 ≤ faceCount X := by
  classical
  have hX0 : X ≠ {0} := by
    rintro rfl
    have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [extremePoints_singleton, ncard_singleton] at h10
    omega
  obtain ⟨S, -, hv⟩ := hc.exists_isAntipodalReps hX hX0
  obtain ⟨i, φ, hφ⟩ := hv.exists_dual_of_not_noSegmentFactor h
  have hp : φ (i : E) = 1 := by simpa using hφ i
  have hR := hv.polytopeSet_preimage_ker hX hφ
  have hRc : CentralAt 0 ((LinearMap.ker φ).subtype ⁻¹' X) :=
    IsAntipodalReps.centralAt_preimage_ker hc
  have hRfull : FullDim ((LinearMap.ker φ).subtype ⁻¹' X) :=
    IsAntipodalReps.fullDim_preimage_ker hX hc hfull
  have h4 : finrank ℝ (LinearMap.ker φ) = 4 := by
    have := IsAntipodalReps.finrank_ker_add_one (v := ((↑) : S → E)) hp
    omega
  have hs := hv.faceCount_eq_three_mul hX hc hfull hφ hp
  have hle := hRc.eighty_one_le_faceCount_of_finrank_eq_four hR hRfull h4
  omega

/-- **Strict-branch residual, one side**. A full-dimensional
polytope `X` centred at `0` in a five-dimensional space with `s(X) ≤ 239` satisfies the residual
facts: each field fails only in a recognized case, where a recognition theorem gives
`243 ≤ s(X)`. -/
theorem CentralAt.residualSide_of_faceCount_le {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h239 : faceCount X ≤ 239) : ResidualSide X := by
  have hvs : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hf0 := hX.fv_one_eq_ncard_extremePoints
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- R1: `f₀` is even and at least `10`; `f₀ = 10` is the cross-polytope,
    -- `f₀ = 12` by the twelve-vertex recognition theorem
    have heven := hc.even_natCard_rank (k := 1) le_rfl (by omega)
    rw [hX.natCard_rank_eq_one] at heven
    have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [h5] at h10
    have hne10 : (extremePoints ℝ X).ncard ≠ 10 := fun hn ↦ by
      have hH := hc.hannerIn_of_ncard_extremePoints_eq hX hfull.nonempty (by omega)
      have hspan : Submodule.span ℝ X = ⊤ := by
        refine eq_top_iff.2 fun x _ ↦ ?_
        obtain ⟨t, ht, htx⟩ := hc.core_zero hX hfull x
        have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
        rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
      have hs := hH.faceCount_eq
      rw [hspan, finrank_top, h5] at hs
      omega
    have hne12 : (extremePoints ℝ X).ncard ≠ 12 := fun hn ↦ by
      have := hc.two_hundred_forty_three_le_faceCount_of_ncard_eq_twelve hX hfull h5 hn
      omega
    obtain ⟨k, hk⟩ := heven
    rw [hf0]
    omega
  · -- R2: `x(X) = 0` is the simple branch
    intro hx
    have h := hc.two_hundred_forty_three_le_faceCount_of_two_mul_edges_eq hX hfull h5 (by
      rw [← hX.natCard_rank_eq_one]
      unfold excess fv at hx
      omega)
    omega
  · -- R3: a segment factor triples the face count of a four-dimensional slice
    by_contra h
    have := hc.two_hundred_forty_three_le_faceCount_of_not_noSegmentFactor hX hfull h5 h
    omega
  · -- R4: a full facet join makes `X` a free sum
    intro F hF F₁ F₂ h₁ h₂ hF12 hdim
    have := hc.two_hundred_forty_three_le_faceCount_of_isFullFacet_join hX hfull h5 hF h₁ h₂ hF12
      hdim
    omega
  · -- R5: `81 + 2 s(F) ≤ s(X)`
    intro F hF
    have hFne : (F : Set E).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, ← F.rank_eq_zero_iff]
      omega
    have hFX : (F : Set E) ≠ X := fun hFX ↦ by
      have hr := F.rank_eq_finrank_vectorSpan_add_one hFne
      rw [hFX, hvs] at hr
      omega
    have h1 := hc.eighty_one_add_le_faceCount_of_isFaceOf (F := (F : Set E)) hX hfull h5
      F.isFaceOf hFne hFX
    have h2 := hc.two_mul_ncard_extremePoints_le_of_isFaceOf (F := (F : Set E)) hX F.isFaceOf hFX
    omega
  · -- R7: a product or free sum has `243 ≤ s(X)`
    intro V W hVW hV hW A B hA hB hAV hBW
    constructor
    · intro hXAB
      have := (hc.factor_of_isCompl hX hfull h5 hVW hV hW hA hB hAV hBW (Or.inl hXAB)).2.2
      omega
    · intro hXAB
      have := (hc.factor_of_isCompl hX hfull h5 hVW hV hW hA hB hAV hBW (Or.inr hXAB)).2.2
      omega

/-- **Strict-branch residual**. A full-dimensional
polytope `P` centred at `0` in a five-dimensional space with `s(P) ≤ 239` is residual: the
residual facts hold for `P` and, since `P°` is again such a polytope with `s(P°) = s(P)`
(polarity preserves the face count), for `P°`. -/
theorem CentralAt.residual_of_strict {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h239 : faceCount P ≤ 239) : Residual P := by
  refine ⟨hc.residualSide_of_faceCount_le hP hfull h5 h239, ?_⟩
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact (centralAt_polar hc).residualSide_of_faceCount_le
    (hP.polytopeSet_polar (hc.core_zero hP hfull)) hP.fullDim_polar h5'
    (by rw [faceCount_polar hP hfull hc]; exact h239)

/-! ### The equality branch -/

/-- **Equality-branch residual, one side**. A full-dimensional
polytope `X` centred at `0` in a five-dimensional space with `s(X) = 243` that is not a geometric
Hanner polytope satisfies the residual facts: each field fails only in a recognized case, where the
recognition theorem in Hanner form makes `X` Hanner. -/
theorem CentralAt.residualSide_of_eq {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h243 : faceCount X = 243) (hH : ¬ Hanner X) :
    ResidualSide X := by
  have hvs : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hf0 := hX.fv_one_eq_ncard_extremePoints
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- R1: `f₀` is even and at least `10`; `f₀ = 10` is the cross-polytope,
    -- `f₀ = 12` by the twelve-vertex recognition theorem
    have heven := hc.even_natCard_rank (k := 1) le_rfl (by omega)
    rw [hX.natCard_rank_eq_one] at heven
    have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [h5] at h10
    have hne10 : (extremePoints ℝ X).ncard ≠ 10 := fun hn ↦ by
      have hHX := hc.hannerIn_of_ncard_extremePoints_eq hX hfull.nonempty (by omega)
      have hspan : Submodule.span ℝ X = ⊤ := by
        refine eq_top_iff.2 fun x _ ↦ ?_
        obtain ⟨t, ht, htx⟩ := hc.core_zero hX hfull x
        have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
        rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
      rw [hspan] at hHX
      exact hH hHX
    have hne12 : (extremePoints ℝ X).ncard ≠ 12 := fun hn ↦
      hH (hc.hanner_of_faceCount_eq_two_hundred_forty_three_of_ncard_eq_twelve hX hfull h5 hn h243)
    obtain ⟨k, hk⟩ := heven
    rw [hf0]
    omega
  · -- R2: `x(X) = 0` is the simple branch
    intro hx
    refine hH (hc.hanner_of_faceCount_eq_two_hundred_forty_three_of_two_mul_edges_eq hX hfull h5 ?_
      h243)
    rw [← hX.natCard_rank_eq_one]
    unfold excess fv at hx
    omega
  · -- R3: a segment factor gives `s(R) = 81` for a four-dimensional slice `R`, which is Hanner
    by_contra h
    classical
    have hX0 : X ≠ {0} := by
      rintro rfl
      have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
      rw [extremePoints_singleton, ncard_singleton] at h10
      omega
    obtain ⟨S, -, hv⟩ := hc.exists_isAntipodalReps hX hX0
    obtain ⟨i, φ, hφ⟩ := hv.exists_dual_of_not_noSegmentFactor h
    have hp : φ (i : E) = 1 := by simpa using hφ i
    have hR := hv.polytopeSet_preimage_ker hX hφ
    have hRc : CentralAt 0 ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.centralAt_preimage_ker hc
    have hRfull : FullDim ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.fullDim_preimage_ker hX hc hfull
    have h4 : finrank ℝ (LinearMap.ker φ) = 4 := by
      have := IsAntipodalReps.finrank_ker_add_one (v := ((↑) : S → E)) hp
      omega
    have hs := hv.faceCount_eq_three_mul hX hc hfull hφ hp
    have hRH := hRc.hanner_of_faceCount_eq_eighty_one_of_finrank_eq_four hR hRfull h4 (by omega)
    exact hH (hv.hanner_of_hanner_preimage_ker hX hφ hRH)
  · -- R4: a full facet join makes `X` a free sum, which is Hanner
    intro F hF F₁ F₂ h₁ h₂ hF12 hdim
    exact hH (hc.hanner_of_isFullFacet_join hX hfull h5 hF h₁ h₂ hF12 hdim h243)
  · -- R5: the facet bound `f ≤ 79` (facet eighty-one (iii))
    intro F hF
    exact hc.faceCount_facet_le_seventy_nine hX hfull h5 h243.le hH hF
  · -- R7: a product or free sum with `s(X) = 243` is Hanner
    intro V W hVW hV hW A B hA hB hAV hBW
    exact ⟨fun hXAB ↦ hH (hc.hanner_of_factor_of_isCompl hX hfull h5 hVW hV hW hA hB hAV hBW
        (Or.inl hXAB) h243).2.2,
      fun hXAB ↦ hH (hc.hanner_of_factor_of_isCompl hX hfull h5 hVW hV hW hA hB hAV hBW
        (Or.inr hXAB) h243).2.2⟩

/-- **Equality-branch residual**. A
full-dimensional polytope `P` centred at `0` in a five-dimensional space with `s(P) = 243` that is
not a geometric Hanner polytope is residual: the residual facts hold for `P` and, since `P°` is
again such a polytope with `s(P°) = s(P)` (polarity preserves the face count) that is not Hanner
(polarity preserves the Hanner property), for `P°`. -/
theorem CentralAt.residual_of_eq {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h243 : faceCount P = 243) (hH : ¬ Hanner P) :
    Residual P := by
  refine ⟨hc.residualSide_of_eq hP hfull h5 h243 hH, ?_⟩
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h0 : (0 : E) ∈ P := by
    obtain ⟨t, -, ht⟩ := hc.core_zero hP hfull 0
    simpa using ht
  exact (centralAt_polar hc).residualSide_of_eq
    (hP.polytopeSet_polar (hc.core_zero hP hfull)) hP.fullDim_polar h5'
    (by rw [faceCount_polar hP hfull hc]; exact h243) (by rwa [hanner_polar_iff hP h0])

end KalaiD5
