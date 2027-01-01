/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.LocalGeometry.OneDependenceEdges
public import LeanPool.KalaiD5.LocalGeometry.PrismSplit
public import LeanPool.KalaiD5.LocalGeometry.SegmentSplit
public import LeanPool.KalaiD5.Recognition.LowDim

/-!
# Dimension four with ten vertices or ten facets

For a full-dimensional polytope `X` centred at `0` in a four-dimensional space:
* `CentralAt.eighty_one_le_faceCount_of_ncard_eq_ten`,
  `CentralAt.hanner_of_faceCount_eq_eighty_one_of_ncard_eq_ten`: with ten vertices, `81 ≤ s(X)`,
  and `s(X) = 81` makes `X` Hanner;
* `CentralAt.eighty_one_le_faceCount_of_natCard_facets_eq_ten`,
  `CentralAt.hanner_of_faceCount_eq_eighty_one_of_natCard_facets_eq_ten`: the same with ten
  facets.

Choose antipodal representatives `v₁, …, v₅`.
* If `i ∈ J_v`, the slice `R = X ∩ ker φ` (`φ (v j) = δᵢⱼ`) is a centred cs `3`-polytope with
  `s(X) = 3 s(R)` (`IsAntipodalReps.faceCount_eq_three_mul`), and `X = conv (R ∪ [-vᵢ, vᵢ])` is
  the free sum of `R` and a segment in complementary subspaces; the bound in dimension at most three
  for `R` gives both claims.
* If `J_v = ∅`, then `f₁ ≥ 32` (`IsAntipodalReps.thirty_two_le_natCard_edges`) and `m ≥ 8`, so
  `s = 1 + 2 f₁ + 2 m ≥ 81`; at equality `m = 8 = 2 · 4`, and `X` is a parallelotope
  (`CentralAt.hanner_of_natCard_facets_eq`).

The facet case is the same split for the representatives of the polar `X°`, which has ten vertices:
prism splitting in the first case, and in the second `s(X) = s(X°) = 1 + 2 f₁(X°) + 2 n`
with `n ≥ 8`; at equality `n = 8` and `X` is a cross-polytope
(`CentralAt.hannerIn_of_ncard_extremePoints_eq`).

The hypotheses `m ≥ 10` and `n ≥ 10` are not needed. Differences are taken
in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A centred centrally symmetric polytope with `2 n` vertices has antipodal representatives
indexed by `Fin n`. -/
theorem CentralAt.exists_isAntipodalReps_fin {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) {n : ℕ} (hn : (extremePoints ℝ Q).ncard = 2 * n) :
    ∃ v : Fin n → E, IsAntipodalReps Q v := by
  have hne : Q ≠ {0} := by
    rintro rfl
    rw [extremePoints_singleton, ncard_singleton] at hn
    omega
  obtain ⟨S, hSfin, hS⟩ := hc.exists_isAntipodalReps hQ hne
  have hSf : Finite S := hSfin.to_subtype
  have hcard : Nat.card S = n := by
    have hr : Set.range ((↑) : S → E) = S := Subtype.range_coe
    have hf : (Set.range ((↑) : S → E)).Finite := by rw [hr]; exact hSfin
    rw [hS.extremePoints_eq, Set.ncard_union_eq hS.disjoint hf hf.neg, Set.ncard_neg, hr,
      ← Nat.card_coe_set_eq] at hn
    omega
  let e : S ≃ Fin n := Finite.equivFinOfCardEq hcard
  have hrange : Set.range (fun i ↦ (e.symm i : E)) = Set.range ((↑) : S → E) :=
    e.symm.surjective.range_comp _
  exact ⟨fun i ↦ (e.symm i : E),
    { injective := Subtype.coe_injective.comp e.symm.injective
      extremePoints_eq := by rw [hrange]; exact hS.extremePoints_eq
      disjoint := by rw [hrange]; exact hS.disjoint }⟩

/-- The Hanner form of segment splitting: if `φ (v j) = δᵢⱼ` and the slice `R = Q ∩ ker φ` is a
Hanner polytope in `ker φ`, then `Q = conv (R ∪ [-vᵢ, vᵢ])` is a Hanner polytope. -/
theorem IsAntipodalReps.hanner_of_hanner_preimage_ker {ι : Type*} [DecidableEq ι]
    {Q : Set E} {v : ι → E} {i : ι} {φ : Module.Dual ℝ E} (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j)
    (hH : Hanner ((LinearMap.ker φ).subtype ⁻¹' Q)) : Hanner Q := by
  have hp : φ (v i) = 1 := by simpa using hφ i
  have hR := hH.map (LinearMap.ker φ).subtype (LinearMap.ker φ).injective_subtype
  have hdisj : Disjoint ((⊤ : Submodule ℝ (LinearMap.ker φ)).map (LinearMap.ker φ).subtype)
      (ℝ ∙ v i) := by
    rw [Submodule.disjoint_def]
    intro x hx hxu
    obtain ⟨y, -, rfl⟩ := hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxu
    have h0 : φ y = 0 := y.property
    have : φ (a • v i) = a := by simp [hp]
    rw [ha] at this
    rw [← ha, show a = 0 by rw [← this]; exact h0, zero_smul]
  have hfree := hR.freeSum (HannerIn.interval (h.ne_zero i)) hdisj
  have hsup : (⊤ : Submodule ℝ (LinearMap.ker φ)).map (LinearMap.ker φ).subtype ⊔
      ℝ ∙ v i = ⊤ := by
    rw [Submodule.map_top, Submodule.range_subtype, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    exact ⟨x - φ x • v i, by simp [hp], φ x • v i, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
  -- `Q = conv (R ∪ [-vᵢ, vᵢ])`
  have hset : convexHull ℝ ((LinearMap.ker φ).subtype '' ((LinearMap.ker φ).subtype ⁻¹' Q) ∪
      segment ℝ (-v i) (v i)) = Q := by
    refine Subset.antisymm (convexHull_min (union_subset ?_ ?_) hQ.convex) ?_
    · rintro _ ⟨y, hy, rfl⟩; exact hy
    · exact hQ.convex.segment_subset (h.neg_mem i) (h.mem i)
    · conv_lhs => rw [h.convexHull_eq hQ]
      refine convexHull_mono ?_
      have hmem : ∀ j, ∀ s : ℝ, (s = 1 ∨ s = -1) → s • v j ∈
          (LinearMap.ker φ).subtype '' ((LinearMap.ker φ).subtype ⁻¹' Q) ∪
            segment ℝ (-v i) (v i) := by
        intro j s hs
        by_cases hji : j = i
        · subst hji
          right
          rcases hs with rfl | rfl
          · simpa using right_mem_segment ℝ (-v j) (v j)
          · simpa using left_mem_segment ℝ (-v j) (v j)
        · left
          have hφj : φ (s • v j) = 0 := by simp [hφ, hji]
          exact ⟨⟨s • v j, hφj⟩, h.smul_mem hs j, rfl⟩
      rintro x (⟨j, rfl⟩ | ⟨j, hj⟩)
      · simpa using hmem j 1 (Or.inl rfl)
      · obtain rfl : x = -v j := by rw [hj, neg_neg]
        simpa using hmem j (-1) (Or.inr rfl)
  rw [hsup, hset] at hfree
  exact hfree

variable [FiniteDimensional ℝ E] {X : Set E}

/-- Both claims: with ten vertices, `81 ≤ s(X)`, and `s(X) = 81`
makes `X` Hanner. -/
private theorem CentralAt.le_faceCount_and_hanner_of_ncard_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hn : (extremePoints ℝ X).ncard = 10) :
    81 ≤ faceCount X ∧ (faceCount X = 81 → Hanner X) := by
  classical
  obtain ⟨v, hv⟩ := hc.exists_isAntipodalReps_fin hX (n := 5) (by omega)
  by_cases hJ : CubeSection.coordSet v = ∅
  · -- full support: `s = 1 + 2 f₁ + 2 m` with `f₁ ≥ 32` and `m ≥ 8`
    have hvs : finrank ℝ (vectorSpan ℝ X) = 4 := by
      rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h4]
    have hs := hX.faceCount_eq_of_finrank_eq_four hvs
    have he := hv.thirty_two_le_natCard_edges hX hfull h4 hJ
    have hm := hc.two_mul_finrank_le_natCard_facets hX hfull
    rw [h4] at hm
    refine ⟨by omega, fun h81 ↦ hc.hanner_of_natCard_facets_eq hX hfull ?_⟩
    rw [h4]
    omega
  · -- a zero coordinate: `s(X) = 3 s(R)` for the slice `R`, a centred cs `3`-polytope
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hJ
    obtain ⟨φ, hφ⟩ := CubeSection.mem_coordSet_iff_exists_dual.1 hi
    have hp : φ (v i) = 1 := by simpa using hφ i
    have hR := hv.polytopeSet_preimage_ker hX hφ
    have hRc : CentralAt 0 ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.centralAt_preimage_ker hc
    have hRfull : FullDim ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.fullDim_preimage_ker hX hc hfull
    have h3 : finrank ℝ (LinearMap.ker φ) = 3 := by
      have := IsAntipodalReps.finrank_ker_add_one (v := v) hp
      omega
    have hs := hv.faceCount_eq_three_mul hX hc hfull hφ hp
    have hle := hRc.three_pow_finrank_le_faceCount_of_finrank_le_three hR hRfull h3.le
    rw [h3] at hle
    refine ⟨by omega, fun h81 ↦ hv.hanner_of_hanner_preimage_ker hX hφ ?_⟩
    exact hRc.hanner_of_faceCount_eq_three_pow_of_finrank_le_three hR hRfull h3.le
      (by rw [h3]; omega)

/-- Both claims: with ten facets, `81 ≤ s(X)`, and `s(X) = 81` makes
`X` Hanner. The polar `X°` has ten vertices; split by its antipodal representatives. -/
private theorem CentralAt.le_faceCount_and_hanner_of_natCard_facets_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hm : Nat.card {G : Face X // G.rank = 4} = 10) :
    81 ≤ faceCount X ∧ (faceCount X = 81 → Hanner X) := by
  classical
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hQc := centralAt_polar hc
  have hQfull := hX.fullDim_polar
  have hQ4 : finrank ℝ (Module.Dual ℝ E) = 4 := by rw [Subspace.dual_finrank_eq, h4]
  -- `f₀(X°) = m = 10`, `f₃(X°) = n` and `s(X°) = s(X)`
  have hQn : (extremePoints ℝ (polar X)).ncard = 10 := by
    rw [← hQ.natCard_rank_eq_one, natCard_rank_polar hX h0 (j := 4) (k := 1) (by rw [h4]), hm]
  have hQm : Nat.card {H : Face (polar X) // H.rank = 4} = (extremePoints ℝ X).ncard := by
    rw [natCard_rank_polar hX h0 (j := 1) (k := 4) (by rw [h4]), hX.natCard_rank_eq_one]
  have hsQ := faceCount_polar hX hfull hc
  obtain ⟨φ, hφ⟩ := hQc.exists_isAntipodalReps_fin hQ (n := 5) (by omega)
  by_cases hJ : CubeSection.coordSet φ = ∅
  · -- full support: `s(X) = s(X°) = 1 + 2 f₁(X°) + 2 n` with `f₁(X°) ≥ 32` and `n ≥ 8`
    have hvs : finrank ℝ (vectorSpan ℝ (polar X)) = 4 := by
      rw [vectorSpan_eq_top_of_core (hQc.core_zero hQ hQfull), finrank_top, hQ4]
    have hs := hQ.faceCount_eq_of_finrank_eq_four hvs
    have he := hφ.thirty_two_le_natCard_edges hQ hQfull hQ4 hJ
    have hn := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [h4] at hn
    rw [hQm, hsQ] at hs
    refine ⟨by omega, fun h81 ↦ ?_⟩
    have hvsX : finrank ℝ (vectorSpan ℝ X) = 4 := by
      rw [vectorSpan_eq_top_of_core h0, finrank_top, h4]
    have := hc.hannerIn_of_ncard_extremePoints_eq hX hfull.nonempty (by rw [hvsX]; omega)
    have hspan : Submodule.span ℝ X = ⊤ := by
      refine eq_top_iff.2 fun x _ ↦ ?_
      obtain ⟨t, ht, htx⟩ := h0 x
      have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    rwa [Hanner, ← hspan]
  · -- a zero coordinate of the polar: prism splitting
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hJ
    have hR := hc.polytopeSet_preimage_ker_of_mem_coordSet_polar hX hfull hφ hi
    have hRc : CentralAt 0 ((LinearMap.ker (φ i)).subtype ⁻¹' X) :=
      IsAntipodalReps.centralAt_preimage_ker hc
    have hRfull : FullDim ((LinearMap.ker (φ i)).subtype ⁻¹' X) :=
      IsAntipodalReps.fullDim_preimage_ker hX hc hfull
    have h3 : finrank ℝ (LinearMap.ker (φ i)) = 3 := by
      have := hc.finrank_ker_add_one_of_mem_coordSet_polar hX hfull hφ hi
      omega
    have hs := hc.faceCount_eq_three_mul_of_mem_coordSet_polar hX hfull hφ hi
    have hle := hRc.three_pow_finrank_le_faceCount_of_finrank_le_three hR hRfull h3.le
    rw [h3] at hle
    refine ⟨by omega, fun h81 ↦ hc.hanner_of_mem_coordSet_polar hX hfull hφ hi ?_⟩
    exact hRc.hanner_of_faceCount_eq_three_pow_of_finrank_le_three hR hRfull h3.le
      (by rw [h3]; omega)

/-- **Bound**: a full-dimensional polytope centred at `0`
in a four-dimensional space with ten vertices has at least `81` nonempty faces. -/
theorem CentralAt.eighty_one_le_faceCount_of_ncard_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hn : (extremePoints ℝ X).ncard = 10) : 81 ≤ faceCount X :=
  (hc.le_faceCount_and_hanner_of_ncard_eq_ten hX hfull h4 hn).1

/-- **Recognition**: a full-dimensional polytope centred at
`0` in a four-dimensional space with ten vertices and `81` nonempty faces is a geometric Hanner
polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_eighty_one_of_ncard_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hn : (extremePoints ℝ X).ncard = 10) (hs : faceCount X = 81) : Hanner X :=
  (hc.le_faceCount_and_hanner_of_ncard_eq_ten hX hfull h4 hn).2 hs

/-- **Bound**: a full-dimensional polytope centred at `0` in a
four-dimensional space with ten facets has at least `81` nonempty faces. -/
theorem CentralAt.eighty_one_le_faceCount_of_natCard_facets_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hm : Nat.card {G : Face X // G.rank = 4} = 10) : 81 ≤ faceCount X :=
  (hc.le_faceCount_and_hanner_of_natCard_facets_eq_ten hX hfull h4 hm).1

/-- **Recognition**: a full-dimensional polytope centred at `0`
in a four-dimensional space with ten facets and `81` nonempty faces is a geometric Hanner
polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_eighty_one_of_natCard_facets_eq_ten (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hm : Nat.card {G : Face X // G.rank = 4} = 10) (hs : faceCount X = 81) : Hanner X :=
  (hc.le_faceCount_and_hanner_of_natCard_facets_eq_ten hX hfull h4 hm).2 hs

end KalaiD5
