/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SixPairs
public import LeanPool.KalaiD5.Recognition.LowDimFour
public import LeanPool.KalaiD5.Recognition.TenPairs

/-!
# Dimension five with twelve vertices or twelve facets

For a full-dimensional polytope `X` centred at `0` in a five-dimensional space:
* `CentralAt.two_hundred_forty_three_le_faceCount_of_ncard_eq_twelve`,
  `CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_ncard_eq_twelve`: with twelve
  vertices, `243 ≤ s(X)`, and `s(X) = 243` makes `X` Hanner;
* `CentralAt.two_hundred_forty_three_le_faceCount_of_natCard_facets_eq_twelve`,
  `CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_natCard_facets_eq_twelve`: the same
  with twelve facets.

Choose antipodal representatives `v₁, …, v₆`.
* If the dependency has full support (`J_v = ∅`), then `s(X) ≥ 251 > 243`
  (`IsAntipodalReps.two_hundred_fifty_one_le_faceCount`).
* Otherwise `i ∈ J_v` and `φ (v j) = δᵢⱼ`: the slice `R = X ∩ ker φ` is a full-dimensional
  centred polytope in the four-dimensional `ker φ` with `s(X) = 3 s(R)`
  (`IsAntipodalReps.faceCount_eq_three_mul`). By
  the four-dimensional bound gives `s(R) ≥ 81`, so `s(X) ≥ 243`; at equality `R` is Hanner, hence so
  is `X = conv (R ∪ [-vᵢ, vᵢ])` (`IsAntipodalReps.hanner_of_hanner_preimage_ker`).

The facet versions apply this to the polar `X°`, which has twelve vertices
(`natCard_rank_polar`) and `s(X°) = s(X)` (`faceCount_polar`). A zero coordinate of the polar
representatives gives `s(X) = 3 s(R)` and the Hanner transfer by prism splitting
(`CentralAt.faceCount_eq_three_mul_of_mem_coordSet_polar`,
`CentralAt.hanner_of_mem_coordSet_polar`); full support gives `s(X) = s(X°) ≥ 251`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}

/-- Both claims for twelve vertices: `243 ≤ s(X)`, and `s(X) = 243`
makes `X` Hanner. -/
private theorem CentralAt.le_faceCount_and_hanner_of_ncard_eq_twelve (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hn : (extremePoints ℝ X).ncard = 12) :
    243 ≤ faceCount X ∧ (faceCount X = 243 → Hanner X) := by
  classical
  obtain ⟨v, hv⟩ := hc.exists_isAntipodalReps_fin hX (n := 6) (by omega)
  by_cases hJ : CubeSection.coordSet v = ∅
  · -- full support: `s(X) ≥ 251`
    have h251 := hv.two_hundred_fifty_one_le_faceCount hX hfull h5 hJ
    exact ⟨by omega, fun h ↦ by omega⟩
  · -- a zero coordinate: `s(X) = 3 s(R)` for the slice `R`, a centred cs `4`-polytope
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hJ
    obtain ⟨φ, hφ⟩ := CubeSection.mem_coordSet_iff_exists_dual.1 hi
    have hp : φ (v i) = 1 := by simpa using hφ i
    have hR := hv.polytopeSet_preimage_ker hX hφ
    have hRc : CentralAt 0 ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.centralAt_preimage_ker hc
    have hRfull : FullDim ((LinearMap.ker φ).subtype ⁻¹' X) :=
      IsAntipodalReps.fullDim_preimage_ker hX hc hfull
    have h4 : finrank ℝ (LinearMap.ker φ) = 4 := by
      have := IsAntipodalReps.finrank_ker_add_one (v := v) hp
      omega
    have hs := hv.faceCount_eq_three_mul hX hc hfull hφ hp
    have hle := hRc.eighty_one_le_faceCount_of_finrank_eq_four hR hRfull h4
    refine ⟨by omega, fun h243 ↦ hv.hanner_of_hanner_preimage_ker hX hφ ?_⟩
    exact hRc.hanner_of_faceCount_eq_eighty_one_of_finrank_eq_four hR hRfull h4 (by omega)

/-- Both claims for twelve facets: `243 ≤ s(X)`, and `s(X) = 243` makes `X`
Hanner. The polar `X°` has twelve vertices; split by its antipodal representatives. -/
private theorem CentralAt.le_faceCount_and_hanner_of_natCard_facets_eq_twelve
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : Nat.card {G : Face X // G.rank = 5} = 12) :
    243 ≤ faceCount X ∧ (faceCount X = 243 → Hanner X) := by
  classical
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hQc := centralAt_polar hc
  have hQfull := hX.fullDim_polar
  have hQ5 : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  -- `f₀(X°) = m = 12` and `s(X°) = s(X)`
  have hQn : (extremePoints ℝ (polar X)).ncard = 12 := by
    rw [← hQ.natCard_rank_eq_one, natCard_rank_polar hX h0 (j := 5) (k := 1) (by rw [h5]), hm]
  have hsQ := faceCount_polar hX hfull hc
  obtain ⟨φ, hφ⟩ := hQc.exists_isAntipodalReps_fin hQ (n := 6) (by omega)
  by_cases hJ : CubeSection.coordSet φ = ∅
  · -- full support: `s(X) = s(X°) ≥ 251`
    have h251 := hφ.two_hundred_fifty_one_le_faceCount hQ hQfull hQ5 hJ
    exact ⟨by omega, fun h ↦ by omega⟩
  · -- a zero coordinate of the polar: prism splitting
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hJ
    have hR := hc.polytopeSet_preimage_ker_of_mem_coordSet_polar hX hfull hφ hi
    have hRc : CentralAt 0 ((LinearMap.ker (φ i)).subtype ⁻¹' X) :=
      IsAntipodalReps.centralAt_preimage_ker hc
    have hRfull : FullDim ((LinearMap.ker (φ i)).subtype ⁻¹' X) :=
      IsAntipodalReps.fullDim_preimage_ker hX hc hfull
    have h4 : finrank ℝ (LinearMap.ker (φ i)) = 4 := by
      have := hc.finrank_ker_add_one_of_mem_coordSet_polar hX hfull hφ hi
      omega
    have hs := hc.faceCount_eq_three_mul_of_mem_coordSet_polar hX hfull hφ hi
    have hle := hRc.eighty_one_le_faceCount_of_finrank_eq_four hR hRfull h4
    refine ⟨by omega, fun h243 ↦ hc.hanner_of_mem_coordSet_polar hX hfull hφ hi ?_⟩
    exact hRc.hanner_of_faceCount_eq_eighty_one_of_finrank_eq_four hR hRfull h4 (by omega)

/-- **Bound for vertices**: a full-dimensional polytope centred at `0` in a
five-dimensional space with twelve vertices has at least `243` nonempty faces. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_ncard_eq_twelve (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hn : (extremePoints ℝ X).ncard = 12) : 243 ≤ faceCount X :=
  (hc.le_faceCount_and_hanner_of_ncard_eq_twelve hX hfull h5 hn).1

/-- **Recognition for vertices**: a full-dimensional polytope centred at `0`
in a five-dimensional space with twelve vertices and `243` nonempty faces is a geometric Hanner
polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_ncard_eq_twelve
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hn : (extremePoints ℝ X).ncard = 12) (hs : faceCount X = 243) : Hanner X :=
  (hc.le_faceCount_and_hanner_of_ncard_eq_twelve hX hfull h5 hn).2 hs

/-- **Bound for facets**: a full-dimensional polytope centred at `0` in a
five-dimensional space with twelve facets has at least `243` nonempty faces. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_natCard_facets_eq_twelve
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : Nat.card {G : Face X // G.rank = 5} = 12) : 243 ≤ faceCount X :=
  (hc.le_faceCount_and_hanner_of_natCard_facets_eq_twelve hX hfull h5 hm).1

/-- **Recognition for facets**: a full-dimensional polytope centred at `0`
in a five-dimensional space with twelve facets and `243` nonempty faces is a geometric Hanner
polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_natCard_facets_eq_twelve
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : Nat.card {G : Face X // G.rank = 5} = 12) (hs : faceCount X = 243) : Hanner X :=
  (hc.le_faceCount_and_hanner_of_natCard_facets_eq_twelve hX hfull h5 hm).2 hs

end KalaiD5
