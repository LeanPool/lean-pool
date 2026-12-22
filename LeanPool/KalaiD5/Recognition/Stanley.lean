/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Simplicial
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Hanner.Parallelotope
public import LeanPool.KalaiD5.Hanner.Segments
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Rigidity.SymmetricToricG2

/-!
# Stanley's bound in dimension five: the simplicial case and the `x = 0`, `y = 0` branches

For a full-dimensional polytope `P` centred at `0` in a five-dimensional space:
* `CentralAt.two_hundred_forty_three_le_faceCount_of_isSimplicial`,
  `CentralAt.ncard_extremePoints_eq_ten_of_isSimplicial`,
  `CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_isSimplicial`: a simplicial `P` has
  `243 ≤ s(P)`, and `s(P) = 243` forces ten vertices and `P` Hanner. With `g = g₂^tor(P)`, `f₀`,
  `f₁`, `PolytopeSet.faceCount_eq_of_isSimplicial_five` and
  `PolytopeSet.toricG2_eq_of_isSimplicial_five` give `s = 12 f₁ - 30 f₀ + 63 = 12 g + 30 f₀ - 117`;
  `CentralAt.choose_two_sub_finrank_le_toricG2` gives `g ≥ 5` and
  `CentralAt.two_mul_finrank_le_ncard_extremePoints` gives `f₀ ≥ 10`, so `s ≥ 243`, and at equality
  `f₀ = 10`, whence `Hanner P` (`CentralAt.hannerIn_of_ncard_extremePoints_eq`).
* `CentralAt.two_hundred_forty_three_le_faceCount_of_two_mul_edges_eq` and
  `CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_two_mul_edges_eq`:
  with `2 f₁ = 5 f₀` the polar is simplicial
  (`PolytopeSet.isSimplicial_polar_of_two_mul_eq`); apply the simplicial case to `P°`, which has
  `s(P°) = s(P)` and, by rank duality, `10` facets of `P` at equality
  (`CentralAt.hanner_of_natCard_facets_eq`).
* `CentralAt.two_hundred_forty_three_le_faceCount_of_two_mul_ridges_eq` and
  `CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_two_mul_ridges_eq`:
  with `2 f₃ = 5 f₄`, rank duality makes `P°` satisfy the
  hypothesis of the previous item, so `P°°` is simplicial; `P°° = ε '' P` for the canonical linear
  equivalence `ε : E ≃ₗ Dual (Dual E)` (`PolytopeSet.polar_polar`), and simpliciality descends
  along the injective linear map `ε` (`isSimplicial_of_isSimplicial_image`).

Here `f_i` counts the faces of rank `i + 1`. All subtractions are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### Transport of simpliciality along an injective linear map -/

/-- If the image `φ '' P` of `P` under an injective linear map is simplicial, so is `P`: the map
`F ↦ φ '' F` preserves faces, ranks, vertex counts and the dimension of the span. -/
theorem isSimplicial_of_isSimplicial_image {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (φ : E →ₗ[ℝ] E') (hφ : Function.Injective φ) (hs : IsSimplicial (φ '' P)) :
    IsSimplicial P := by
  set ψ : E →ᵃ[ℝ] E' := φ.toAffineMap with hψdef
  have hψ : Function.Injective ψ := hφ
  have hs' : IsSimplicial (ψ '' P) := hs
  have hdim : finrank ℝ (vectorSpan ℝ (ψ '' P)) = finrank ℝ (vectorSpan ℝ P) := by
    rw [← AffineMap.map_vectorSpan]
    exact (Submodule.equivMapOfInjective ψ.linear (ψ.linear_injective_iff.2 hψ) _).finrank_eq.symm
  intro F hF
  have hGrank : (Face.mapOfInjective ψ hψ P F).rank = F.rank :=
    Face.rank_image_of_injective ψ hψ F _
  have h := hs' (Face.mapOfInjective ψ hψ P F) (by rw [hGrank, hdim]; exact hF)
  rw [Face.coe_mapOfInjective, extremePoints_image_of_injective ψ hψ,
    ncard_image_of_injective _ hψ, hGrank] at h
  exact h

/-! ### The simplicial theorem -/

/-- A full-dimensional polytope centred at `0` in a five-dimensional space spans a space of
dimension five. -/
private theorem CentralAt.finrank_vectorSpan_eq_five (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : finrank ℝ (vectorSpan ℝ P) = 5 := by
  rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The bound and the vertex count together: for simplicial `P`,
`243 ≤ s(P)`, and `s(P) = 243` forces `f₀ = 10`. -/
private theorem CentralAt.le_faceCount_and_ncard_of_isSimplicial (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hs : IsSimplicial P) :
    243 ≤ faceCount P ∧ (faceCount P = 243 → (extremePoints ℝ P).ncard = 10) := by
  have hv := CentralAt.finrank_vectorSpan_eq_five hP hfull hc h5
  have hs5 := hP.faceCount_eq_of_isSimplicial_five hv hs
  have hg := hP.toricG2_eq_of_isSimplicial_five hv hs
  have hg5 := hc.choose_two_sub_finrank_le_toricG2 hP (by omega)
  have hn := CentralAt.two_mul_finrank_le_ncard_extremePoints hP hfull hc
  rw [hv] at hg5
  rw [h5] at hn
  have hch : (Nat.choose 5 2 : ℤ) = 10 := by norm_num [Nat.choose]
  rw [hch] at hg5
  have hn' : (10 : ℤ) ≤ (extremePoints ℝ P).ncard := by exact_mod_cast hn
  push_cast at hg5
  refine ⟨?_, fun h243 ↦ ?_⟩
  · have : (243 : ℤ) ≤ faceCount P := by linarith
    exact_mod_cast this
  · have h243' : (faceCount P : ℤ) = 243 := by exact_mod_cast h243
    have : ((extremePoints ℝ P).ncard : ℤ) ≤ 10 := by linarith
    omega

omit [FiniteDimensional ℝ E] in
/-- **Bound**: a simplicial full-dimensional polytope centred
at `0` in a five-dimensional space has at least `243` nonempty faces. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_isSimplicial (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hs : IsSimplicial P) :
    243 ≤ faceCount P :=
  (CentralAt.le_faceCount_and_ncard_of_isSimplicial hP hfull hc h5 hs).1

omit [FiniteDimensional ℝ E] in
/-- **Vertex count**: a simplicial full-dimensional polytope
centred at `0` in a five-dimensional space with exactly `243` nonempty faces has ten vertices. -/
theorem CentralAt.ncard_extremePoints_eq_ten_of_isSimplicial (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hs : IsSimplicial P)
    (h243 : faceCount P = 243) : (extremePoints ℝ P).ncard = 10 :=
  (CentralAt.le_faceCount_and_ncard_of_isSimplicial hP hfull hc h5 hs).2 h243

omit [FiniteDimensional ℝ E] in
/-- **Recognition**: a simplicial full-dimensional polytope
centred at `0` in a five-dimensional space with exactly `243` nonempty faces is a geometric Hanner
polytope (a cross-polytope). -/
theorem CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_isSimplicial
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hs : IsSimplicial P) (h243 : faceCount P = 243) : Hanner P := by
  have hv := CentralAt.finrank_vectorSpan_eq_five hP hfull hc h5
  have hn := CentralAt.ncard_extremePoints_eq_ten_of_isSimplicial hP hfull hc h5 hs h243
  have h0 := hc.core_zero hP hfull
  have := hc.hannerIn_of_ncard_extremePoints_eq hP hfull.nonempty (by rw [hv, hn])
  have hspan : Submodule.span ℝ P = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨t, ht, htx⟩ := h0 x
    have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rwa [Hanner, ← hspan]

/-! ### The branch `x = 0` -/

/-- Both claims: the polar of `P` is simplicial, centred and full-dimensional
in the five-dimensional `Dual E`, with the same number of faces. -/
private theorem CentralAt.le_faceCount_and_hanner_of_two_mul_edges_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hx : 2 * Nat.card {K : Face P // K.rank = 2} = 5 * (extremePoints ℝ P).ncard) :
    243 ≤ faceCount P ∧ (faceCount P = 243 → Hanner P) := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hQc := centralAt_polar hc
  have hQfull := hP.fullDim_polar
  have hQ5 : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hsQ := hP.isSimplicial_polar_of_two_mul_eq h0 (by rw [h5]; exact hx)
  have hcount := faceCount_polar hP hfull hc
  refine ⟨?_, fun h243 ↦ ?_⟩
  · rw [← hcount]
    exact CentralAt.two_hundred_forty_three_le_faceCount_of_isSimplicial hQ hQfull hQc hQ5 hsQ
  · have hn := CentralAt.ncard_extremePoints_eq_ten_of_isSimplicial hQ hQfull hQc hQ5 hsQ
      (hcount.trans h243)
    refine hc.hanner_of_natCard_facets_eq hP hfull ?_
    rw [h5, ← natCard_rank_polar hP h0 (j := 5) (k := 1) (by rw [h5]), hQ.natCard_rank_eq_one, hn]

/-- **Bound**: if `2 f₁ = 5 f₀` (every vertex lies in five edges),
then `243 ≤ s(P)`. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_two_mul_edges_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hx : 2 * Nat.card {K : Face P // K.rank = 2} = 5 * (extremePoints ℝ P).ncard) :
    243 ≤ faceCount P :=
  (CentralAt.le_faceCount_and_hanner_of_two_mul_edges_eq hP hfull hc h5 hx).1

/-- **Recognition**: if `2 f₁ = 5 f₀` and `s(P) = 243`, then `P` is
a geometric Hanner polytope (a parallelotope). -/
theorem CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_two_mul_edges_eq
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hx : 2 * Nat.card {K : Face P // K.rank = 2} = 5 * (extremePoints ℝ P).ncard)
    (h243 : faceCount P = 243) : Hanner P :=
  (CentralAt.le_faceCount_and_hanner_of_two_mul_edges_eq hP hfull hc h5 hx).2 h243

/-! ### The branch `y = 0` -/

/-- If `2 f₃ = 5 f₄`, then `P` is simplicial: by rank duality `P°` satisfies the hypothesis of
`PolytopeSet.isSimplicial_polar_of_two_mul_eq`, so `P°°` is simplicial, and `P°° = ε '' P`. -/
private theorem CentralAt.isSimplicial_of_two_mul_ridges_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hy : 2 * Nat.card {K : Face P // K.rank = 4} = 5 * Nat.card {K : Face P // K.rank = 5}) :
    IsSimplicial P := by
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hQc := centralAt_polar hc
  have hQfull := hP.fullDim_polar
  have hQ5 : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have hedges : Nat.card {K : Face (polar P) // K.rank = 2} = Nat.card {K : Face P // K.rank = 4} :=
    natCard_rank_polar hP h0 (j := 4) (k := 2) (by rw [h5])
  have hverts : (extremePoints ℝ (polar P)).ncard = Nat.card {K : Face P // K.rank = 5} := by
    rw [← hQ.natCard_rank_eq_one]
    exact natCard_rank_polar hP h0 (j := 5) (k := 1) (by rw [h5])
  have hsQ := hQ.isSimplicial_polar_of_two_mul_eq (hQc.core_zero hQ hQfull)
    (by rw [hQ5, hedges, hverts]; exact hy)
  rw [hP.polar_polar (hc.center_mem hP.convex hfull.nonempty)] at hsQ
  exact isSimplicial_of_isSimplicial_image (Module.evalEquiv ℝ E).toLinearMap
    (Module.evalEquiv ℝ E).injective hsQ

/-- **Bound**: if `2 f₃ = 5 f₄` (dually, every vertex of `P°`
lies in five edges), then `243 ≤ s(P)`. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_two_mul_ridges_eq (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hy : 2 * Nat.card {K : Face P // K.rank = 4} = 5 * Nat.card {K : Face P // K.rank = 5}) :
    243 ≤ faceCount P :=
  CentralAt.two_hundred_forty_three_le_faceCount_of_isSimplicial hP hfull hc h5
    (CentralAt.isSimplicial_of_two_mul_ridges_eq hP hfull hc h5 hy)

/-- **Recognition**: if `2 f₃ = 5 f₄` and `s(P) = 243`, then
`P` is a geometric Hanner polytope (a cross-polytope). -/
theorem CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_two_mul_ridges_eq
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hy : 2 * Nat.card {K : Face P // K.rank = 4} = 5 * Nat.card {K : Face P // K.rank = 5})
    (h243 : faceCount P = 243) : Hanner P :=
  CentralAt.hanner_of_faceCount_eq_two_hundred_forty_three_of_isSimplicial hP hfull hc h5
    (CentralAt.isSimplicial_of_two_mul_ridges_eq hP hfull hc h5 hy) h243

end KalaiD5
