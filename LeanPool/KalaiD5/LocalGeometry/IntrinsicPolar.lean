/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.Counting.LocalPolar

/-!
# The intrinsic polar of a four-polytope: signature and polar packing bound

Let `X` be a polytope of dimension `4` in an arbitrary real vector space `E`. The witness is
`Y = polar (T ⁻¹' X)`, where `T : vectorSpan ℝ X →ᵃ[ℝ] E` is the injective affine map of
`PolytopeSet.exists_injective_core_preimage`, with core point `0` of `T ⁻¹' X`. The
statements are existential so that no consumer depends on this choice.

* `PolytopeSet.exists_polar_signature` (a): `Y` is a polytope of dimension `4` with
  `f_0(Y) = f_3(X)` and `(v, u, z, e, g)(Y) = (e, u + v - e, z + 3 (v - e), v, g)` for the signature
  `(v, u, z, e, g)` of `X`. The core-point lemmas `vertexSurplus_polar_sub`, ... are applied
  to `T ⁻¹' X` with `c = 0`, and the counts of `T ⁻¹' X` are moved to `X` along the injective map
  `T`
  (`natCard_rank_image_of_injective`, `natCard_flag_pair_image_of_injective`,
  `toricG2_image_of_injective`).
* `PolytopeSet.exists_polar_combEquiv_signature` (with the combinatorial type): the same `Y`, with
  `0` a core point of `Y`, `CombEquiv X (polar Y)`, and
  the same signature. The extra clauses are `PolytopeSet.core_polar`, `combEquiv_image_of_injective`
  for `T` (with `T '' (T ⁻¹' X) = X`), and the bipolar theorem `PolytopeSet.polar_polar` followed by
  `combEquiv_image_of_injective` for `Module.evalEquiv`. Both proofs share a private lemma.
* `PolytopeSet.two_mul_toricG2_add_charge_polar_le` (e): `2 (g + u + v - e) ≤ v (v + 1)`, which is
  the packing theorem (e) in charge form for `Y`, with `d(Y) ≥ 0`.

The only hypotheses are `PolytopeSet X` and `finrank ℝ (vectorSpan ℝ X) = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

section Transport

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (T : W →ᵃ[ℝ] E) (hT : Function.Injective T)
  (S : Set W)

include hT

/-- An injective affine map preserves the vertex surplus `v`. -/
private theorem vertexSurplus_image_of_injective : vertexSurplus (T '' S) = vertexSurplus S := by
  rw [vertexSurplus, vertexSurplus, extremePoints_image_of_injective T hT,
    ncard_image_of_injective _ hT]

/-- An injective affine map preserves the facet surplus `e`. -/
private theorem facetSurplus_image_of_injective : facetSurplus (T '' S) = facetSurplus S := by
  rw [facetSurplus, facetSurplus, natCard_rank_image_of_injective T hT S 4]

/-- An injective affine map preserves the charge `u`. -/
private theorem charge_image_of_injective : charge (T '' S) = charge S := by
  rw [charge, charge, natCard_rank_image_of_injective T hT S 2,
    extremePoints_image_of_injective T hT, ncard_image_of_injective _ hT]

/-- An injective affine map preserves the flag defect `z`. -/
private theorem flagDefect_image_of_injective : flagDefect (T '' S) = flagDefect S := by
  rw [flagDefect, flagDefect, natCard_flag_pair_image_of_injective T hT S 1 4,
    natCard_rank_image_of_injective T hT S 2, extremePoints_image_of_injective T hT,
    ncard_image_of_injective _ hT]

end Transport

/-- The shared witness of `exists_polar_signature` and `exists_polar_combEquiv_signature`: an
injective affine map `T` with `T '' (T ⁻¹' X) = X` and core point `0` of `T ⁻¹' X`, and the
signature of `polar (T ⁻¹' X)` read from `X`. -/
private theorem exists_polar_preimage_signature (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ T : vectorSpan ℝ X →ᵃ[ℝ] E, Function.Injective T ∧ T '' (T ⁻¹' X) = X ∧
      PolytopeSet (T ⁻¹' X) ∧ (∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ T ⁻¹' X) ∧
      PolytopeSet (polar (T ⁻¹' X)) ∧
      finrank ℝ (vectorSpan ℝ (polar (T ⁻¹' X))) = 4 ∧
      (extremePoints ℝ (polar (T ⁻¹' X))).ncard = Nat.card {K : Face X // K.rank = 4} ∧
      vertexSurplus (polar (T ⁻¹' X)) = facetSurplus X ∧
      facetSurplus (polar (T ⁻¹' X)) = vertexSurplus X ∧
      charge (polar (T ⁻¹' X)) = charge X + vertexSurplus X - facetSurplus X ∧
      flagDefect (polar (T ⁻¹' X)) = flagDefect X + 3 * (vertexSurplus X - facetSurplus X) ∧
      toricG2 (polar (T ⁻¹' X)) = toricG2 X := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    exact absurd h4 (by norm_num)
  obtain ⟨T, hTinj, himage, hS, hcore⟩ := hX.exists_injective_core_preimage hne
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ X) :=
    Module.finite_of_finrank_pos (by rw [h4]; norm_num)
  have h0 : ∀ x : vectorSpan ℝ X, ∃ t : ℝ, 0 < t ∧ (0 : vectorSpan ℝ X) + t • x ∈ T ⁻¹' X := by
    intro x
    obtain ⟨t, ht, htx⟩ := hcore x
    exact ⟨t, ht, by simpa using htx⟩
  have hrw : (fun y : vectorSpan ℝ X ↦ y - 0) '' (T ⁻¹' X) = T ⁻¹' X := by simp
  have hXe : X = T '' (T ⁻¹' X) := himage.symm
  have hv := vertexSurplus_polar_sub h4 hS h0
  have hf := facetSurplus_polar_sub h4 hS h0
  have hc := charge_polar_sub h4 hS h0
  have hz := flagDefect_polar_sub h4 hS h0
  have hg := toricG2_polar_sub h4 hS h0
  rw [hrw] at hv hf hc hz hg
  have ev := (congrArg vertexSurplus hXe).trans (vertexSurplus_image_of_injective T hTinj _)
  have ef := (congrArg facetSurplus hXe).trans (facetSurplus_image_of_injective T hTinj _)
  have ec := (congrArg charge hXe).trans (charge_image_of_injective T hTinj _)
  have ez := (congrArg flagDefect hXe).trans (flagDefect_image_of_injective T hTinj _)
  have eg := (congrArg toricG2 hXe).trans (toricG2_image_of_injective T hTinj _)
  have en : Nat.card {K : Face X // K.rank = 4} =
      Nat.card {K : Face (T ⁻¹' X) // K.rank = 4} := by
    conv_lhs => rw [hXe]
    exact natCard_rank_image_of_injective T hTinj _ 4
  have hQ := hS.polytopeSet_polar hcore
  have hQtop : vectorSpan ℝ (polar (T ⁻¹' X)) = ⊤ := vectorSpan_eq_top_of_core hS.core_polar
  refine ⟨T, hTinj, himage, hS, hcore, hQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQtop, finrank_top, Subspace.dual_finrank_eq, h4]
  · have h1 := natCard_rank_polar_sub hS h0 (j := 4) (k := 1) (by omega)
    rw [hrw] at h1
    rw [en, ← h1, hQ.natCard_rank_eq_one]
  · rw [hv, ef]
  · rw [hf, ev]
  · rw [hc, ev, ef, ec]
  · rw [hz, ez, ev, ef]
  · rw [hg, eg]

/-- **Part (a), signature of the intrinsic polar.** A polytope `X` of dimension
`4` in an arbitrary real vector space has a four-dimensional polytope `Y` with `f_0(Y) = f_3(X)` and
`(v, u, z, e, g)(Y) = (e, u + v - e, z + 3 (v - e), v, g)(X)`.

The witness is `Y = polar (T ⁻¹' X)` for the injective affine map `T` of
`PolytopeSet.exists_injective_core_preimage`, whose preimage `T ⁻¹' X` has core point `0`; the
statement is existential so that no consumer depends on this choice. -/
theorem exists_polar_signature (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ Y : Set (Module.Dual ℝ (vectorSpan ℝ X)), PolytopeSet Y ∧
      finrank ℝ (vectorSpan ℝ Y) = 4 ∧
      (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4} ∧
      vertexSurplus Y = facetSurplus X ∧ facetSurplus Y = vertexSurplus X ∧
      charge Y = charge X + vertexSurplus X - facetSurplus X ∧
      flagDefect Y = flagDefect X + 3 * (vertexSurplus X - facetSurplus X) ∧
      toricG2 Y = toricG2 X := by
  obtain ⟨T, -, -, -, -, h⟩ := exists_polar_preimage_signature hX h4
  exact ⟨_, h⟩

/-- **Part (a) with the combinatorial type.** A polytope `X` of
dimension `4` has a four-dimensional polytope `Y` with core point `0`, `X` combinatorially
equivalent to `polar Y`, `f_0(Y) = f_3(X)` and the signature of `exists_polar_signature`.

The witness is `Y = polar (T ⁻¹' X)`, as in `exists_polar_signature`. The core point is
`PolytopeSet.core_polar`; `CombEquiv X (T ⁻¹' X)` comes from `T '' (T ⁻¹' X) = X`, and
`polar (polar (T ⁻¹' X)) = evalEquiv '' (T ⁻¹' X)` (`PolytopeSet.polar_polar`) gives
`CombEquiv (T ⁻¹' X) (polar Y)`. -/
theorem exists_polar_combEquiv_signature (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ Y : Set (Module.Dual ℝ (vectorSpan ℝ X)), PolytopeSet Y ∧
      (∀ ℓ, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y) ∧ CombEquiv X (polar Y) ∧
      finrank ℝ (vectorSpan ℝ Y) = 4 ∧
      (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4} ∧
      vertexSurplus Y = facetSurplus X ∧ facetSurplus Y = vertexSurplus X ∧
      charge Y = charge X + vertexSurplus X - facetSurplus X ∧
      flagDefect Y = flagDefect X + 3 * (vertexSurplus X - facetSurplus X) ∧
      toricG2 Y = toricG2 X := by
  obtain ⟨T, hT, himage, hS, hcore, hY, h⟩ := exists_polar_preimage_signature hX h4
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ X) :=
    Module.finite_of_finrank_pos (by rw [h4]; norm_num)
  have h0 : (0 : vectorSpan ℝ X) ∈ T ⁻¹' X := by
    obtain ⟨t, ht, htx⟩ := hcore 0
    simpa using htx
  have e1 : CombEquiv X (T ⁻¹' X) := by
    simpa only [himage] using (combEquiv_image_of_injective T hT (T ⁻¹' X)).symm
  have e2 : CombEquiv (T ⁻¹' X) (polar (polar (T ⁻¹' X))) := by
    rw [hS.polar_polar h0]
    exact combEquiv_image_of_injective
      (Module.evalEquiv ℝ (vectorSpan ℝ X)).toLinearMap.toAffineMap
      (Module.evalEquiv ℝ (vectorSpan ℝ X)).injective _
  exact ⟨_, hY, hS.core_polar, e1.trans e2, h⟩

/-- **Part (e), polar packing.** For a polytope `X` of dimension `4`,
`2 (g + u + v - e) ≤ v (v + 1)`, i.e. `d(X°) + g + (u + v - e) ≤ binom (v + 1) 2` with
`d(X°) ≥ 0`. It is the packing theorem (e), charge form, for the polar `Y` of
`PolytopeSet.exists_polar_signature` (witness `polar (T ⁻¹' X)`), with the signature of `Y` read
from `X`. -/
theorem two_mul_toricG2_add_charge_polar_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (toricG2 X + charge X + vertexSurplus X - facetSurplus X) ≤
      vertexSurplus X * (vertexSurplus X + 1) := by
  obtain ⟨Y, hY, hYd, -, -, hf, hc, -, hg⟩ := hX.exists_polar_signature h4
  have h := hY.disjointFacetPairs_add_le_charge hYd
  rw [hf, hc, hg] at h
  have hd : (0 : ℤ) ≤ disjointFacetPairs Y := Int.natCast_nonneg _
  linarith

end PolytopeSet

end KalaiD5
