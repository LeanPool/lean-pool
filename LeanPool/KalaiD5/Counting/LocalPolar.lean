/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagTransport
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Geometry.PolarFlags
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# The polar form of the local signature and the nonnegativity of the facet surplus

Let `X` be a polytope in a four-dimensional space `E` and `c` a core point of `X`, and write
`X° = polar ((fun y ↦ y - c) '' X)` in `Module.Dual ℝ E`. Then `X°` is a polytope of dimension `4`
(`polytopeSet_polar`, `fullDim_polar`), and `natCard_rank_polar_sub` and
`natCard_flag_pair_polar_sub`
give `f_k(X°) = f_{3 - k}(X)` and the flag counts of `X°`. With Euler's relation and the identities
of the local identities for `X` and `X°`, all in `ℤ`:

* `flagDefect_eq_twoFaceExcess_polar_sub`: `z(X) = Δ₂(X°)`.
* `vertexSurplus_polar_sub`, `facetSurplus_polar_sub`: `v(X°) = e(X)` and `e(X°) = v(X)`.
* `charge_polar_sub`: `u(X°) = u + v - e`.
* `flagDefect_polar_sub`: `z(X°) = z + 3 (v - e)`.
* `toricG2_polar_sub`: `g(X°) = g(X)`.
* `facetSurplus_nonneg`: `e(X) ≥ 0` for a four-polytope in an arbitrary real vector space. It takes
  the intrinsic copy of `X` (flag transport), a core point of it, and
  `e(X) = e(X') = v(X'°) ≥ 0`.

The core point is not replaced by central symmetry.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

namespace PolytopeSet

section Polar

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The translate `X - c` of a polytope has the polytope polar `Q`, whose span has the dimension of
the dual space. -/
private theorem polytopeSet_polar_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    PolytopeSet (polar ((fun y ↦ y - c) '' X)) ∧
      finrank ℝ (vectorSpan ℝ (polar ((fun y ↦ y - c) '' X))) = finrank ℝ E := by
  have himg : (fun y ↦ y - c) '' X = AffineEquiv.constVAdd ℝ E (-c) '' X := by
    ext y
    simp [sub_eq_neg_add]
  have hT : PolytopeSet ((fun y ↦ y - c) '' X) :=
    himg ▸ hX.image (AffineEquiv.constVAdd ℝ E (-c)).toAffineMap
  refine ⟨hT.polytopeSet_polar (core_image_sub hc), ?_⟩
  rw [vectorSpan_eq_top_of_core hT.core_polar, finrank_top, Subspace.dual_finrank_eq]

/-- The face and flag numbers of the polar `Q = (X - c)°` of a four-polytope, in terms of those of
`X`: `f_k(Q) = f_{3-k}(X)` and `f_{03}(Q) = f_{03}(X)`; together with `f_0 = #vert` for `X` and
`Q`. -/
private theorem polar_sub_counts (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    f[polar ((fun y ↦ y - c) '' X), 1] = f[X, 4] ∧
    f[polar ((fun y ↦ y - c) '' X), 2] = f[X, 3] ∧
    f[polar ((fun y ↦ y - c) '' X), 3] = f[X, 2] ∧
    f[polar ((fun y ↦ y - c) '' X), 4] = f[X, 1] ∧
    fl[polar ((fun y ↦ y - c) '' X), 1, 4] = fl[X, 1, 4] :=
  ⟨natCard_rank_polar_sub hX hc (by omega), natCard_rank_polar_sub hX hc (by omega),
    natCard_rank_polar_sub hX hc (by omega), natCard_rank_polar_sub hX hc (by omega),
    natCard_flag_pair_polar_sub hX hc (by omega) (by omega)⟩

omit [FiniteDimensional ℝ E] in
/-- A polytope with a core point spans `E`, so its direction has dimension `finrank E`. -/
private theorem finrank_vectorSpan_of_core' {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    finrank ℝ (vectorSpan ℝ X) = finrank ℝ E := by
  have hcX : c ∈ X := by simpa using (hc 0).choose_spec.2
  have : vectorSpan ℝ X = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨t, ht, htx⟩ := hc x
    have h := vsub_mem_vectorSpan ℝ htx hcX
    rw [vsub_eq_sub, add_sub_cancel_left] at h
    have := Submodule.smul_mem _ t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [this, finrank_top]

/-- **Vertices of the polar**: `v(X°) = e(X)`. -/
theorem vertexSurplus_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    vertexSurplus (polar ((fun y ↦ y - c) '' X)) = facetSurplus X := by
  obtain ⟨hQ, -⟩ := polytopeSet_polar_sub hX hc
  obtain ⟨h1, -⟩ := polar_sub_counts hE hX hc
  have h := hQ.natCard_rank_eq_one
  rw [vertexSurplus, facetSurplus, ← h, h1]

/-- **Facets of the polar**: `e(X°) = v(X)`. -/
theorem facetSurplus_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    facetSurplus (polar ((fun y ↦ y - c) '' X)) = vertexSurplus X := by
  obtain ⟨-, -, -, h4, -⟩ := polar_sub_counts hE hX hc
  rw [vertexSurplus, facetSurplus, ← hX.natCard_rank_eq_one, h4]

/-- **Charge**: `u(X°) = u + v - e`. -/
theorem charge_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    charge (polar ((fun y ↦ y - c) '' X)) = charge X + vertexSurplus X - facetSurplus X := by
  obtain ⟨hQ, -⟩ := polytopeSet_polar_sub hX hc
  obtain ⟨h1, h2, -⟩ := polar_sub_counts hE hX hc
  have he := hX.euler_four (by rw [finrank_vectorSpan_of_core' hc, hE])
  have e1 := hQ.natCard_rank_eq_one
  have e2 := hX.natCard_rank_eq_one
  unfold charge vertexSurplus facetSurplus
  omega

/-- **Flag defect of the polar**: `z(X°) = z + 3 (v - e)`. -/
theorem flagDefect_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    flagDefect (polar ((fun y ↦ y - c) '' X)) =
      flagDefect X + 3 * (vertexSurplus X - facetSurplus X) := by
  obtain ⟨hQ, -⟩ := polytopeSet_polar_sub hX hc
  obtain ⟨h1, h2, -, -, h5⟩ := polar_sub_counts hE hX hc
  have he := hX.euler_four (by rw [finrank_vectorSpan_of_core' hc, hE])
  have e1 := hQ.natCard_rank_eq_one
  have e2 := hX.natCard_rank_eq_one
  unfold flagDefect vertexSurplus facetSurplus
  omega

/-- **`g` of the polar**: `g(X°) = g(X)`, from
`g = f_{03} - 3 f_0 - 3 f_3 + 10` for `X` and `X°`. -/
theorem toricG2_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    toricG2 (polar ((fun y ↦ y - c) '' X)) = toricG2 X := by
  obtain ⟨hQ, hQd⟩ := polytopeSet_polar_sub hX hc
  obtain ⟨h1, -, -, h4, h5⟩ := polar_sub_counts hE hX hc
  have hXd : finrank ℝ (vectorSpan ℝ X) = 4 := by rw [finrank_vectorSpan_of_core' hc, hE]
  rw [hQ.toricG2_eq_flag_of_finrank_eq_four (hQd.trans hE),
    hX.toricG2_eq_flag_of_finrank_eq_four hXd]
  have e1 := hQ.natCard_rank_eq_one
  have e2 := hX.natCard_rank_eq_one
  omega

/-- **`z(X) = Δ₂(X°)`**: the flag defect of a four-polytope is the
two-face excess of its polar at any core point, by `Δ₂ = 3 v - 3 e + z` for `X°` and the
substitutions above. -/
theorem flagDefect_eq_twoFaceExcess_polar_sub (hE : finrank ℝ E = 4) (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    flagDefect X = twoFaceExcess (polar ((fun y ↦ y - c) '' X)) := by
  obtain ⟨hQ, hQd⟩ := polytopeSet_polar_sub hX hc
  rw [hQ.twoFaceExcess_eq_of_finrank_eq_four (hQd.trans hE), vertexSurplus_polar_sub hE hX hc,
    facetSurplus_polar_sub hE hX hc, flagDefect_polar_sub hE hX hc]
  ring

end Polar

/-- A four-polytope has at least `5` facets, in any real
vector space. The intrinsic copy `Y = T ⁻¹' X` in `vectorSpan ℝ X` has the same face numbers
(`natCard_rank_image_of_injective`) and a core point `c` (`exists_core`), and
`e(X) = e(Y) = v(Y°) ≥ 0` for `Y° = polar ((fun y ↦ y - c) '' Y)`. -/
theorem facetSurplus_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    0 ≤ facetSurplus X := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    omega
  obtain ⟨T, hT, himage, hY, hfull⟩ := hX.exists_injective_fullDim_preimage hne
  have : FiniteDimensional ℝ (vectorSpan ℝ X) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c, -, hc⟩ := hY.exists_core hfull
  have hE : finrank ℝ (vectorSpan ℝ X) = 4 := h4
  have hfs : facetSurplus X = facetSurplus (T ⁻¹' X) := by
    conv_lhs => rw [← himage]
    rw [facetSurplus, facetSurplus, natCard_rank_image_of_injective T hT (T ⁻¹' X) 4]
  rw [hfs, ← vertexSurplus_polar_sub hE hY hc]
  obtain ⟨hQ, hQd⟩ := polytopeSet_polar_sub hY hc
  exact hQ.vertexSurplus_nonneg (hQd.trans hE)

end PolytopeSet

end KalaiD5
