/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FacetSums
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.PolarFlags

/-!
# Polar facet sums of the local signature

Write `f[X, k]` for the number of faces of rank `k` of `X` and `fl[X, a, b]` for the number of
flags `G₁ ≤ G₂` of ranks `(a, b)`. For a five-polytope `P` with core point `0`, `Q = polar P` is a
polytope in `Dual ℝ E` with core point `0` and dimension `5`, so the clause (a) sums of
`Counting/FacetSums.lean` apply to `Q`. Its face and flag numbers are translated back to `P` by
`natCard_rank_polar` and `natCard_flag_pair_polar` (core point `0`): `f[Q, k] = f[P, 6 - k]` and
`fl[Q, a, b] = fl[P, 6 - b, 6 - a]`. All sums are `∑ᶠ G : {G : Face (polar P) // G.rank = 5}` of a
function of `((G : Face (polar P)) : Set (Dual ℝ E))`, in `ℤ`, under the hypotheses of
`finsum_polygonDefect_add_toricG2_add_toricG2_polar`.

* `finsum_vertexSurplus_facets_polar`: `∑ v_G = f_{04} - 5 n`.
* `finsum_facetSurplus_facets_polar`: `∑ e_G = 2 f_1 - 5 n`.
* `finsum_natCard_flag_zero_three_facets_polar`: `∑ f_{03}(G) = 2 f_{14}`.
* `finsum_flagDefect_facets_polar`: `∑ z_G = 2 f_{14} - 2 f_{04} - f_{03}`.
* `twoFaceExcess_polar`: `Δ₂(Q) = f_{24} - 3 f_2`; `finsum_twoFaceExcess_facets_polar`:
  `∑ Δ₂(G) = 3 Δ₂(Q) + V`, with `V` the `φ`-form polygon defect of `P`
  (`finsum_polygonDefect_polar`).
* `finsum_toricG2_facets_polar`: `∑ g_G = 2 f_{14} - 3 f_{04} - 6 f_1 + 10 n`.

The `u`-sum is the existing `natCard_flag_zero_three_sub_eq_finsum_polar`, not reproved here. Check
on the five-cube: `640 - 480 - 480 + 320 = 0` for `g`. -/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

namespace PolytopeSet

/-- The polar of a five-polytope with core point `0` has dimension `5`. -/
private theorem finrank_vectorSpan_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]

/-- `∑_G v_G = f_{04} - 5 n`, the sum over the facets `G` of
`Q = P°` of the vertex surpluses; `f_{04}(Q) = f_{04}` and `f_4(Q) = f_0 = n`. -/
theorem finsum_vertexSurplus_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        vertexSurplus ((G : Face (polar P)) : Set (Dual ℝ E)) =
      fl[P, 1, 5] - 5 * f[P, 1] := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_vertexSurplus_facets (hP.polytopeSet_polar h0),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 5) (a' := 5) (b' := 1) (by omega) (by omega),
    natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)]

/-- `∑_G e_G = 2 f_1 - 5 n`, with `f_3(Q) = f_1` and `f_4(Q) = n`. -/
theorem finsum_facetSurplus_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        facetSurplus ((G : Face (polar P)) : Set (Dual ℝ E)) =
      2 * f[P, 2] - 5 * f[P, 1] := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_facetSurplus_facets (hP.polytopeSet_polar h0) (finrank_vectorSpan_polar hP h5),
    natCard_rank_polar hP h0 (j := 2) (k := 4) (by omega),
    natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)]

/-- `∑_G f_{03}(G) = 2 f_{14}`, with `f_{03}(Q) = f_{14}`. -/
theorem finsum_natCard_flag_zero_three_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        (Nat.card {p : Face ((G : Face (polar P)) : Set (Dual ℝ E)) ×
          Face ((G : Face (polar P)) : Set (Dual ℝ E)) //
          p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) = 2 * fl[P, 2, 5] := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_natCard_flag_zero_three_facets (hP.polytopeSet_polar h0)
      (finrank_vectorSpan_polar hP h5),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 4) (a' := 5) (b' := 2) (by omega) (by omega)]

/-- `∑_G z_G = 2 f_{14} - 2 f_{04} - f_{03}`. -/
theorem finsum_flagDefect_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        flagDefect ((G : Face (polar P)) : Set (Dual ℝ E)) =
      2 * fl[P, 2, 5] - 2 * fl[P, 1, 5] - fl[P, 1, 4] := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_flagDefect_facets (hP.polytopeSet_polar h0) (finrank_vectorSpan_polar hP h5),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 4) (a' := 5) (b' := 2) (by omega) (by omega),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 5) (a' := 5) (b' := 1) (by omega) (by omega),
    natCard_flag_pair_polar hP h0 (a := 2) (b := 5) (a' := 4) (b' := 1) (by omega) (by omega)]

/-- `Δ₂(Q) = f_{24} - 3 f_2`: the polygon excess of `Q` in flag form,
`f_{02}(Q) = f_{24}` and `f_2(Q) = f_2`. -/
theorem twoFaceExcess_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    twoFaceExcess (polar P) = fl[P, 3, 5] - 3 * f[P, 3] := by
  classical
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hQ := hP.polytopeSet_polar h0
  have := hQ.finite_face
  have := Fintype.ofFinite {C : Face (polar P) // C.rank = 3}
  rw [twoFaceExcess, ← natCard_flag_pair_polar hP h0 (a := 1) (b := 3) (a' := 5) (b' := 3)
      (by omega) (by omega),
    ← natCard_rank_polar hP h0 (j := 3) (k := 3) (by omega),
    natCard_flag_vertex_twoFace_eq_finsum hQ, Nat.cast_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

/-- The polygon defect of `Q = P°` at the core point `0` of `Q`, as in `finsum_polygonDefect_polar`
with `c = 0`, equals the polygon defect `V` of `P`. -/
theorem finsum_polygonDefect_polar_zero (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ D : {D : Face (polar P) // D.rank = 3},
        (((extremePoints ℝ (D : Set (Dual ℝ E))).ncard : ℤ) - 3) *
          ((Nat.card {G : Face (polar P) // D ≤ G ∧ G.rank = 5} : ℤ) - 3) =
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h := finsum_polygonDefect_polar hP h5 (c := 0) (by simpa using h0)
  have himg : (fun y : E ↦ y - 0) '' P = P := by simp
  generalize (fun y : E ↦ y - 0) '' P = S at h himg
  subst himg
  exact h

/-- `∑_G Δ₂(G) = 3 Δ₂(Q) + V`, with `V` the `φ`-form polygon defect
of `P` (`finsum_polygonDefect_polar`). -/
theorem finsum_twoFaceExcess_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        twoFaceExcess ((G : Face (polar P)) : Set (Dual ℝ E)) =
      3 * twoFaceExcess (polar P) +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_twoFaceExcess_facets (hP.polytopeSet_polar h0), twoFaceExcess,
    finsum_polygonDefect_polar_zero hP h5 h0]

/-- `∑_G g_G = 2 f_{14} - 3 f_{04} - 6 f_1 + 10 n`. Check on the
five-cube: `640 - 480 - 480 + 320 = 0`. -/
theorem finsum_toricG2_facets_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        toricG2 ((G : Face (polar P)) : Set (Dual ℝ E)) =
      2 * fl[P, 2, 5] - 3 * fl[P, 1, 5] - 6 * f[P, 2] + 10 * f[P, 1] := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [finsum_toricG2_facets (hP.polytopeSet_polar h0) (finrank_vectorSpan_polar hP h5),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 4) (a' := 5) (b' := 2) (by omega) (by omega),
    natCard_flag_pair_polar hP h0 (a := 1) (b := 5) (a' := 5) (b' := 1) (by omega) (by omega),
    natCard_rank_polar hP h0 (j := 2) (k := 4) (by omega),
    natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)]

end PolytopeSet

end KalaiD5
