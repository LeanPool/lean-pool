/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacity

/-!
# The congruence when every vertex lies in six facets; the polarity step

* `PolytopeSet.toricG2_eq_of_facetExcess_eq_two`: if `β_w = 2` at every vertex `w` of a
  four-polytope `Y`, then `g = 3 (v - e) + 10`; from `sum_facetExcess` and
  `toricG2_eq_of_finrank_eq_four`.
* `PolytopeSet.exists_facet_polar_toricG2_eq_of_degreeExcess_eq_two`: if `α^F_w = 2` at every
  facet `F ∋ w` of a five-polytope `P` with core point `0`, the polar facet `{w}^◇` of `P°` has
  `g = 3 (v - e) + 10`. No vertex figure is formed; the proof uses the label exchange
  `degreeExcess_polarFace_eq_facetExcess` and the face-reversing equivalence `polarFaceEquiv`.

All comparisons are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If every vertex of a four-polytope `Y` lies in six facets
(`β_w = 2`), then `g = 3 (v - e) + 10`. -/
theorem PolytopeSet.toricG2_eq_of_facetExcess_eq_two {Y : Set E} (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4)
    (hβ : ∀ w ∈ extremePoints ℝ Y, facetExcess Y w = 2) :
    toricG2 Y = 3 * (vertexSurplus Y - facetSurplus Y) + 10 := by
  have hs := hY.sum_facetExcess h4
  rw [Finset.sum_congr rfl fun w hw ↦ hβ w (hY.extremePoints_finite.mem_toFinset.1 hw),
    Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hY.extremePoints_finite] at hs
  have hg := hY.toricG2_eq_of_finrank_eq_four h4
  rw [vertexSurplus] at hg ⊢
  linarith

/-- If `w` is a vertex of a five-polytope `P` with core point `0` and
`α^F_w = 2` at every facet `F ∋ w`, then the polar facet `{w}^◇` of `P°` has
`g = 3 (v - e) + 10`. -/
theorem PolytopeSet.exists_facet_polar_toricG2_eq_of_degreeExcess_eq_two [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {w : E} (hw : w ∈ extremePoints ℝ P)
    (hdeg : ∀ F : Face P, F.rank = 5 → w ∈ (F : Set E) → degreeExcess (F : Set E) w = 2) :
    ∃ G : Face (polar P), G.rank = 5 ∧
      toricG2 (G : Set (Module.Dual ℝ E)) =
        3 * (vertexSurplus (G : Set (Module.Dual ℝ E)) -
          facetSurplus (G : Set (Module.Dual ℝ E))) + 10 := by
  have hQ : PolytopeSet (polar P) := hP.polytopeSet_polar h0
  let W : Face P := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hw⟩
  have hW1 : W.rank = 1 := (Face.rank_eq_one_iff hP W).2 ⟨w, hw, rfl⟩
  let G : Face (polar P) := OrderDual.ofDual (polarFaceEquiv hP h0 W)
  have hGW : (G : Set (Module.Dual ℝ E)) = polarFace P {w} := rfl
  have hG5 : G.rank = 5 := by
    have := rank_add_rank_polarFaceEquiv hP h0 W
    rw [hW1, h5] at this
    change (OrderDual.ofDual (polarFaceEquiv hP h0 W)).rank = 5
    omega
  have hGp : PolytopeSet (G : Set (Module.Dual ℝ E)) := G.isFaceOf.polytopeSet hQ
  have hG4 : finrank ℝ (vectorSpan ℝ (G : Set (Module.Dual ℝ E))) = 4 :=
    G.finrank_vectorSpan_of_rank_eq_add_one hG5
  refine ⟨G, hG5, hGp.toricG2_eq_of_facetExcess_eq_two hG4 fun y hy ↦ ?_⟩
  have hyQ : y ∈ extremePoints ℝ (polar P) :=
    G.isFaceOf.isExtreme.extremePoints_subset_extremePoints hy
  let Y : Face (polar P) := ⟨{y}, convex_singleton _, isExtreme_singleton.2 hyQ⟩
  have hY1 : Y.rank = 1 := (Face.rank_eq_one_iff hQ Y).2 ⟨y, hyQ, rfl⟩
  let F : Face P := (polarFaceEquiv hP h0).symm (OrderDual.toDual Y)
  have hFY : OrderDual.ofDual (polarFaceEquiv hP h0 F) = Y := by
    simp [F]
  have hFy : polarFace P (F : Set E) = {y} := by
    rw [← coe_polarFaceEquiv hP h0 F, hFY]
    rfl
  have hF5 : F.rank = 5 := by
    have := rank_add_rank_polarFaceEquiv hP h0 F
    rw [hFY, hY1, h5] at this
    omega
  have hyG : y ∈ polarFace P {w} := hGW ▸ (extremePoints_subset hy)
  have hwF : w ∈ (F : Set E) := (mem_polarFace_singleton_iff hP h0 hF5 hw hFy).1 hyG
  have hex := (degreeExcess_polarFace_eq_facetExcess hP h5 h0 hF5 hw hwF hFy).2
  rw [hGW, hex]
  exact hdeg F hF5 hwF

end KalaiD5
