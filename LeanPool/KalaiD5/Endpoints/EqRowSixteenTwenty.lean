/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyApex
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyPyramids
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyProfile
public import LeanPool.KalaiD5.LocalGeometry.SixFacetPolar
public import LeanPool.KalaiD5.Recognition.FullProductsResidual

/-!
# The saturated `(16, 20)` profile is excluded; the rows `(16, 20)` and `(20, 16)` at equality

* `CentralAt.false_of_sixteen_twenty_saturated`: no full-dimensional polytope `X` centred at `0` in
  a five-dimensional space has sixteen vertices, twenty facets, `x(X) = 36`, `x(X°) = 24`, no full
  facet of type `Δ₃ × Δ₁` and no full facet that is a pyramid. By `sixteen_twenty_pyramids`, every
  facet of `X°` has `g = 0` and the hypotheses of the apex proposition hold; that gives a vertex `v`
  with `α^N_v = 2` at every facet `N ∋ v`, and the polar facet `{v}^◇` of `X°` has
  `g = 3 (v_G - e_G) + 10 ≡ 1 (mod 3)`, against `g = 0`.
* `eqRow_sixteen_twenty`: `EqRow 16 20 ∧ EqRow 20 16`. The row `(20, 16)` is the row `(16, 20)` for
  the polar `P°`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- No full-dimensional polytope `X` centred at `0` in a
five-dimensional space has sixteen vertices, twenty facets, `x(X) = 36`, `x(X°) = 24`, no full facet
combinatorially equivalent to `Δ₃ × Δ₁` and no full facet that is a pyramid. -/
theorem CentralAt.false_of_sixteen_twenty_saturated {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 20) (hx : excess X = 36)
    (hy : excess (polar X) = 24)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    False := by
  obtain ⟨hτ, hgY, hN, hH⟩ := hc.sixteen_twenty_pyramids hX hfull h5 h16 hm hx hy hA hpyr
  obtain ⟨v, hv, hdeg⟩ :=
    hc.exists_vertex_degreeExcess_eq_two_of_sevenPyramids hX hfull h5 hm hτ.le hN hH
  obtain ⟨G, hG, hg⟩ :=
    hX.exists_facet_polar_toricG2_eq_of_degreeExcess_eq_two h5 (hc.core_zero hX hfull) hv hdeg
  have := hgY G hG
  omega

/-- The equality contracts `EqRow 16 20` and `EqRow 20 16`. -/
theorem eqRow_sixteen_twenty : EqRow 16 20 ∧ EqRow 20 16 := by
  refine ⟨fun {F} _ _ _ {P} hP hfull hc h5 hR h243 hn hm ↦ ?_,
    fun {F} _ _ _ {P} hP hfull hc h5 hR h243 hn hm ↦ ?_⟩
  · have h16 : (extremePoints ℝ P).ncard = 16 := by
      have := hP.fv_one_eq_ncard_extremePoints; omega
    obtain ⟨hx, hy, -, -⟩ := hc.sixteen_twenty_profile hP hfull h5 hR.primal h243 hn hm
    exact hc.false_of_sixteen_twenty_saturated hP hfull h5 h16 hm hx hy
      (hR.primal.not_combEquiv_three_one hP hfull hc h5 h243.le)
      (fun G hG R a ↦ hR.primal.noFullPyramid h5 G hG R a)
  · have h0 := hc.core_zero hP hfull
    have hQ := hP.polytopeSet_polar h0
    have hQfull := hP.fullDim_polar
    have hcQ := centralAt_polar hc
    have h5' : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
    have e1 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    have e5 : fv (polar P) 5 = fv P 1 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
    have h16 : (extremePoints ℝ (polar P)).ncard = 16 := by
      have := hQ.fv_one_eq_ncard_extremePoints; omega
    have h243' : faceCount (polar P) = 243 := by rw [faceCount_polar hP hfull hc]; exact h243
    obtain ⟨hx, hy, -, -⟩ := hcQ.sixteen_twenty_profile hQ hQfull h5' hR.dual h243'
      (by omega) (by omega)
    exact hcQ.false_of_sixteen_twenty_saturated hQ hQfull h5' h16 (by omega) hx hy
      (hR.dual.not_combEquiv_three_one hQ hQfull hcQ h5' h243'.le)
      (fun G hG R a ↦ hR.dual.noFullPyramid h5' G hG R a)

end KalaiD5
