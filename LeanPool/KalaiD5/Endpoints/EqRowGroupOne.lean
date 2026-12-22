/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Endpoints.EighteenPotentials
public import LeanPool.KalaiD5.Endpoints.SixteenGap
public import LeanPool.KalaiD5.Recognition.FullProductsResidual

/-!
# The equality rows closed by the sixteen-excess and large-shore lemmas

* `Residual.dual_noFullA`: the polar of a residual `P` with `s(P) ≤ 243` has no full facet of type
  `Δ₃ × Δ₁`.
* `eqRow_sixteen_twentyFour_twentySix`: `EqRow 16 24 ∧ EqRow 16 26`, by the sixteen-vertex excess
lemma (d).
* `eqRow_twentyFour_twentySix_sixteen`: `EqRow 24 16 ∧ EqRow 26 16`, by the sixteen-vertex excess
lemma (c).
* `eqRow_sixteen_twentyTwo`, `eqRow_twentyTwo_sixteen`: the rows `(16,22)` and `(22,16)`, by
  the sixteen-vertex excess lemma and the sixteen-vertex gap theorem (c).
* `eqRow_eighteen_large`: the rows `(18,22)`, `(22,18)`, `(18,24)`, `(24,18)`, by
  the larger-opposite-shores lemmas (`CentralAt.fv_one_lt_of_fv_five_eq_eighteen`).

The fourteen-row lemmas are not needed here: `eqRow_fourteen` covers them.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The polar of a residual `P` with `s(P) ≤ 243` has no full facet of type `Δ₃ × Δ₁`. -/
theorem Residual.dual_noFullA {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (hR : Residual P) (h243 : faceCount P ≤ 243) :
    ∀ G : Face (polar P), IsFullFacet G →
      ¬ CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1) := by
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  exact hR.dual.not_combEquiv_three_one (hP.polytopeSet_polar (hc.core_zero hP hfull))
    hP.fullDim_polar (centralAt_polar hc) h5' (by rw [faceCount_polar hP hfull hc]; exact h243)

/-- **(16,24), (16,26)**: the sixteen-vertex excess lemma (d) at `q = 0` (`x + y = 40` resp. `30`).
-/
theorem eqRow_sixteen_twentyFour_twentySix : EqRow 16 24 ∧ EqRow 16 26 := by
  refine ⟨fun hP hfull hc h5 hR h243 hn hm ↦ ?_, fun hP hfull hc h5 hR h243 hn hm ↦ ?_⟩ <;>
  · obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
    have hA := hR.primal.not_combEquiv_three_one hP hfull hc h5 h243.le
    obtain ⟨h1, h2⟩ := hc.excess_bounds_of_vertices_eq_sixteen_of_noFullA hP hfull h5 hA hn
    omega

/-- **(24,16), (26,16)**: the sixteen-vertex excess lemma (c) at `q = 0`. -/
theorem eqRow_twentyFour_twentySix_sixteen : EqRow 24 16 ∧ EqRow 26 16 := by
  refine ⟨fun hP hfull hc h5 hR h243 hn hm ↦ ?_, fun hP hfull hc h5 hR h243 hn hm ↦ ?_⟩ <;>
  · obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
    have hA := Residual.dual_noFullA hP hfull hc h5 hR h243.le
    obtain ⟨h1, h2⟩ := hc.excess_bounds_of_facets_eq_sixteen_of_noFullA hP hfull h5 hA hm
    omega

/-- **(16,22)**: the sixteen-vertex excess lemma (d) and the general sixteen-vertex gap theorem
(`thirty_six_le_excess_of_ncard_eq_sixteen`) at `q = 0`: `x + y ≥ 36 + 17 > 50`. -/
theorem eqRow_sixteen_twentyTwo : EqRow 16 22 := by
  intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  have hA := hR.primal.not_combEquiv_three_one hP hfull hc h5 h243.le
  obtain ⟨h1, -⟩ := hc.excess_bounds_of_vertices_eq_sixteen_of_noFullA hP hfull h5 hA hn
  have h16 : (extremePoints ℝ P).ncard = 16 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h36 := hc.thirty_six_le_excess_of_ncard_eq_sixteen hP hfull h5 h16 hA
    fun G hG R a ↦ hR.primal.noFullPyramid h5 G hG R a
  omega

/-- **(22,16)**: the same at the polar. -/
theorem eqRow_twentyTwo_sixteen : EqRow 22 16 := by
  intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
  obtain ⟨hq, hxy, -⟩ := hc.sublevel_ledger hP hfull h5
  have hA := Residual.dual_noFullA hP hfull hc h5 hR h243.le
  obtain ⟨h1, -⟩ := hc.excess_bounds_of_facets_eq_sixteen_of_noFullA hP hfull h5 hA hm
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h16 : (extremePoints ℝ (polar P)).ncard = 16 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    have h2 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP (hc.core_zero hP hfull) (j := 5) (k := 1) (by omega)
    omega
  have h36 := (centralAt_polar hc).thirty_six_le_excess_of_ncard_eq_sixteen hQ hP.fullDim_polar
    h5' h16 hA fun G hG R a ↦ hR.dual.noFullPyramid h5' G hG R a
  omega

/-- **(18,22), (18,24) and (22,18), (24,18)**: the larger-opposite-shores lemmas cover `q = 0`. -/
theorem eqRow_eighteen_large :
    (EqRow 18 22 ∧ EqRow 22 18) ∧ (EqRow 18 24 ∧ EqRow 24 18) := by
  refine ⟨⟨fun hP hfull hc h5 _ h243 hn hm ↦ ?_, fun hP hfull hc h5 _ h243 hn hm ↦ ?_⟩,
    ⟨fun hP hfull hc h5 _ h243 hn hm ↦ ?_, fun hP hfull hc h5 _ h243 hn hm ↦ ?_⟩⟩
  · have := hc.fv_five_lt_of_fv_one_eq_eighteen hP hfull h5 h243.le hn; omega
  · have := hc.fv_one_lt_of_fv_five_eq_eighteen hP hfull h5 h243.le hm; omega
  · have := hc.fv_five_lt_of_fv_one_eq_eighteen hP hfull h5 h243.le hn; omega
  · have := hc.fv_one_lt_of_fv_five_eq_eighteen hP hfull h5 h243.le hm; omega

end KalaiD5
