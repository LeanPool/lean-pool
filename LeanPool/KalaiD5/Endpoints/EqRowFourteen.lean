/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.RowFourteenSaturated
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareFull

/-!
# The saturated fourteen-vertex shore is impossible at `s = 243`

* `CentralAt.false_of_ncard_eq_fourteen_of_faceCount_eq`: a full-dimensional polytope `X` centred
  at `0` in a five-dimensional space with `f₀(X) = 14`, `s(X) = 243` and the residual facts
  `ResidualSide X` does not exist. Only R4 is used (`ResidualSide.noFullPyramid`): for `f₄ ≤ 20`
  the saturated shore has a full facet of signature `(2, 3, 4, 3)`, which forces `s(X) ≥ 247`; for
  `21 ≤ f₄` the saturated shore is excluded outright.
* `eqRow_fourteen`: `EqRow 14 m ∧ EqRow m 14` for every integer `m`, the first conjunct of
  `EqContracts`. The row `(m, 14)` is the row `(14, m)` for the polar `P°`.

The hypotheses `fv X 5 ≤ 18` and `ResidualSide (polar X)` are not needed.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A full-dimensional polytope `X` centred at `0` in a
five-dimensional space with fourteen vertices, `s(X) = 243` and the residual facts for `X` does not
exist. -/
theorem CentralAt.false_of_ncard_eq_fourteen_of_faceCount_eq [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h14 : (extremePoints ℝ X).ncard = 14) (h243 : faceCount X = 243) (hR : ResidualSide X) :
    False := by
  have hpyr := hR.noFullPyramid h5
  rcases le_or_gt (fv X 5) 20 with h20 | h21
  · obtain ⟨F, hF, hv, hu, hz, he⟩ :=
      hc.exists_isFullFacet_P0_polar_of_ncard_eq_fourteen hX hfull h5 h14 h20 h243.le hpyr
    have := (hc.two_hundred_forty_seven_le_faceCount_of_isFullFacet_P0_polar hX hfull h5 hF hv hu
      hz he (hpyr F hF)).2.2
    omega
  · exact hc.false_of_ncard_eq_fourteen_of_twenty_one_le hX hfull h5 h14 h21 h243.le hpyr

/-- **The saturated fourteen-row**: `EqRow 14 m` and `EqRow m 14` hold
for every integer `m`. This is the first conjunct of `EqContracts`. -/
theorem eqRow_fourteen : ∀ m : ℤ, EqRow 14 m ∧ EqRow m 14 := by
  intro m
  refine ⟨fun {F} _ _ _ {P} hP hfull hc h5 hR h243 hn _ ↦ ?_,
    fun {F} _ _ _ {P} hP hfull hc h5 hR h243 _ hm ↦ ?_⟩
  · refine hc.false_of_ncard_eq_fourteen_of_faceCount_eq hP hfull h5 ?_ h243 hR.primal
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  · have h0 := hc.core_zero hP hfull
    have hQ := hP.polytopeSet_polar h0
    have e1 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    refine (centralAt_polar hc).false_of_ncard_eq_fourteen_of_faceCount_eq hQ hP.fullDim_polar
      (by rw [Subspace.dual_finrank_eq, h5]) ?_ (by rw [faceCount_polar hP hfull hc, h243])
      hR.dual
    have := hQ.fv_one_eq_ncard_extremePoints
    omega

end KalaiD5
