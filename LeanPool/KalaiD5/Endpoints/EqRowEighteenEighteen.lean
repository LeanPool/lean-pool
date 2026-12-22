/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.BalancedShore
public import LeanPool.KalaiD5.Endpoints.EighteenEighteenThirty
public import LeanPool.KalaiD5.Endpoints.EqAssembly

/-!
# The row `(18, 18)` of the equality target

* `CentralAt.false_of_eighteen_eighteen_of_excess_eq_thirty`: no residual `P` with `f₀ = f₄ = 18`
and
  `x(P) = x(P°) = 30` exists. The orientation `r ≤ s` is the choice of the shore `P` or `P°`; the
  `CentralAt.false_of_eighteen_eighteen_shore` is applied to the one of smaller charge sum.
* `eqRow_eighteen_eighteen`: `EqRow 18 18`, from `CentralAt.excess_eq_thirty_of_eighteen_eighteen`
  and the previous theorem.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- No residual `P` with `f₀ = f₄ = 18` and
`x(P) = x(P°) = 30` exists. The orientation `r ≤ s` is the choice of the shore `P` or `P°`;
`U_(P°°) = U_P` comes from the slack identity at `P` and at `P°`. -/
theorem false_of_eighteen_eighteen_of_excess_eq_thirty [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hR : Residual P) (hn : fv P 1 = 18) (hm : fv P 5 = 18) (hx : excess P = 30)
    (hy : excess (polar P) = 30) : False := by
  have h0 := hc.core_zero hP hfull
  have hQ : PolytopeSet (polar P) := hP.polytopeSet_polar h0
  have hfQ : FullDim (polar P) := hP.fullDim_polar
  have hcQ : CentralAt 0 (polar P) := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  rcases le_total (chargeSum P) (chargeSum (polar P)) with hrs | hrs
  · exact false_of_eighteen_eighteen_shore hP hfull hc h5 (hR.primal.noFullPyramid h5) hn hm hx
      hy hrs
  · have e1 : fv (polar P) 1 = fv P 5 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
    have e5 : fv (polar P) 5 = fv P 1 := by
      exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
    have hsQ : faceCount (polar P) = faceCount P := faceCount_polar_eq hP h0
    obtain ⟨hqP, hEP, -, -, -, -, -, -, hgP⟩ := hc.sublevel_ledger hP hfull h5
    obtain ⟨hqQ, hEQ, -, -, -, -, -, -, hgQ⟩ := hcQ.sublevel_ledger hQ hfQ h5Q
    have hVQ := polygonDefect_polar hP hfull hc h5
    rw [hsQ] at hqQ
    exact false_of_eighteen_eighteen_shore hQ hfQ hcQ h5Q (hR.dual.noFullPyramid h5Q)
      (by omega) (by omega) hy (by omega) (by omega)

end CentralAt

/-- `EqRow 18 18`. -/
theorem eqRow_eighteen_eighteen : EqRow 18 18 := by
  intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
  obtain ⟨hx, hy⟩ :=
    CentralAt.excess_eq_thirty_of_eighteen_eighteen hP hfull hc h5 hR h243 hn hm
  exact CentralAt.false_of_eighteen_eighteen_of_excess_eq_thirty hP hfull hc h5 hR hn hm hx hy

end KalaiD5
