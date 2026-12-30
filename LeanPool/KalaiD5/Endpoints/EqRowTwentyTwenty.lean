/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.EqAssembly
public import LeanPool.KalaiD5.Endpoints.TwentyTwentyShore
public import LeanPool.KalaiD5.Endpoints.TwentyTwentyBudgets
public import LeanPool.KalaiD5.Endpoints.TwentyTwentyNodes
public import LeanPool.KalaiD5.Endpoints.BoundTwentyTwenty
public import LeanPool.KalaiD5.Endpoints.ProductSquarePayment
public import LeanPool.KalaiD5.Endpoints.SourceLedger
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacityPairs
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv

/-!
# The saturated `(20, 20)` shore is impossible

The proofs are fed by the ledger, budget and node lemmas.

* `CentralAt.false_of_twenty_twenty_shore`: no saturated shore `X` (`f₀ = f₄ = 20`,
  `x(X) = x(X°) = 20`) with `U_X ≤ U_{X°}` exists;
* `CentralAt.false_of_twenty_twenty_of_excess_eq_twenty`: the same for a residual `P`, by passing to
  the polar when `U_P > U_Q`;
* `eqRow_twenty_twenty`: `EqRow 20 20`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- There is no saturated shore `X` with `U_X ≤ U_{X°}`. -/
theorem false_of_twenty_twenty_shore [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20)
    (hm : fv X 5 = 20) (hx : excess X = 20) (hy : excess (polar X) = 20)
    (hrs : chargeSum X ≤ chargeSum (polar X)) : False := by
  have h20 : (extremePoints ℝ X).ncard ≤ 20 := by
    have := hX.fv_one_eq_ncard_extremePoints
    omega
  obtain ⟨-, -, -, hk0, hV0, hslack, hT, hS, hG, hGτ, hr2, -, -⟩ :=
    twenty_twenty_shore_ledger hX hfull hc h5 hn hm hx hy
  obtain ⟨hb1, hb2, -, hb3, hb4, hb5, hb6⟩ := twenty_twenty_budgets hX hfull hc h5 hn hm hx hy
  have hpay := ncard_typeD_mul_le_polygonDefect hX hfull hc h5 h20
  refine arith_twenty_twenty_shore (U1 := ∀ π : AntipodalPairs X 5, pairCharge π ≤ 1)
    hk0 hV0 hslack hT hG hGτ hr2 hrs hb1 hb2 hb3 hb4 (by omega) hpay
    (fun hs3 π ↦ ?_) (fun hU ↦ (hb6 hU).1) (fun hU hsr ↦ (hb6 hU).2 hsr)
    (fun hd ↦ ncard_large_nodes_le_seven hX hfull hc h5 h20 (by exact_mod_cast hd))
    (fun hj ↦ ?_) (fun hτ ↦ ?_) (fun hτ ↦ ?_)
  · -- core capacity: `2 u ≤ s ≤ 3`
    have := hc.two_mul_pairLift_charge_le hX hfull h5 π
    change 2 * pairCharge π ≤ chargeSum (polar X) at this
    omega
  · -- the `E2`-`D` lemma at a facet with `(v, u) = (4, 1)`
    obtain ⟨π, hπ1, hπ4⟩ := Set.nonempty_of_ncard_ne_zero (s := {π : AntipodalPairs X 5 |
      pairCharge π = 1 ∧ pairLift vertexSurplus vertexSurplus_neg π = 4}) (by omega)
    induction π using Quotient.inductionOn with
    | h G => exact ncard_typeD_le_two_of_E2 hX hfull hc h5 h20 G.property hπ4 hπ1
  · -- stress gap (c)
    have := (hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hX hfull h5 hτ).2
    rwa [← polygonDefect_eq_finsum] at this
  · -- stress gap (d)
    have := hc.fourteen_le_coupling_sum_of_toricTau_eq_two hX hfull h5 hτ
    rwa [← polygonDefect_eq_finsum] at this

/-- No residual `P` with `f₀ = f₄ = 20` and
`x(P) = x(Q) = 20`. The shore is `P` if `U_P ≤ U_Q`, and `Q` otherwise, where
`U_{Q°} = U_P > U_Q` comes from the slack identity at `P` and at `Q` and `V(Q) = V(P)`. The
hypothesis `Residual P` is not used. -/
theorem false_of_twenty_twenty_of_excess_eq_twenty [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    (hn : fv P 1 = 20) (hm : fv P 5 = 20) (hx : excess P = 20) (hy : excess (polar P) = 20)
    (_hR : Residual P) : False := by
  rcases le_or_gt (chargeSum P) (chargeSum (polar P)) with hrs | hrs
  · exact false_of_twenty_twenty_shore hP hfull hc h5 hn hm hx hy hrs
  · have h0 := hc.core_zero hP hfull
    have hQ := hP.polytopeSet_polar h0
    have hfQ : FullDim (polar P) := hP.fullDim_polar
    have hcQ : CentralAt 0 (polar P) := centralAt_polar hc
    have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
    have e1 : fv (polar P) 1 = fv P 5 := by exact_mod_cast natCard_rank_polar hP h0 (by omega)
    have e5 : fv (polar P) 5 = fv P 1 := by exact_mod_cast natCard_rank_polar hP h0 (by omega)
    have hsQ : faceCount (polar P) = faceCount P := faceCount_polar_eq hP h0
    have hVQ := polygonDefect_polar hP hfull hc h5
    obtain ⟨hqP, hEP, -, -, -, -, -, -, hBP⟩ := hc.sublevel_ledger hP hfull h5
    obtain ⟨hqQ, hEQ, -, -, -, -, -, -, hBQ⟩ := hcQ.sublevel_ledger hQ hfQ h5Q
    rw [hsQ] at hqQ
    rw [hVQ] at hBQ
    exact false_of_twenty_twenty_shore hQ hfQ hcQ h5Q (by omega) (by omega) hy (by omega)
      (by omega)

end CentralAt

/-- `EqRow 20 20`. -/
theorem eqRow_twenty_twenty : EqRow 20 20 := by
  intro F _ _ _ P hP hfull hc h5 hR h243 hn hm
  obtain ⟨hx, hy⟩ := CentralAt.excess_eq_twenty_of_twenty_twenty hP hfull hc h5 h243.le hn hm
  exact CentralAt.false_of_twenty_twenty_of_excess_eq_twenty hP hfull hc h5 hn hm hx hy hR

end KalaiD5
