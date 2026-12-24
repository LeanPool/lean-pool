/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReverseTop
public import Mathlib.Probability.Moments.Basic

/-! Stationary two-time Gaussian laws and tails for Brownian tail route Step 5,
using `eq:BDPstatcoupling` and KH `cor:BLPP-Burke`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The two one-sided Gaussian tail bounds obtained from the Gaussian MGF
and Chernoff's inequality (Brownian tail route Step 5). -/
theorem measure_tails_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {h : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 h) μ) (hh : 0 < h) (x : ℝ) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ X ω} ≤ Real.exp (-(x ^ 2) / (2 * (h : ℝ))) ∧
      μ.real {ω | X ω ≤ -x} ≤ Real.exp (-(x ^ 2) / (2 * (h : ℝ))) := by
  have hhR : 0 < (h : ℝ) := hh
  -- The explicit positive MGF supplies exponential integrability at every tilt.
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply mgf_pos_iff.mp
    rw [mgf_gaussianReal hX t]
    exact Real.exp_pos _
  constructor
  · -- Optimize the upper Chernoff bound at x/h, including x = 0.
    have hupper := measure_ge_le_exp_mul_mgf x (div_nonneg hx hhR.le) (hint (x / h))
    rw [mgf_gaussianReal hX, ← Real.exp_add] at hupper
    have hexp : -(x / (h : ℝ)) * x + (0 * (x / h) + h * (x / h) ^ 2 / 2) =
        -(x ^ 2) / (2 * (h : ℝ)) := by
      field_simp [hhR.ne']
      ring
    rwa [hexp] at hupper
  · -- Optimize the lower Chernoff bound at -x/h on the same variable.
    have hlower := measure_le_le_exp_mul_mgf (-x)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hhR.le) (hint (-x / h))
    rw [mgf_gaussianReal hX, ← Real.exp_add] at hlower
    have hexp : -(-x / (h : ℝ)) * -x + (0 * (-x / h) + h * (-x / h) ^ 2 / 2) =
        -(x ^ 2) / (2 * (h : ℝ)) := by
      field_simp [hhR.ne']
      ring
    rwa [hexp] at hlower

end ProbabilityTheory

namespace PathLaws.DL

/-- A centered stationary rectangle increment has variance equal to its
duration, including both zero endpoints (`eq:BDPstatcoupling`, KH
`cor:BLPP-Burke`, Brownian tail route Step 5). Both values use the same input. -/
theorem coupledRectangleValue_centered_increment_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (r : ℝ) (hr : 0 < r) (s T : ℝ≥0) (hs : s ≤ T) :
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
      (rectangleBrownianInputLaw n P)
    let h := T - s
    HasLaw (fun eg => coupledRectangleValue n r r hr T eg -
      coupledRectangleValue n r r hr s eg - r * (h : ℝ)) (gaussianReal 0 h) μ₁ := by
  dsimp only
  let h := T - s
  let R := fun M : StationaryOCY.LastPassageModel n.val =>
    (fun i => boundaryIncrement i M,
      fun i => rectanglePathDilation r hr (rectangleBrownianInput M i))
  let f := fun eg => coupledRectangleValue n r r hr T eg -
    coupledRectangleValue n r r hr s eg - r * (h : ℝ)
  -- The entire common input, including the unscaled exponential vector, has μ₁ law.
  have hR := shortExit_rectangle_input_hasLaw n r hr P hB hind
  obtain ⟨D, _, hD, hidentity⟩ :=
    exists_reverse_top_brownian_path n T r hr P hB hind
  have hhT : h ≤ T := tsub_le_self
  have htime : T - h = s := tsub_tsub_cancel_of_le hs
  -- Specialize the simultaneous reverse-top identity to the duration T-s.
  have heq : (fun M => f (R M)) =ᵐ[P] (fun M => D M h) := by
    filter_upwards [hidentity] with M hM
    simpa only [f, R, htime] using hM h hhT
  have hlaw : HasLaw (fun M => f (R M)) (gaussianReal 0 h) P :=
    (hD.toIsPreBrownianReal.hasLaw_eval h).congr heq
  -- Transport the measurable two-time difference, rather than its separate marginals.
  have hf : Measurable f :=
    ((measurable_coupledRectangleValue n r r hr T).sub
      (measurable_coupledRectangleValue n r r hr s)).sub_const _
  exact HasLaw.comp_of_hasLaw_comp hf.aemeasurable hR HasLaw.id hlaw

/-- The union of opposite Gaussian tails at two positive stationary rates
on the identical rectangle input costs at most twice the Gaussian bound
(`eq:BDPstatcoupling`, KH `cor:BLPP-Burke`, Brownian tail route Step 5). -/
theorem coupledRectangleValue_centered_increment_tails_le (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (rPlus rMinus : ℝ) (hrPlus : 0 < rPlus) (hrMinus : 0 < rMinus)
    (s T : ℝ≥0) (hs : s < T) (x : ℝ) (hx : 0 ≤ x) :
    let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
      (rectangleBrownianInputLaw n P)
    let h := T - s
    μ₁.real {eg | x ≤ coupledRectangleValue n rPlus rPlus hrPlus T eg -
        coupledRectangleValue n rPlus rPlus hrPlus s eg - rPlus * (h : ℝ) ∨
      coupledRectangleValue n rMinus rMinus hrMinus T eg -
        coupledRectangleValue n rMinus rMinus hrMinus s eg - rMinus * (h : ℝ) ≤ -x} ≤
      2 * Real.exp (-(x ^ 2) / (2 * (h : ℝ))) := by
  dsimp only
  let μ₁ := (Measure.pi (fun _ : Fin n.val => expMeasure 1)).prod
    (rectangleBrownianInputLaw n P)
  have hplus := coupledRectangleValue_centered_increment_hasLaw n P hB hind rPlus hrPlus s T hs.le
  have hminus := coupledRectangleValue_centered_increment_hasLaw n P hB hind rMinus hrMinus s T
    hs.le
  have : IsProbabilityMeasure μ₁ := hplus.isProbabilityMeasure
  have hh : 0 < T - s := tsub_pos_iff_lt.mpr hs
  -- Each tail uses its own marginal law on the same probability space.
  have hupper := (measure_tails_le_of_hasLaw_gaussianReal hplus hh x hx).1
  have hlower := (measure_tails_le_of_hasLaw_gaussianReal hminus hh x hx).2
  -- The union bound requires no independence between the rates.
  exact (measureReal_union_le _ _).trans ((add_le_add hupper hlower).trans_eq (by ring))

end PathLaws.DL

end
