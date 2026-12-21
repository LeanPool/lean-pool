/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleRateDilation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleLikelihood
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.GaussianBoundaryMoment

/-! # Brownian mixed rectangle MGF -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The actual finite Brownian rectangle has the two-rate exponential moment
and logarithmic moment, including integrability (Brownian tail route, Step 1;
EJS `PLMId`, and `eq:BDPstatcoupling`). -/
theorem integrable_integral_log_exp_rateRectangleValue (n : ℕ+) (T : ℝ≥0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P) :
    let ν := rectangleBrownianInputLaw n P
    let μ := (Measure.pi (fun _ : Fin n.val => expMeasure b)).prod ν
    let f := fun eg => Real.exp ((b - a) * rateRectangleValue n a T eg)
    let K := (T : ℝ) / 2 * (b ^ 2 - a ^ 2) + (n.val : ℝ) * Real.log (b / a)
    Integrable f μ ∧ (∫ eg, f eg ∂μ) = Real.exp K ∧
      Real.log (∫ eg, f eg ∂μ) = K := by
  let ν := rectangleBrownianInputLaw n P
  let E := fun c : ℝ => Measure.pi (fun _ : Fin n.val => expMeasure c)
  let f := fun eg => Real.exp ((b - a) * rateRectangleValue n a T eg)
  let F := rateRectangleValue n a T ∘ Prod.swap
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have : IsProbabilityMeasure (E a) := by
    dsimp [E]
    have := isProbabilityMeasure_expMeasure ha
    infer_instance
  have : IsProbabilityMeasure (E b) := by
    dsimp [E]
    have := isProbabilityMeasure_expMeasure hb
    infer_instance
  -- The equal-rate difference has the Gaussian law on the same input pair.
  have hLaw := rateRectangleValue_sub_boundarySum_hasLaw n a ha P hB hind T
  have hswapLaw : HasLaw (fun z => F z - ∑ i, z.2 i)
      (gaussianReal (a * (T : ℝ)) T) (ν.prod (E a)) := by
    have h := hLaw.comp (Measure.measurePreserving_swap (μ := ν) (ν := E a)).hasLaw
    simpa only [F, Function.comp_def, Prod.swap, rectangleBrownianInputLaw, E] using h
  -- The exponential change of rate cancels the full boundary sum.
  have hmoment := PathLaws.integrable_integral_exp_exponentialProduct_of_hasLaw_gaussian
    ν n.val a b ha hb T F ((measurable_rateRectangleValue n a T).comp measurable_swap) hswapLaw
  have hswap := Measure.measurePreserving_swap (μ := ν) (ν := E b)
  have hint : Integrable f ((E b).prod ν) := by
    apply (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
    exact hmoment.1
  have hIntegral : (∫ eg, f eg ∂((E b).prod ν)) =
      Real.exp ((T : ℝ) / 2 * (b ^ 2 - a ^ 2) + (n.val : ℝ) * Real.log (b / a)) := by
    rw [← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f]
    exact hmoment.2
  -- The finite positive moment gives its logarithm for both rate orders.
  exact ⟨hint, hIntegral, by rw [hIntegral, Real.log_exp]⟩

end PathLaws.DL

end
