/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.L2Aux

/-! # L2 exists -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- There is a unique continuous linear extension of elementary Brownian
sums to the closed elementary `L²` domain, at every deterministic endpoint.
Agreement is required for every elementary representation, without choosing
representatives or assuming nondegenerate covariance. This is the completion
construction used in [BI-3.4a] and [BI-4.5]. -/
theorem existsUnique_brownianIntegralL2_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    ∃! I : (elementaryIntegralDomain ℱ T P) →L[ℝ] Lp ℝ 2 P,
      ∀ (H : PredictableElementary ℱ T P)
        (f : elementaryIntegralDomain ℱ T P),
        (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
        (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u := by
  refine ⟨brownianIntegralExtension hB i u, ?_, ?_⟩
  · exact brownianIntegralExtension_elementary hB i u
  · intro I hI
    exact brownianIntegralExtension_unique hB i u I hI

end PathLaws
end
