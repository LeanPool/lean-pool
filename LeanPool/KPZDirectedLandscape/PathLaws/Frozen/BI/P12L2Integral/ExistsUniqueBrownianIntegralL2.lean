/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.L2Exists

/-! # Exists unique brownian integral L2 -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem existsUnique_brownianIntegralL2
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (u : Set.Iic T) :
    ∃! I : (elementaryIntegralDomain ℱ T P) →L[ℝ] Lp ℝ 2 P,
      ∀ (H : PredictableElementary ℱ T P)
        (f : elementaryIntegralDomain ℱ T P),
        (∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) →
        (I f : Ω → ℝ) =ᵐ[P] H.brownianSum B i u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.existsUnique_brownianIntegralL2_provider hB i u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
