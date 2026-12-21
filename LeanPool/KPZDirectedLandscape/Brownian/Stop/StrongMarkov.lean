/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Markov/Provider/StrongMarkov.lean and
-- PathLaws/Brownian/ProductStrongMarkov.lean at commit 83ea996.
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Stop.Deterministic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

import LeanPool.KPZDirectedLandscape.PathLaws.Markov.Provider.StrongMarkov

/-! The continuous path of Brownian increments after a bounded raw-filtration stop. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

theorem hasLaw_indep_postStopIncrementPath {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0)))
    (_T : ℝ≥0) (_hbound : ∀ f, τ f ≤ _T) :
    HasLaw (postStopIncrementPath τ) (W : Measure C(ℝ≥0, ℝ)) (W : Measure C(ℝ≥0, ℝ)) ∧
      Indep hτ.measurableSpace
        (MeasurableSpace.comap (postStopIncrementPath τ) inferInstance) (W : Measure C(ℝ≥0, ℝ)) :=
  PathLaws.brownian_strong_markov_provider W hW τ hτ

end KPZDirectedLandscape.Brownian
