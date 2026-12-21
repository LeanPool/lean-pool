/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Markov/Provider/StrongMarkov.lean at commit
-- 83ea996.
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Stop.CappedHit

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.BrownianMotion.Basic

/-! Measurability of the post-stop path and its law at deterministic times. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- The relative path after a finite stopping time. -/
@[expose] def postStopIncrementPath (τ : C(ℝ≥0, ℝ) → ℝ≥0) (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  PathLaws.brownianIncrementPath (τ f) f

theorem measurable_postStopIncrementPath {τ : C(ℝ≥0, ℝ) → ℝ≥0}
    (hτ : IsStoppingTime brownianNaturalFiltration (fun f => (τ f : WithTop ℝ≥0))) :
    Measurable (postStopIncrementPath τ) := by
  have hm : Measurable τ := (WithTop.measurable_untopD 0).comp hτ.measurable'
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval.measurable.comp (measurable_id.prodMk (hm.add_const t))).sub
    (continuous_eval.measurable.comp (measurable_id.prodMk hm))

end KPZDirectedLandscape.Brownian
