/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.ContinuousPathLaw
public import LeanPool.KPZDirectedLandscape.Brownian.Wiener.ContinuousLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.BrownianIncrementMoment
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.Uniqueness

/-!
# Continuous one-sided Brownian law

The one-sided foundation for `lem:BBest`. The law itself is constructed in
`KPZDirectedLandscape.Brownian.Wiener.ContinuousLaw` from the Gaussian projective family.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- There is exactly one continuous one-sided Brownian coordinate law, the
foundational input for the bridge representation in `lem:BBest`. -/
theorem existsUnique_isBrownianReal_eval :
    ∃! W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) :=
  KPZDirectedLandscape.Brownian.existsUnique_isBrownianReal_eval

end PathLaws
