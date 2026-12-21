/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.DirectedLandscapeDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeLawInterface

/-! # Is directed landscape law -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

/-- The law of a continuous landscape with Airy sheet marginals and directed composition. -/
def IsDirectedLandscapeLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧ IsContinuumLandscapeLaw σ P

end PathLaws.DL.Draft

end
