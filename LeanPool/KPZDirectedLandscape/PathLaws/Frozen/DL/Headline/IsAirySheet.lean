/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsParabolicAiryLineEnsembleLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness

/-! # Is airy sheet -/

@[expose] public section

open MeasureTheory
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL.Draft

/-- A sheet law obtained from the parabolic Airy line ensemble through the Airy sheet coupling. -/
def IsAirySheet (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  ∃ P : ProbabilityMeasure LineEnsemble,
    IsParabolicAiryLineEnsembleLaw P ∧ IsAirySheetLaw P σ

end PathLaws.DL.Draft

end
