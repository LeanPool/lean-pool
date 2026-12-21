/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetOfScale

/-! # Airy sheet law of scale -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

/-- The law of the Airy sheet after rescaling by `s`. -/
noncomputable def airySheetLawOfScale (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (s : ℝ)
    (hs : 0 < s) : Measure C(ℝ × ℝ, ℝ) :=
  σ.toMeasure.map (airySheetOfScale s hs)

end PathLaws.DL.Draft

end
