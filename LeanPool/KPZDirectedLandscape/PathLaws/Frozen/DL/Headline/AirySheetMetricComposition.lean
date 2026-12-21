/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetLawOfScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheetMetricComposition
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.Headline.AirySheetMetricComposition

/-! # Airy sheet metric composition -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL.Draft

theorem airySheet_metricComposition {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (S T : Ω → C(ℝ × ℝ, ℝ)) (hS : Measurable S) (hT : Measurable T)
    (hSlaw : μ.toMeasure.map S = airySheetLawOfScale σ s hs)
    (hTlaw : μ.toMeasure.map T = airySheetLawOfScale σ t ht)
    (hind : IndepFun S T μ.toMeasure) :
    ∃ (r : ℝ) (hr : 0 < r), r ^ 3 = s ^ 3 + t ^ 3 ∧
      ∃ Q : Ω → C(ℝ × ℝ, ℝ), Measurable Q ∧
        μ.toMeasure.map Q = airySheetLawOfScale σ r hr ∧
        ∀ᵐ ω ∂μ.toMeasure, IsAirySheetMetricComposition (S ω) (T ω) (Q ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by
  exact PathLaws.DL.airySheet_metricComposition_provider μ σ hσ s t hs ht S T hS hT
    hSlaw hTlaw hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL.Draft

end
-- FROZEN_ANCHOR_SUFFIX_END
