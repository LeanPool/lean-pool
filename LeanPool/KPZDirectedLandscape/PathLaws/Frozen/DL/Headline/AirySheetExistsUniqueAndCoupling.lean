/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.Headline.AirySheetExistsUniqueAndCoupling

/-! # Airy sheet exists unique and coupling -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL.Draft

theorem airySheet_exists_unique_and_coupling :
    ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧
      (∀ τ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet τ → τ = σ) ∧
      ∃ π : ProbabilityMeasure AirySheetCouplingSpace,
        π.map Prod.fst = σ ∧
        (∀ n, (∀ i : Fin (n + 1),
          IsTwoSidedBrownianReal (fun w => w.2 n i) π.toMeasure) ∧
          iIndepFun (fun (i : Fin (n + 1)) w => w.2 n i) π.toMeasure) ∧
        (∀ᵐ w ∂π.toMeasure, ∀ n,
          airySheetCouplingIdentity (w.2 n) w.1 (preliminaryAirySheet (w.2 n) - w.1)) ∧
        AirySheetErrorsAsymptoticallySmall π.toMeasure
          (fun n w => preliminaryAirySheet (w.2 n) - w.1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.airySheet_exists_unique_and_coupling_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL.Draft

end
-- FROZEN_ANCHOR_SUFFIX_END
