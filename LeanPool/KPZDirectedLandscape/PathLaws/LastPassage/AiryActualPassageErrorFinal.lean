/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualPassageError
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeBrownianJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageSummableError
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryBridgeComparison
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopCellModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! Final export of the DOV actual Airy passage error estimate. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
open PathLaws
open PathLaws.BrownianBridgeGibbs PathLaws.LastPassage

noncomputable section

namespace PathLaws.DL

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- The two-sided estimate from DOV `T:airy-lp`, Step 4, on the actual
Airy ensemble. The strict upper-tail statement follows by inclusion. -/
theorem airy_actual_passage_error_summable
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε →
      Summable (fun k : ℕ+ => P.toMeasure.real {L |
        ε * (k.val : ℝ) ^ ((3 : ℝ) / 7) * (Real.log k.val) ^ d <
          |lastPassage (k := k.val - 1) (fun i => L i.rev.val)
            ⟨(0, x), hx.le⟩ - 2 * Real.sqrt (2 * k.val * x)|}) := by
  exact airy_actual_passage_error_summable_of_deps
    PathLaws.LastPassage.parabolicAiry_top_gridMixture_summable_coupling
    PathLaws.DL.airy_top_cell_oscillation_summable
    P hP x hx

end PathLaws.DL

end
