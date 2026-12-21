/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetSeamExcess
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail

/-! # Headline sheet seam excess wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:airy-max`: apply `airySheet_actual_seam_excess_tail_of_deps` to the actual existence law.
-/
theorem airySheet_actual_seam_excess_tail
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  exact airySheet_actual_seam_excess_tail_of_deps airySheet_actual_exists_and_tendsto L hL σ hσ

end PathLaws.DL
