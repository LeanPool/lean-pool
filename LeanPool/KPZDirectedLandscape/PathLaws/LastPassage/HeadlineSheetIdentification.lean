/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet

/-! # Headline sheet identification -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology
open PathLaws.BrownianBridgeGibbs PathLaws.DL.Draft

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `D:airy-sheet` and `P:uniq-sheet`: the approved sheet predicate uses
    the same line-ensemble law as any supplied limit of the padded melon laws. -/
theorem isAirySheet_iff_actual
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (σ : ProbabilityMeasure Sheet) :
    IsAirySheet σ ↔ IsAirySheetLaw P σ := by
  constructor
  · rintro ⟨P', ⟨Q, hQ, hlim⟩, hσ⟩
    -- The defining sequence agrees with the canonical padded laws.
    have hseq : Q = paddedLaw := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.toMeasure_map] using hQ n
    -- Hausdorff uniqueness identifies the two prescribed limits.
    have hPP : P' = P := tendsto_nhds_unique (hseq ▸ hlim) hP
    exact hPP ▸ hσ
  · intro hσ
    -- The supplied sequence and limit witness the approved predicate.
    refine ⟨P, ⟨paddedLaw, ?_, hP⟩, hσ⟩
    intro n
    rfl

end PathLaws.DL
