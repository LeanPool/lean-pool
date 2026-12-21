/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMeeting
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonClosePathLimitWired

/-! # Airy sheet actual meeting wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
  β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `L:close-not-dj` supplies the disjointness bound, and the Lean core
transfers it to finite-size completed-graph failure. This estimate is an input
to the Lean counterpart of `E:cvge`. -/
theorem sheetMelonMeetingReadout_eventually_small_failure_provider
    (x : {x : ℚ // 0 < x}) (y z : ℚ) (hyz : y < z) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
      ∀ᶠ n : ℕ in atTop,
        (ProbabilityMeasure.map β (sheetBrownianJointReadout n)).toMeasure
          {q | q.2.2.2 a = false} ≤ η := by
  exact sheetMelonMeetingReadout_eventually_small_failure_of_deps β hB hind
    brownian_melon_close_path_iterated_probability_limit_provider x y z hyz η hη

include hB hind in
/-- Property 4 before DOV `L:sheet-lem`: for almost every lifted trajectory,
each ordered rational triple has one admissible spacing at which the
completed-graph meeting readout is eventually true. -/
theorem ae_sheet_melon_eventually_meeting_provider
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    (hβ : ∀ n, Γ.map (fun u => u.2 n) = β)
    (hΓ : ∀ᵐ u ∂Γ.toMeasure,
      (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y z : ℚ), y < z →
      ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
        ∀ᶠ n : ℕ in atTop, (sheetBrownianJointReadout (d n) (u.2 n)).2.2.2 a = true := by
  exact ae_sheet_melon_eventually_meeting_of_deps
    β hB hind brownian_melon_close_path_iterated_probability_limit_provider d hd Γ hβ hΓ

end PathLaws.DL
