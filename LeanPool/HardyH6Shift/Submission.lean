/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HardyH6Shift.Headlines
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_elementary_h6_upper_bound :
    ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      BddAbove
        ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) →
      let Bf : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else (f z - f 0) / z
      sSup ((fun r => Real.circleAverage (fun z => ‖Bf z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) ≤
        ((4088731 : ℝ) / 1000000) *
          sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) :=
  _root_.HardyH6Shift.Headline.elementary_h6_upper_bound

public theorem problem_elementary_h6_lower_bound_and_inner_refutation :
    (∃ f : ℂ → ℂ,
      let Bf : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else (f z - f 0) / z
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      BddAbove ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) ∧
      0 < sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) ∧
      ((4087914116330 : ℝ) / 1000000000000) *
        sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) <
        sSup ((fun r => Real.circleAverage (fun z => ‖Bf z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1)) ∧
    (∀ (I : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ I (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖I z‖ ≤ 1) →
      sSup ((fun r => Real.circleAverage (fun z => ‖I z‖ ^ 2) 0 r) '' Set.Ico (0 : ℝ) 1) = 1 →
      let g : ℂ → ℂ := fun z => I z - c
      let Bg : ℂ → ℂ := fun z => if z = 0 then deriv g 0 else (g z - g 0) / z
      0 < sSup ((fun r => Real.circleAverage (fun z => ‖g z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) →
      sSup ((fun r => Real.circleAverage (fun z => ‖Bg z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) <
        ((407 : ℝ) / 100) *
          sSup ((fun r => Real.circleAverage (fun z => ‖g z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1)) :=
  _root_.HardyH6Shift.Headline.elementary_h6_lower_bound_and_inner_refutation

public theorem problem_elementary_h4_exact_golden_ratio :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    (∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      BddAbove ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1) →
      let Bf : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else (f z - f 0) / z
      sSup ((fun r => Real.circleAverage (fun z => ‖Bf z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1) ≤
        φ * sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1)) ∧
    (∃ f : ℂ → ℂ,
      let Bf : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else (f z - f 0) / z
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      BddAbove ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1) ∧
      0 < sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1) ∧
      sSup ((fun r => Real.circleAverage (fun z => ‖Bf z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1) =
        φ * sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 4) 0 r) '' Set.Ico (0 : ℝ) 1)) :=
  _root_.HardyH6Shift.Headline.elementary_h4_exact_golden_ratio
