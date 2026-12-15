/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.HardyH6Shift.Inner

/-!
# Backward-shift bounds in Mathlib vocabulary

States the three main results directly with radial means and the derivative at zero.
-/

public section

namespace HardyH6Shift.Headline

theorem elementary_h6_upper_bound (f : ℂ → ℂ)
    (hholo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbdd : BddAbove
      ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1)) :
    let Bf : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else (f z - f 0) / z
    sSup ((fun r => Real.circleAverage (fun z => ‖Bf z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) ≤
      ((4088731 : ℝ) / 1000000) *
        sSup ((fun r => Real.circleAverage (fun z => ‖f z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1) :=
  HardyH6Shift.h6_backwardShift_normPow_le ⟨hholo, hbdd⟩

theorem elementary_h6_lower_bound_and_inner_refutation :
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
          sSup ((fun r => Real.circleAverage (fun z => ‖g z‖ ^ 6) 0 r) '' Set.Ico (0 : ℝ) 1)) := by
  refine ⟨⟨HardyH6Shift.h6Deg8Witness, ?_⟩, ?_⟩
  · have h := HardyH6Shift.h6_backwardShift_deg8_lower_bound
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1⟩
  · intro I c hholo hbdd hnorm2 g Bg hpos
    exact (HardyH6Shift.inner_minus_constant_h6_ceiling ⟨hholo, hbdd, hnorm2⟩ c).2 hpos

theorem elementary_h4_exact_golden_ratio :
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
          by
  intro φ
  refine ⟨fun f hholo hbdd => HardyH6Shift.h4_backwardShift_normPow_le ⟨hholo, hbdd⟩, ?_⟩
  have h := HardyH6Shift.h4_backwardShift_golden_ratio_sharp
  dsimp only at h
  exact ⟨fun z => HardyH6Shift.mobiusAtom (Real.sqrt (((1 + Real.sqrt 5) / 2) / 2)) z -
      (((Real.sqrt (2 * ((1 + Real.sqrt 5) / 2)))⁻¹ : ℝ) : ℂ),
    h.1.1, h.1.2, h.2.1, h.2.2⟩

end HardyH6Shift.Headline
