/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import Mathlib.Basic.ExistsUnique
public import LeanPool.DesiSigmaDensity.Evolution

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coupled mechanism, the moving target, and the pinned falsifier

This module answers three objections head on, as theorems about the
SPECIFIED model only. Candidate model only; claims only what is
proved here.

Moving target. In the coupled evolution the width target is
`targetWidth density`, and the density itself relaxes toward
critical density `1`, so the target moves at every step. The
fixed-target theorems elsewhere therefore do not by themselves
describe the coupled width trajectory. Here the moving target is
solved exactly: its gap from the equilibrium target
`targetWidth 1` is the coupling slope times `(7/8)^n` times the
initial density gap, it keeps its sign, it is never attained in
finite time from a non-critical start, and the coupled width has
the exact closed form in `coupled_moving_target_closed_form`,
with both the `(3/4)^n` width memory and the `(7/8)^n` density
forcing visible. Nothing is refit to obtain these formulas.

Pinned inputs, fixed falsifier. The numerical parameters used in the trajectory are pinned to
exact rationals in `pinned_inputs_fixed_falsifier`: the DESI
timing inputs, the sigma candidates, the candidate width, the
tangent ratio, critical density, and both relaxation rates. The
falsifier is the exact prediction those pinned values force at
each step count: a phase, density, or width different from the prediction excludes
that coordinate of the trajectory for the stated start and step count.
Changing any input, including refitting the DESI timing inputs
against a different baseline, is a different model with a
different prediction; it does not move this falsifier.

Coupled equilibrium. The density and width components have
exactly one equilibrium, density `1` and width `targetWidth 1`,
while the phase component advances at every step, so the full
coupled state has no fixed point. At the width-density
equilibrium the width and density stay put and only the DESI
phase advances, at the declared rate.

Source roles, kept distinct. DESI Collaboration DR2 BAO
measurements (arXiv:2503.14738, arXiv:2503.14739) provide BAO
background. Bolle's Appendix D.2.2 lists the observations. The
lookback endpoints 5.28 and 10.99 Gyr come from Appendix D.2.3,
and Appendix D.3.3 supplies the illustrative fit. The formal phase clock takes the
difference of reciprocal rounded periods, while the appendix also
reports rounded angular frequencies. Planck Collaboration 2018 results
VI (Astron. Astrophys. 641, A6 (2020), arXiv:1807.06209) supplied
the fixed baseline cosmology against which the stated timing
inputs were obtained upstream; no Planck value is entered here,
the normalized critical density `1` is not a Planck value, and
changing that baseline would change the inputs, which is exactly
the refit the pinned falsifier forbids. Joseph Bolle's main
paper, https://doi.org/10.5281/zenodo.24525538, is CC BY
background for the wider candidate model, not the licensed Lean
source and not formalized as a whole. C19 lattice context is
Greg D. Partin's work under the MIT license, distinct from both
the CC BY paper and this Apache-2.0 Lean source. The original Lean
revision supplies the stipulated tangent coefficient and sector shares.
Joseph Bolle directed, designed, and reviewed the model. Kai, an AI
assistant, wrote most of the Lean proofs.
-/

namespace LeanPool.DesiSigmaDensity

public section

/-- Coupling slope: how much the width target moves per unit density. -/
@[expose] def couplingSlope : Rat := widthCand * tangentRatio

/-- Equilibrium width target, at critical density. The moving target
relaxes toward this value and never attains it in finite time from
a non-critical start. -/
@[expose] def equilibriumWidth : Rat := targetWidth criticalDensity

/-- The exact width the pinned coupled model predicts after `n` steps.
This is the fixed falsifier: no input in it is adjustable. -/
@[expose] def coupledWidthPrediction (s : State) (n : Nat) : Rat :=
  equilibriumWidth + powRat (3 / 4) n * (s.width - equilibriumWidth) +
    2 * couplingSlope * (s.density - 1) *
      (powRat (7 / 8) n - powRat (3 / 4) n)

/-- Coupling slope value, from the pinned candidate width and ratio. -/
theorem couplingSlope_value : couplingSlope = 719 / 1000 * (12 / 361) := by
  unfold couplingSlope widthCand tangentRatio; grind

/-- Coupling slope is positive: higher density, higher width target. -/
theorem couplingSlope_pos : 0 < couplingSlope := by
  unfold couplingSlope widthCand tangentRatio; grind

/-- Equilibrium width value. -/
theorem equilibriumWidth_value :
    equilibriumWidth = 719 / 1000 * (373 / 361) := by
  unfold equilibriumWidth criticalDensity targetWidth widthCand tangentRatio
  grind

/-- Target gap from equilibrium is slope times density gap, exactly. -/
theorem targetWidth_sub_equilibrium (d : Rat) :
    targetWidth d - equilibriumWidth = couplingSlope * (d - 1) := by
  unfold equilibriumWidth criticalDensity targetWidth couplingSlope
  grind

/-- Moving target after `n` coupled steps, exact gap from equilibrium. -/
theorem moving_target_gap (s : State) (n : Nat) :
    targetWidth (iterState n s).density - equilibriumWidth =
      couplingSlope * (powRat (7 / 8) n * (s.density - 1)) := by
  rw [targetWidth_sub_equilibrium]
  have e := iterState_density_error s n
  unfold criticalDensity at e
  grind

/-- Moving target gap magnitude decays exactly by `(7/8)^n`. -/
theorem moving_target_gap_abs (s : State) (n : Nat) :
    absRat (targetWidth (iterState n s).density - equilibriumWidth) =
      couplingSlope * (powRat (7 / 8) n * absRat (s.density - 1)) := by
  rw [moving_target_gap, absRat_mul, absRat_mul,
    absRat_of_nonneg (by have := couplingSlope_pos; grind),
    absRat_of_nonneg (by have := powRat_seven_eighths_pos n; grind)]

/-- Moving target never attains equilibrium in finite time off critical. -/
theorem moving_target_no_finite_attainment {s : State}
    (h : s.density ≠ 1) (n : Nat) :
    targetWidth (iterState n s).density ≠ equilibriumWidth := by
  intro hc
  have e := moving_target_gap s n
  rw [hc] at e
  have hz : couplingSlope * (powRat (7 / 8) n * (s.density - 1)) = 0 := by
    grind
  cases Rat.mul_eq_zero.mp hz with
  | inl h1 => have := couplingSlope_pos; grind
  | inr h1 =>
    cases Rat.mul_eq_zero.mp h1 with
    | inl h2 => exact powRat_seven_eighths_ne n h2
    | inr h2 => exact h (by grind)

/-- Moving target keeps its side of equilibrium: no target crossing. -/
theorem moving_target_side_preserved {s : State} (n : Nat) :
    (s.density < 1 →
      targetWidth (iterState n s).density < equilibriumWidth) ∧
    (1 < s.density →
      equilibriumWidth < targetWidth (iterState n s).density) := by
  have e := moving_target_gap s n
  have hp := powRat_seven_eighths_pos n
  have hs := couplingSlope_pos
  constructor
  · intro h
    have hprod : couplingSlope * (powRat (7 / 8) n * (s.density - 1)) < 0 := by
      have h1 : powRat (7 / 8) n * (s.density - 1) < 0 := by
        have := Rat.mul_pos hp (show (0:Rat) < 1 - s.density by grind)
        grind
      have := Rat.mul_pos hs (show (0:Rat) <
        -(powRat (7 / 8) n * (s.density - 1)) by grind)
      grind
    grind
  · intro h
    have hprod : 0 < couplingSlope * (powRat (7 / 8) n * (s.density - 1)) :=
      Rat.mul_pos hs (Rat.mul_pos hp (by grind))
    grind

/-- Each step shrinks the moving-target gap by exactly `7/8`. -/
theorem moving_target_gap_step (s : State) (n : Nat) :
    targetWidth (iterState (n + 1) s).density - equilibriumWidth =
      (7 / 8) * (targetWidth (iterState n s).density - equilibriumWidth) := by
  rw [moving_target_gap, moving_target_gap, powRat_succ]
  grind

/-- Coupled width equals the pinned prediction at every step count. -/
theorem coupled_width_eq_prediction (s : State) (n : Nat) :
    (iterState n s).width = coupledWidthPrediction s n := by
  induction n with
  | zero =>
    rw [iterState_zero]
    unfold coupledWidthPrediction powRat
    grind
  | succ n ih =>
    rw [iterState_succ, evolve_width]
    have hd := moving_target_gap s n
    have hw : widthStep (targetWidth (iterState n s).density)
        (iterState n s).width =
        (3 / 4) * (iterState n s).width +
          (1 / 4) * targetWidth (iterState n s).density := by
      unfold widthStep relaxWidth; grind
    rw [hw, ih]
    unfold coupledWidthPrediction
    rw [powRat_succ, powRat_succ]
    grind

/-- MAIN: coupled density-sigma-DESI mechanism solved exactly.
Phase, density, and width after `n` steps of the specified coupled
evolution, with the moving width target accounted for: the width
carries a `(3/4)^n` memory of its start and a density forcing term
in `(7/8)^n - (3/4)^n` through the pinned coupling slope. -/
theorem coupled_moving_target_closed_form (s : State) (n : Nat) :
    (iterState n s).phase =
        s.phase + (n : Rat) * phaseRateOf period1 period2 ∧
      (iterState n s).density - 1 =
        powRat (7 / 8) n * (s.density - 1) ∧
      (iterState n s).width = coupledWidthPrediction s n ∧
      targetWidth (iterState n s).density - equilibriumWidth =
        couplingSlope * (powRat (7 / 8) n * (s.density - 1)) := by
  refine ⟨iterState_phase s n, ?_, coupled_width_eq_prediction s n,
    moving_target_gap s n⟩
  have e := iterState_density_error s n
  unfold criticalDensity at e
  exact e

/-- Coupled width error from equilibrium, exact two-rate form. -/
theorem coupled_width_error_closed_form (s : State) (n : Nat) :
    (iterState n s).width - equilibriumWidth =
      powRat (3 / 4) n * (s.width - equilibriumWidth) +
        2 * couplingSlope * (s.density - 1) *
          (powRat (7 / 8) n - powRat (3 / 4) n) := by
  rw [coupled_width_eq_prediction]
  unfold coupledWidthPrediction
  grind

/-- At critical density the moving target stops: fixed-target form. -/
theorem coupled_width_at_critical {s : State} (h : s.density = 1)
    (n : Nat) :
    (iterState n s).width - equilibriumWidth =
      powRat (3 / 4) n * (s.width - equilibriumWidth) := by
  rw [coupled_width_error_closed_form, h]
  grind

/-- Density forcing is the only difference from the fixed-target law. -/
theorem coupled_width_forcing_term (s : State) (n : Nat) :
    (iterState n s).width - equilibriumWidth -
        powRat (3 / 4) n * (s.width - equilibriumWidth) =
      2 * couplingSlope * (s.density - 1) *
        (powRat (7 / 8) n - powRat (3 / 4) n) := by
  rw [coupled_width_error_closed_form]
  grind

/-- One coupled step: exact width and density updates together. -/
theorem evolve_coupled_step (s : State) :
    (evolve s).width =
        (3 / 4) * s.width + (1 / 4) * targetWidth s.density ∧
      (evolve s).density = (7 / 8) * s.density + 1 / 8 ∧
      (evolve s).phase = s.phase + 380 / 8757 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evolve_width]; unfold widthStep relaxWidth; grind
  · rw [evolve_density]
    unfold densityStep criticalDensity relaxDensity; grind
  · rw [evolve_phase]
    unfold phaseStep phaseRateOf period1 period2; grind

/-- Numerical trajectory parameters and their prediction. For a fixed
initial state and step count, any other phase, density, or width
value differs from the model prediction. A refit is a different
model; it does not move this falsifier. -/
theorem pinned_inputs_fixed_falsifier :
    period1 = 278 / 10 ∧ period2 = 126 / 10 ∧
      amp1 = 381 / 10000 ∧ amp2 = 477 / 10000 ∧
      dataSpan = 571 / 100 ∧
      sigmaCandScaled = 4798 / 1000 ∧
      sigmaTangentScaled = 1557 / 1000 ∧
      widthCand = 719 / 1000 ∧ tangentRatio = 12 / 361 ∧
      criticalDensity = 1 ∧ relaxWidth = 1 / 4 ∧
      relaxDensity = 1 / 8 ∧
      couplingSlope = 719 / 1000 * (12 / 361) ∧
      equilibriumWidth = 719 / 1000 * (373 / 361) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ coupledWidthPrediction s n →
        (iterState n s).width ≠ y) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ 1 + powRat (7 / 8) n * (s.density - 1) →
        (iterState n s).density ≠ y) ∧
      (∀ (s : State) (n : Nat) (y : Rat),
        y ≠ s.phase + (n : Rat) * (380 / 8757) →
        (iterState n s).phase ≠ y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    couplingSlope_value, equilibriumWidth_value, ?_, ?_, ?_⟩
  · unfold period1; grind
  · unfold period2; grind
  · unfold amp1; grind
  · unfold amp2; grind
  · unfold dataSpan; grind
  · unfold sigmaCandScaled; grind
  · unfold sigmaTangentScaled; grind
  · unfold widthCand; grind
  · unfold tangentRatio; grind
  · unfold criticalDensity; grind
  · unfold relaxWidth; grind
  · unfold relaxDensity; grind
  · intro s n y hy hc
    exact hy (by rw [← coupled_width_eq_prediction s n, hc])
  · intro s n y hy hc
    apply hy
    have e := iterState_density_error s n
    unfold criticalDensity at e
    rw [hc] at e
    grind
  · intro s n y hy hc
    apply hy
    have e := iterState_phase s n
    rw [hc] at e
    have hr : phaseRateOf period1 period2 = 380 / 8757 := by
      unfold phaseRateOf period1 period2; grind
    rw [hr] at e
    grind

/-- Width observation off the pinned prediction falsifies the model. -/
theorem coupled_width_falsifier (s : State) (n : Nat) {y : Rat}
    (hy : y ≠ coupledWidthPrediction s n) :
    (iterState n s).width ≠ y := by
  intro hc
  exact hy (by rw [← coupled_width_eq_prediction s n, hc])

/-- Density observation off the pinned prediction falsifies the model. -/
theorem coupled_density_falsifier (s : State) (n : Nat) {y : Rat}
    (hy : y ≠ 1 + powRat (7 / 8) n * (s.density - 1)) :
    (iterState n s).density ≠ y := by
  intro hc
  apply hy
  have e := iterState_density_error s n
  unfold criticalDensity at e
  rw [hc] at e
  grind

/-- Phase observation off the pinned rate falsifies the timing inputs. -/
theorem coupled_phase_falsifier (s : State) (n : Nat) {y : Rat}
    (hy : y ≠ s.phase + (n : Rat) * (380 / 8757)) :
    (iterState n s).phase ≠ y := by
  intro hc
  apply hy
  have e := iterState_phase s n
  rw [hc] at e
  have hr : phaseRateOf period1 period2 = 380 / 8757 := by
    unfold phaseRateOf period1 period2; grind
  rw [hr] at e
  grind

/-- Altered candidate width gives an altered equilibrium target:
a refit cannot keep the same prediction. -/
theorem equilibrium_refit_changes_target {w : Rat} (h : w ≠ widthCand) :
    w * (1 + tangentRatio * 1) ≠ equilibriumWidth := by
  intro hc
  unfold equilibriumWidth criticalDensity targetWidth tangentRatio at hc
  have hpos : (1:Rat) + 12 / 361 ≠ 0 := by grind
  have : w = widthCand := by
    unfold widthCand
    grind
  exact h this

/-- Altered tangent ratio gives an altered equilibrium target. -/
theorem equilibrium_refit_changes_ratio {r : Rat} (h : r ≠ tangentRatio) :
    widthCand * (1 + r * 1) ≠ equilibriumWidth := by
  intro hc
  unfold equilibriumWidth criticalDensity targetWidth widthCand at hc
  have : r = tangentRatio := by
    unfold tangentRatio
    grind
  exact h this

/-- MAIN: coupled equilibrium characterized, and no full fixed point.
Width and density are jointly fixed exactly at density `1` and
width `equilibriumWidth`; the phase always advances, so no coupled
state is fixed by one step. -/
theorem coupled_fixed_point_characterization (s : State) :
    (((evolve s).density = s.density ∧ (evolve s).width = s.width) ↔
        s.density = 1 ∧ s.width = equilibriumWidth) ∧
      evolve s ≠ s ∧
      (∀ n : Nat, (iterState n ⟨s.phase, equilibriumWidth, 1⟩).width =
          equilibriumWidth ∧
        (iterState n ⟨s.phase, equilibriumWidth, 1⟩).density = 1 ∧
        (iterState n ⟨s.phase, equilibriumWidth, 1⟩).phase =
          s.phase + (n : Rat) * (380 / 8757)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hd : s.density = 1 := by
        rw [evolve_density] at h
        have := densityStep_fixed_iff.mp h.1
        unfold criticalDensity at this
        exact this
      refine ⟨hd, ?_⟩
      rw [evolve_width, hd] at h
      have := widthStep_fixed_iff.mp h.2
      unfold equilibriumWidth criticalDensity
      exact this
    · intro h
      obtain ⟨hd, hw⟩ := h
      constructor
      · rw [evolve_density, hd]
        unfold densityStep criticalDensity relaxDensity; grind
      · rw [evolve_width, hd, hw]
        unfold equilibriumWidth criticalDensity
        exact widthStep_fixed _
  · intro hc
    have hphase : (evolve s).phase = s.phase := by rw [hc]
    rw [evolve_phase] at hphase
    have := phaseStep_gt s.phase
    grind
  · intro n
    have hw := coupled_width_eq_prediction ⟨s.phase, equilibriumWidth, 1⟩ n
    have hd := iterState_density_error ⟨s.phase, equilibriumWidth, 1⟩ n
    have hp := iterState_phase ⟨s.phase, equilibriumWidth, 1⟩ n
    unfold coupledWidthPrediction at hw
    unfold criticalDensity at hd
    have hr : phaseRateOf period1 period2 = 380 / 8757 := by
      unfold phaseRateOf period1 period2; grind
    refine ⟨by grind, by grind, by rw [hr] at hp; exact hp⟩

/-- Equilibrium width lies inside the width box. -/
theorem equilibriumWidth_in_box : InInterval 0 1 equilibriumWidth := by
  unfold equilibriumWidth criticalDensity targetWidth widthCand tangentRatio
  constructor <;> grind

/-- Coupled width prediction at step zero is the starting width. -/
theorem coupledWidthPrediction_zero (s : State) :
    coupledWidthPrediction s 0 = s.width := by
  unfold coupledWidthPrediction powRat
  grind

/-- Coupled width prediction after one step, explicit. -/
theorem coupledWidthPrediction_one (s : State) :
    coupledWidthPrediction s 1 =
      (3 / 4) * s.width + (1 / 4) * targetWidth s.density := by
  have e := coupled_width_eq_prediction s 1
  rw [iterState_succ, iterState_zero, evolve_width] at e
  rw [← e]
  unfold widthStep relaxWidth
  grind

/-- Two coupled trajectories: density gap contracts by `(7/8)^n`. -/
theorem coupled_density_contraction (s t : State) (n : Nat) :
    (iterState n s).density - (iterState n t).density =
      powRat (7 / 8) n * (s.density - t.density) := by
  have es := iterState_density_error s n
  have et := iterState_density_error t n
  grind

/-- Two coupled trajectories with one density: width gap by `(3/4)^n`. -/
theorem coupled_width_contraction_same_density {s t : State}
    (h : s.density = t.density) (n : Nat) :
    (iterState n s).width - (iterState n t).width =
      powRat (3 / 4) n * (s.width - t.width) := by
  rw [coupled_width_eq_prediction, coupled_width_eq_prediction]
  unfold coupledWidthPrediction
  rw [h]
  grind

/-- Density difference forces a width difference: coupling is real
in the specified model, with exact coefficient. -/
theorem coupled_width_density_forcing {s t : State}
    (hw : s.width = t.width) (n : Nat) :
    (iterState n s).width - (iterState n t).width =
      2 * couplingSlope * (s.density - t.density) *
        (powRat (7 / 8) n - powRat (3 / 4) n) := by
  rw [coupled_width_eq_prediction, coupled_width_eq_prediction]
  unfold coupledWidthPrediction
  rw [hw]
  grind

/-- The lag of the width behind the target at the state's own density. -/
@[expose] def widthTrackingError (s : State) : Rat := s.width - targetWidth s.density

/-- The current-target error includes the change of target during the step. -/
theorem evolve_width_tracking_error (s : State) :
    widthTrackingError (evolve s) = (3 / 4) * widthTrackingError s +
      (widthCand * tangentRatio / 8) * (s.density - criticalDensity) := by
  unfold widthTrackingError
  rw [evolve_width, evolve_density, widthStep_eq, densityStep_eq]
  unfold targetWidth
  ring

/-- Exact error against the moving target after any number of coupled steps. -/
theorem iterState_width_tracking_error (s : State) (n : Nat) :
    widthTrackingError (iterState n s) =
      powRat (3 / 4) n *
        (widthTrackingError s - widthCand * tangentRatio * (s.density - criticalDensity)) +
      powRat (7 / 8) n * (widthCand * tangentRatio * (s.density - criticalDensity)) := by
  unfold widthTrackingError
  have width := coupled_width_error_closed_form s n
  have target := moving_target_gap s n
  have initial := targetWidth_sub_equilibrium s.density
  simp only [couplingSlope, criticalDensity] at width target initial ⊢
  linear_combination width - target + powRat (3 / 4) n * initial

/-- From an initial width error opposite to the density offset, there is a unique
first step at which the width reaches or crosses the moving target. The product
of the width error and the initial density offset is nonnegative exactly from
that step onward, and strictly positive after it. -/
theorem moving_target_unique_first_crossing (s : State)
    (initial : widthTrackingError s * (s.density - criticalDensity) < 0) :
    ∃! first : Nat, 0 < first ∧
      (∀ n : Nat, 0 ≤ widthTrackingError (iterState n s) *
        (s.density - criticalDensity) ↔ first ≤ n) ∧
      (∀ n : Nat, first < n → 0 < widthTrackingError (iterState n s) *
        (s.density - criticalDensity)) := by
  let gap := s.density - criticalDensity
  let coefficient := couplingSlope * gap ^ 2
  let scaled (n : Nat) :=
    widthTrackingError s * gap + coefficient * ((7 / 6 : Rat) ^ n - 1)
  have gap_nonzero : gap ≠ 0 := by
    intro h
    have error : widthTrackingError s * gap < 0 := initial
    rw [h, mul_zero] at error
    exact (lt_irrefl 0) error
  have coefficient_pos : 0 < coefficient :=
    mul_pos couplingSlope_pos (sq_pos_of_ne_zero gap_nonzero)
  have exact_error (n : Nat) :
      widthTrackingError (iterState n s) * gap = (3 / 4 : Rat) ^ n * scaled n := by
    have rates : (7 / 8 : Rat) ^ n = (3 / 4 : Rat) ^ n * (7 / 6 : Rat) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [iterState_width_tracking_error]
    simp only [powRat_eq_pow, rates, scaled, coefficient, gap, couplingSlope]
    ring
  have error_sign (n : Nat) :
      0 ≤ widthTrackingError (iterState n s) * gap ↔ 0 ≤ scaled n := by
    rw [exact_error]
    exact mul_nonneg_iff_of_pos_left (by positivity)
  have increasing : StrictMono scaled := by
    intro first second ordered
    have powers := pow_lt_pow_right₀ (show (1 : Rat) < 7 / 6 by norm_num) ordered
    exact add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_left (sub_lt_sub_right powers 1) coefficient_pos)
  have eventually : ∃ n, 0 ≤ scaled n := by
    obtain ⟨n, large⟩ := pow_unbounded_of_one_lt
      (1 - widthTrackingError s * gap / coefficient) (show (1 : Rat) < 7 / 6 by norm_num)
    have bound : -(widthTrackingError s * gap) / coefficient < (7 / 6 : Rat) ^ n - 1 := by
      rw [neg_div]
      linarith only [large]
    exact ⟨n, by
      have cross := (div_lt_iff₀ coefficient_pos).mp bound
      rw [mul_comm] at cross
      dsimp [scaled]
      linarith only [cross]⟩
  have initially : scaled 0 < 0 := by simpa [scaled, gap] using initial
  have first_pos : 0 < Nat.find eventually := by
    apply Nat.pos_of_ne_zero
    intro first_zero
    have first_nonneg := Nat.find_spec eventually
    rw [first_zero] at first_nonneg
    exact (not_le.mpr initially) first_nonneg
  refine ⟨Nat.find eventually, ⟨first_pos, ?_, ?_⟩, ?_⟩
  · intro n
    rw [error_sign]
    exact ⟨Nat.find_min' eventually, fun hn =>
      (Nat.find_spec eventually).trans (increasing.monotone hn)⟩
  · intro n later
    rw [exact_error]
    exact mul_pos (by positivity) ((Nat.find_spec eventually).trans_lt (increasing later))
  · intro other h
    exact le_antisymm ((h.2.1 _).mp ((error_sign _).mpr (Nat.find_spec eventually)))
      (Nat.find_min' eventually ((error_sign _).mp ((h.2.1 _).mpr le_rfl)))

/-- Starting at density zero, one can hit the new target from a different width
or cross it in one step. Both starting widths lie in the stated width box. -/
theorem moving_target_hit_and_cross :
    (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
      0 < widthTrackingError s ∧ widthTrackingError (evolve s) = 0) ∧
      (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
        0 < widthTrackingError s ∧ widthTrackingError (evolve s) < 0) := by
  constructor
  · refine ⟨⟨0, targetWidth 0 + 4 * (targetWidth (1 / 8) - targetWidth 0) / 3, 0⟩,
      rfl, ?_, ?_, ?_⟩
    all_goals
      norm_num [InInterval, widthTrackingError, targetWidth, widthCand, tangentRatio,
        evolve, densityStep, widthStep, criticalDensity, relaxDensity, relaxWidth]
  · refine ⟨⟨0, (targetWidth 0 + targetWidth (1 / 8)) / 2, 0⟩, rfl, ?_, ?_, ?_⟩
    all_goals
      norm_num [InInterval, widthTrackingError, targetWidth, widthCand, tangentRatio,
        evolve, densityStep, widthStep, criticalDensity, relaxDensity, relaxWidth]

end

end DesiSigmaDensity

end LeanPool
