/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Rat.Defs

public import LeanPool.DesiSigmaDensity.Basic

/-!
# Width and density relaxation and an independent phase clock

Density relaxes an eighth of the distance to one. Width relaxes a quarter
of the distance to the target at the current density. The phase coordinate
advances by a fixed increment and does not enter either relaxation.

The scalar width results here hold for a fixed target. The coupled box
invariance allows the target to move. The current-target tracking formula
and its crossing results are in `Coupled`.
-/

namespace LeanPool

namespace DesiSigmaDensity

public section

/-- One specified width step toward target `t`. -/
@[expose] def widthStep (t w : Rat) : Rat := w + relaxWidth * (t - w)

/-- One specified density step toward critical `c`. -/
@[expose] def densityStep (c d : Rat) : Rat := d + relaxDensity * (c - d)

/-- One specified phase step, one Gyr of declared relative phase. -/
@[expose] def phaseStep (p : Rat) : Rat := p + phaseRateOf period1 period2


/-- Coupled state: relative phase, interface width, normalized density. -/
structure State where
  /-- Relative phase of the independent clock, in cycles. -/
  phase : Rat
  /-- Current interface width in the model's normalized units. -/
  width : Rat
  /-- Current density relative to the normalized critical density. -/
  density : Rat

/-- The specified coupled evolution step. -/
@[expose] def evolve (s : State) : State :=
  ⟨phaseStep s.phase, widthStep (targetWidth s.density) s.width,
    densityStep criticalDensity s.density⟩

/-- Iterates of a scalar step map. -/
@[expose] def iterRat (f : Rat → Rat) : Nat → Rat → Rat
  | 0, x => x
  | n + 1, x => f (iterRat f n x)

/-- Iterates of the coupled evolution. -/
@[expose] def iterState : Nat → State → State
  | 0, s => s
  | n + 1, s => evolve (iterState n s)

/-- Zero iterates. -/
theorem iterRat_zero (f : Rat → Rat) (x : Rat) : iterRat f 0 x = x := by
  simp [iterRat]

/-- Successor iterate. -/
theorem iterRat_succ (f : Rat → Rat) (n : Nat) (x : Rat) :
    iterRat f (n + 1) x = f (iterRat f n x) := by
  simp [iterRat]

/-- Zero evolution steps. -/
theorem iterState_zero (s : State) : iterState 0 s = s := by
  simp [iterState]

/-- Successor evolution step. -/
theorem iterState_succ (n : Nat) (s : State) :
    iterState (n + 1) s = evolve (iterState n s) := by
  simp [iterState]

/-- Width step as convex combination. -/
theorem widthStep_eq (t w : Rat) : widthStep t w = (3 / 4) * w + (1 / 4) * t := by
  unfold widthStep relaxWidth; grind

/-- Density step as convex combination. -/
theorem densityStep_eq (c d : Rat) : densityStep c d = (7 / 8) * d + (1 / 8) * c := by
  unfold densityStep relaxDensity; grind

/-- Width error contracts by exactly `3/4` per step. -/
theorem widthStep_error (t w : Rat) : widthStep t w - t = (3 / 4) * (w - t) := by
  unfold widthStep relaxWidth; grind

/-- Density error contracts by exactly `7/8` per step. -/
theorem densityStep_error (c d : Rat) : densityStep c d - c = (7 / 8) * (d - c) := by
  unfold densityStep relaxDensity; grind

/-- Target is a fixed point of the width step. -/
theorem widthStep_fixed (t : Rat) : widthStep t t = t := by
  unfold widthStep relaxWidth; grind

/-- Critical density is a fixed point of the density step. -/
theorem densityStep_fixed (c : Rat) : densityStep c c = c := by
  unfold densityStep relaxDensity; grind

/-- Width fixed points are exactly the target: uniqueness. -/
theorem widthStep_fixed_iff {t w : Rat} : widthStep t w = w ↔ w = t := by
  constructor <;> intro h <;> simp only [widthStep, relaxWidth] at h ⊢ <;> grind

/-- Density fixed points are exactly critical: uniqueness. -/
theorem densityStep_fixed_iff {c d : Rat} : densityStep c d = d ↔ d = c := by
  constructor <;> intro h <;> simp only [densityStep, relaxDensity] at h ⊢ <;> grind

/-- Width step from below: moves up, never overshoots. -/
theorem widthStep_between {t w : Rat} (h : w ≤ t) : w ≤ widthStep t w ∧ widthStep t w ≤ t := by
  constructor <;> simp only [widthStep, relaxWidth] <;> grind

/-- Width step from above: moves down, never overshoots. -/
theorem widthStep_between_above {t w :
    Rat} (h : t ≤ w) : t ≤ widthStep t w ∧ widthStep t w ≤ w := by
  constructor <;> simp only [widthStep, relaxWidth] <;> grind

/-- Density step from below never overshoots critical. -/
theorem densityStep_between {c d :
    Rat} (h : d ≤ c) : d ≤ densityStep c d ∧ densityStep c d ≤ c := by
  constructor <;> simp only [densityStep, relaxDensity] <;> grind

/-- Density step from above never overshoots critical. -/
theorem densityStep_between_above {c d :
    Rat} (h : c ≤ d) : c ≤ densityStep c d ∧ densityStep c d ≤ d := by
  constructor <;> simp only [densityStep, relaxDensity] <;> grind

/-- Width step monotone in current width. -/
theorem widthStep_mono_w {t w v : Rat} (h : w ≤ v) : widthStep t w ≤ widthStep t v := by
  unfold widthStep relaxWidth; grind

/-- Width step monotone in target: coupling direction. -/
theorem widthStep_mono_t {t u w : Rat} (h : t ≤ u) : widthStep t w ≤ widthStep u w := by
  unfold widthStep relaxWidth; grind

/-- Density step monotone. -/
theorem densityStep_mono {c d e : Rat} (h : d ≤ e) : densityStep c d ≤ densityStep c e := by
  unfold densityStep relaxDensity; grind

/-- One width step contracts trajectory separation by `3/4`. -/
theorem widthStep_contract (t w v : Rat) :
    absRat (widthStep t w - widthStep t v) = (3 / 4) * absRat (w - v) := by
  have e : widthStep t w - widthStep t v = (3 / 4) * (w - v) := by
      unfold widthStep relaxWidth; grind
  rw [e, absRat_mul, absRat_of_nonneg (by grind)]

/-- One density step contracts trajectory separation by `7/8`. -/
theorem densityStep_contract (c d e : Rat) :
    absRat (densityStep c d - densityStep c e) = (7 / 8) * absRat (d - e) := by
  have e : densityStep c d - densityStep c e = (7 / 8) * (d - e) := by
      unfold densityStep relaxDensity; grind
  rw [e, absRat_mul, absRat_of_nonneg (by grind)]

/-- Width step preserves any interval containing start and target. -/
theorem widthStep_interval {t lo hi w : Rat} (ht : InInterval lo hi t)
    (hw : InInterval lo hi w) : InInterval lo hi (widthStep t w) := by
  have e : widthStep t w = (1 - relaxWidth) * w + relaxWidth * t := by
      unfold widthStep relaxWidth; grind
  rw [e]
  exact InInterval_convex hw ht (by unfold relaxWidth; grind) (by unfold relaxWidth; grind)

/-- Density step preserves any interval containing start and critical. -/
theorem densityStep_interval {c lo hi d : Rat} (hc : InInterval lo hi c)
    (hd : InInterval lo hi d) : InInterval lo hi (densityStep c d) := by
  have e : densityStep c d = (1 - relaxDensity) * d + relaxDensity * c := by
      unfold densityStep relaxDensity; grind
  rw [e]
  exact InInterval_convex hd hc (by unfold relaxDensity; grind) (by unfold relaxDensity; grind)

/-- Phase strictly advances every step. -/
theorem phaseStep_gt (p : Rat) : p < phaseStep p := by
  unfold phaseStep phaseRateOf period1 period2; grind

/-- Phase step commutes with offsets. -/
theorem phaseStep_add (p q : Rat) : phaseStep (p + q) = phaseStep p + q := by
  unfold phaseStep; grind

private theorem iterRat_eq_iterate (f : Rat → Rat) (n : Nat) (x : Rat) :
    iterRat f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterRat_succ, Function.iterate_succ_apply', ih]

private theorem affine_error_iterate (f : Rat → Rat) (a t x : Rat) (n : Nat)
    (step : ∀ y, f y - t = a * (y - t)) :
    iterRat f n x - t = powRat a n * (x - t) := by
  have commutes : Function.Semiconj (fun y : Rat => y - t) f (a * ·) := step
  rw [iterRat_eq_iterate, powRat_eq_pow]
  calc
    f^[n] x - t = (a * ·)^[n] (x - t) := (commutes.iterate_right n) x
    _ = a ^ n * (x - t) := mul_left_iterate_apply a (x - t)

/-- MAIN: closed-form width error in the fixed-target subsystem. -/
theorem width_iterate_error_closed_form (t w : Rat) (n : Nat) :
    iterRat (widthStep t) n w - t = powRat (3 / 4) n * (w - t) :=
  affine_error_iterate (widthStep t) (3 / 4) t w n (widthStep_error t)

/-- MAIN: closed-form density error under the specified evolution. -/
theorem density_iterate_error_closed_form (c d : Rat) (n : Nat) :
    iterRat (densityStep c) n d - c = powRat (7 / 8) n * (d - c) :=
  affine_error_iterate (densityStep c) (7 / 8) c d n (densityStep_error c)

/-- MAIN: finite-time non-attainment and no crossing for a fixed width target. -/
theorem width_no_finite_attainment {t w : Rat} (h : w ≠ t) (n : Nat) :
    iterRat (widthStep t) n w ≠ t ∧
    (w < t → iterRat (widthStep t) n w < t) ∧
    (t < w → t < iterRat (widthStep t) n w) := by
  have e := width_iterate_error_closed_form t w n
  have hp := powRat_three_quarters_pos n
  have hne : w - t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    rw [hc] at e
    have : powRat (3 / 4) n * (w - t) = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl h1 => exact powRat_three_quarters_ne n h1
    | inr h1 => exact hne h1
  · intro hlt
    have hprod := Rat.mul_pos hp (show (0:Rat) < t - w by grind)
    grind
  · intro hlt
    have hprod := Rat.mul_pos hp (show (0:Rat) < w - t by grind)
    grind

/-- MAIN: exact trajectory contraction over iterates. -/
theorem trajectory_contraction_iterate (t w v : Rat) (n : Nat) :
    absRat (iterRat (widthStep t) n w - iterRat (widthStep t) n v) =
      powRat (3 / 4) n * absRat (w - v) := by
  have ew := width_iterate_error_closed_form t w n
  have ev := width_iterate_error_closed_form t v n
  have e : iterRat (widthStep t) n w - iterRat (widthStep t) n v
      = powRat (3 / 4) n * (w - v) := by grind
  rw [e, absRat_mul,
    absRat_of_nonneg (by have := powRat_three_quarters_pos n; grind)]

/-- Width iterates stay between start and target: reachable set is one-sided. -/
theorem width_iterate_between {t w : Rat} (h : w ≤ t) (n : Nat) :
    w ≤ iterRat (widthStep t) n w ∧ iterRat (widthStep t) n w ≤ t := by
  have e := width_iterate_error_closed_form t w n
  have hp := powRat_three_quarters_pos n
  have hle := powRat_three_quarters_le_one n
  constructor
  · by_cases hz : w = t
    · subst hz; grind
    · have hprod := Rat.mul_pos hp (show (0:Rat) < t - w by grind)
      have h2 := Rat.mul_le_mul_of_nonneg_left hle
        (show (0:Rat) ≤ t - w by grind)
      grind
  · by_cases hz : w = t
    · subst hz; grind
    · have hprod := Rat.mul_pos hp (show (0:Rat) < t - w by grind)
      grind

/-- Width iterates from above stay between target and start. -/
theorem width_iterate_between_above {t w : Rat} (h : t ≤ w) (n : Nat) :
    t ≤ iterRat (widthStep t) n w ∧ iterRat (widthStep t) n w ≤ w := by
  have e := width_iterate_error_closed_form t w n
  have hp := powRat_three_quarters_pos n
  have hle := powRat_three_quarters_le_one n
  constructor
  · by_cases hz : w = t
    · subst hz; grind
    · have hprod := Rat.mul_pos hp (show (0:Rat) < w - t by grind)
      grind
  · by_cases hz : w = t
    · subst hz; grind
    · have hprod := Rat.mul_pos hp (show (0:Rat) < w - t by grind)
      have h2 := Rat.mul_le_mul_of_nonneg_left hle
        (show (0:Rat) ≤ w - t by grind)
      grind

/-- Width iterates from below increase step by step. -/
theorem width_iterate_mono_step {t w : Rat} (h : w ≤ t) (n : Nat) :
    iterRat (widthStep t) n w ≤ iterRat (widthStep t) (n + 1) w := by
  rw [iterRat_succ]
  exact (widthStep_between (width_iterate_between h n).2).1

/-- Width iterates from above decrease step by step. -/
theorem width_iterate_antitone_step {t w : Rat} (h : t ≤ w) (n : Nat) :
    iterRat (widthStep t) (n + 1) w ≤ iterRat (widthStep t) n w := by
  rw [iterRat_succ]
  exact (widthStep_between_above (width_iterate_between_above h n).1).2

/-- Density iterates stay between start and critical. -/
theorem density_iterate_between {c d : Rat} (h : d ≤ c) (n : Nat) :
    d ≤ iterRat (densityStep c) n d ∧ iterRat (densityStep c) n d ≤ c := by
  have e := density_iterate_error_closed_form c d n
  have hp := powRat_seven_eighths_pos n
  have hle := powRat_seven_eighths_le_one n
  by_cases hz : d = c
  · subst hz; grind
  · have hprod := Rat.mul_pos hp (show (0:Rat) < c - d by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left hle
      (show (0:Rat) ≤ c - d by grind)
    constructor <;> grind

/-- Density iterates from above stay between critical and start. -/
theorem density_iterate_between_above {c d : Rat} (h : c ≤ d) (n : Nat) :
    c ≤ iterRat (densityStep c) n d ∧ iterRat (densityStep c) n d ≤ d := by
  have e := density_iterate_error_closed_form c d n
  have hp := powRat_seven_eighths_pos n
  have hle := powRat_seven_eighths_le_one n
  by_cases hz : d = c
  · subst hz; grind
  · have hprod := Rat.mul_pos hp (show (0:Rat) < d - c by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left hle
      (show (0:Rat) ≤ d - c by grind)
    constructor <;> grind

/-- Phase iterates advance exactly linearly at the declared rate. -/
theorem phase_iterate_closed_form (p : Rat) (n : Nat) :
    iterRat phaseStep n p = p + (n : Rat) * phaseRateOf period1 period2 := by
  induction n with
  | zero => rw [iterRat_zero]; grind
  | succ n ih =>
    rw [iterRat_succ, ih]
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by push_cast; grind
    rw [hc]
    unfold phaseStep; grind

/-- Phase strictly increases at every step, forever. -/
theorem phase_iterate_strict_mono (p : Rat) (n : Nat) :
    iterRat phaseStep n p < iterRat phaseStep (n + 1) p := by
  rw [iterRat_succ]; exact phaseStep_gt _

/-- Evolved phase component. -/
theorem evolve_phase (s : State) : (evolve s).phase = phaseStep s.phase := by
  rfl

/-- Evolved width component, coupled to density. -/
theorem evolve_width (s :
    State) : (evolve s).width = widthStep (targetWidth s.density) s.width := by
  rfl

/-- Evolved density component. -/
theorem evolve_density (s :
    State) : (evolve s).density = densityStep criticalDensity s.density := by
  rfl

/-- Coupled phase after n steps, exact. -/
theorem iterState_phase (s : State) (n : Nat) :
    (iterState n s).phase = s.phase + (n : Rat) * phaseRateOf period1 period2 := by
  induction n with
  | zero => rw [iterState_zero]; grind
  | succ n ih =>
    rw [iterState_succ, evolve_phase, ih]
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by push_cast; grind
    rw [hc]
    unfold phaseStep; grind

/-- Coupled density error after n steps, exact closed form. -/
theorem iterState_density_error (s : State) (n : Nat) :
    (iterState n s).density - criticalDensity =
      powRat (7 / 8) n * (s.density - criticalDensity) := by
  induction n with
  | zero => simp [iterState, powRat]
  | succ n ih =>
    rw [iterState_succ, evolve_density, densityStep_error, ih, powRat_succ]
    grind

/-- Width target increases with density: the coupling sign. -/
theorem targetWidth_mono {d e : Rat} (h : d ≤ e) : targetWidth d ≤ targetWidth e := by
  have h1 : tangentRatio * d ≤ tangentRatio * e :=
      Rat.mul_le_mul_of_nonneg_left h (by unfold tangentRatio; grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left
      (show (1:Rat) + tangentRatio * d ≤ 1 + tangentRatio * e by grind)
      (by unfold widthCand; grind : (0:Rat) ≤ widthCand)
  unfold targetWidth widthCand tangentRatio; grind

/-- Width target positive at nonnegative density. -/
theorem targetWidth_pos {d : Rat} (h : 0 ≤ d) : 0 < targetWidth d := by
  have h1 : 0 ≤ tangentRatio * d :=
      Rat.mul_nonneg (by unfold tangentRatio; grind) h
  have h2 := Rat.mul_pos (show (0:Rat) < widthCand by unfold widthCand; grind)
      (show (0:Rat) < 1 + tangentRatio * d by grind)
  unfold targetWidth widthCand tangentRatio; grind

/-- Width target below one throughout the density box. -/
theorem targetWidth_le_one {d : Rat} (_h0 : 0 ≤ d) (h2 : d ≤ 2) : targetWidth d ≤ 1 := by
  have hm := targetWidth_mono h2
  unfold targetWidth widthCand tangentRatio; grind

/-- One coupled step preserves the density and width boxes. -/
theorem evolve_invariant_step {s : State} (hd : InInterval 0 2 s.density)
    (hw : InInterval 0 1 s.width) :
    InInterval 0 2 (evolve s).density ∧ InInterval 0 1 (evolve s).width := by
  have hd' := hd
  obtain ⟨hd0, hd2⟩ := hd
  constructor
  · rw [evolve_density]
    apply densityStep_interval _ hd'
    unfold InInterval criticalDensity
    grind
  · rw [evolve_width]
    exact widthStep_interval
      ⟨by have := targetWidth_pos hd0; grind, targetWidth_le_one hd0 hd2⟩ hw

/-- MAIN: the coupled update preserves the box and gives the one-step widths at two corners. -/
theorem evolve_invariant_interval_attained {s : State} (hd : InInterval 0 2 s.density)
    (hw : InInterval 0 1 s.width) (n : Nat) :
    InInterval 0 2 (iterState n s).density ∧
    InInterval 0 1 (iterState n s).width ∧
    widthStep (targetWidth 0) 0 = targetWidth 0 / 4 ∧
    widthStep (targetWidth 2) 1 = 3 / 4 + targetWidth 2 / 4 := by
  have key : ∀ m : Nat, InInterval 0 2 (iterState m s).density ∧
        InInterval 0 1 (iterState m s).width := by
    intro m
    induction m with
    | zero => exact ⟨hd, hw⟩
    | succ m ih =>
      rw [iterState_succ]
      exact evolve_invariant_step ih.1 ih.2
  refine ⟨(key n).1, (key n).2, ?_, ?_⟩ <;> simp only [widthStep, relaxWidth] <;> grind

/-- Higher density pulls the next width higher: coupling is monotone. -/
theorem evolve_width_mono_density {s t : State} (hd : s.density ≤ t.density)
    (hw : s.width = t.width) : (evolve s).width ≤ (evolve t).width := by
  rw [evolve_width, evolve_width, ← hw]
  exact widthStep_mono_t (targetWidth_mono hd)

/-- Density order is preserved by evolution. -/
theorem evolve_density_mono {s t : State} (hd : s.density ≤ t.density) :
    (evolve s).density ≤ (evolve t).density := by
  rw [evolve_density, evolve_density]; exact densityStep_mono hd

/-- One width iterate, explicit. -/
theorem width_iterate_small_one (t w :
    Rat) : iterRat (widthStep t) 1 w = (3 / 4) * w + (1 / 4) * t := by
  rw [iterRat_succ, iterRat_zero, widthStep_eq]

/-- Two width iterates, explicit weights. -/
theorem width_iterate_small_two (t w :
    Rat) : iterRat (widthStep t) 2 w = (9 / 16) * w + (7 / 16) * t := by
  have e := width_iterate_error_closed_form t w 2
  simp [powRat] at e
  grind

/-- Two density iterates, explicit weights. -/
theorem density_iterate_small_two (c d :
    Rat) : iterRat (densityStep c) 2 d = (49 / 64) * d + (15 / 64) * c := by
  have e := density_iterate_error_closed_form c d 2
  simp [powRat] at e
  grind

/-- Three width steps at least halve the error: a timing bound. -/
theorem width_error_halved_by_three (t w : Rat) :
    absRat (iterRat (widthStep t) 3 w - t) ≤ (1 / 2) * absRat (w - t) := by
  have e := width_iterate_error_closed_form t w 3
  have hp : powRat (3 / 4) 3 = 27 / 64 := by simp [powRat]; grind
  rw [e, hp, absRat_mul, absRat_of_nonneg (by grind)]
  have := Rat.mul_le_mul_of_nonneg_right
    (show (27:Rat) / 64 ≤ 1 / 2 by grind) (absRat_nonneg (w - t))
  grind

/-- Six density steps at least halve the error. -/
theorem density_error_halved_by_six (c d : Rat) :
    absRat (iterRat (densityStep c) 6 d - c) ≤ (1 / 2) * absRat (d - c) := by
  have e := density_iterate_error_closed_form c d 6
  have hp : powRat (7 / 8) 6 ≤ 1 / 2 := by
    simp [powRat]; grind
  rw [e, absRat_mul,
    absRat_of_nonneg (by have := powRat_seven_eighths_pos 6; grind)]
  have := Rat.mul_le_mul_of_nonneg_right hp (absRat_nonneg (d - c))
  grind


/-! ## Error magnitudes and concrete trajectories -/

/-- Width error magnitude decays exactly by `(3/4)^n`. -/
theorem width_iterate_error_abs (t w : Rat) (n : Nat) :
    absRat (iterRat (widthStep t) n w - t) =
      powRat (3 / 4) n * absRat (w - t) := by
  rw [width_iterate_error_closed_form, absRat_mul,
  absRat_of_nonneg (by have := powRat_three_quarters_pos n; grind)]

/-- Density error magnitude decays exactly by `(7/8)^n`. -/
theorem density_iterate_error_abs (c d : Rat) (n : Nat) :
    absRat (iterRat (densityStep c) n d - c) =
      powRat (7 / 8) n * absRat (d - c) := by
  rw [density_iterate_error_closed_form, absRat_mul,
  absRat_of_nonneg (by have := powRat_seven_eighths_pos n; grind)]

/-- Starting at target, width stays at target: attainment from itself. -/
theorem width_iterate_fixed (t : Rat) (n : Nat) : iterRat (widthStep t) n t = t := by
  have e := width_iterate_error_closed_form t t n
  rw [Rat.sub_self, Rat.mul_zero] at e
  grind

/-- Starting at critical, density stays critical. -/
theorem density_iterate_fixed (c : Rat) (n : Nat) : iterRat (densityStep c) n c = c := by
  have e := density_iterate_error_closed_form c c n
  rw [Rat.sub_self, Rat.mul_zero] at e
  grind

/-- Every width step strictly shrinks nonzero error. -/
theorem width_error_strict_shrink {t w : Rat} (h : w ≠ t) :
    absRat (widthStep t w - t) < absRat (w - t) := by
  rw [widthStep_error, absRat_mul, absRat_of_nonneg (by grind)]
  have hp : 0 < absRat (w - t) := absRat_pos_iff.mpr (by grind)
  have := Rat.mul_lt_mul_of_pos_right (show (3:Rat) / 4 < 1 by grind) hp
  grind

/-- Every density step strictly shrinks nonzero error. -/
theorem density_error_strict_shrink {c d : Rat} (h : d ≠ c) :
    absRat (densityStep c d - c) < absRat (d - c) := by
  rw [densityStep_error, absRat_mul, absRat_of_nonneg (by grind)]
  have hp : 0 < absRat (d - c) := absRat_pos_iff.mpr (by grind)
  have := Rat.mul_lt_mul_of_pos_right (show (7:Rat) / 8 < 1 by grind) hp
  grind

/-- Concrete trajectory: density from zero reaches an eighth in one step. -/
theorem evolve_concrete_density : (evolve ⟨0, 0, 0⟩).density = 1 / 8 := by
  unfold evolve densityStep criticalDensity relaxDensity; grind

/-- Concrete trajectory: width from zero at zero density. -/
theorem evolve_concrete_width : (evolve ⟨0, 0, 0⟩).width = 719 / 4000 := by
  unfold evolve widthStep targetWidth widthCand tangentRatio relaxWidth; grind

/-- Concrete trajectory: phase after one step. -/
theorem evolve_concrete_phase : (evolve ⟨0, 0, 0⟩).phase = 380 / 8757 := by
  unfold evolve phaseStep phaseRateOf period1 period2; grind

/-- Density trajectory from zero, exact closed form. -/
theorem iterState_density_from_zero (n : Nat) :
    (iterState n ⟨0, 0, 0⟩).density = 1 - powRat (7 / 8) n := by
  have e := iterState_density_error ⟨0, 0, 0⟩ n
  unfold criticalDensity at e
  grind

/-- Width never exceeds target from below. -/
theorem width_iterate_le_target_of_le {t w : Rat} (h : w ≤ t) (n : Nat) :
    iterRat (widthStep t) n w ≤ t := by
  exact (width_iterate_between h n).2

/-- Density never drops below critical from above. -/
theorem density_iterate_ge_critical_of_ge {c d : Rat} (h : c ≤ d) (n : Nat) :
    c ≤ iterRat (densityStep c) n d := by
  exact (density_iterate_between_above h n).1


end

end DesiSigmaDensity

end LeanPool
