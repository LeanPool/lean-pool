/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Evolution

/-! # Retention and gain regimes

Candidate model only. No added numbers. Abstract
retention regimes are exact: zero kills the train in
one step, unit magnitude preserves amplitude, above
unit grows it, negative retention flips sign each
echo. A physical impedance step always sits strictly
inside unit retention, proved in Basic. Width gain
regimes: critical gain arrives in one step, gain two
negates deviation, outside the stable band deviation
grows. -/

namespace LeanPool.GravitationalWaveEchoInterface

public section

theorem echo_zero_retention (A : Rat) (n : Nat) :
    echoAmp A 0 (n + 1) = 0 := by
  rw [echoAmp_succ]; grind [echoAmp, powR]

theorem echo_unit_retention (A : Rat) (n : Nat) :
    echoAmp A 1 n = A := by
  unfold echoAmp
  have h : powR (1 : Rat) n = 1 := by
    induction n with
    | zero => grind [powR]
    | succ k ih => rw [powR_succ, ih]; grind
  rw [h]; grind

theorem echo_neg_unit_abs (A : Rat) (n : Nat) :
    absR (echoAmp A (-1) n) = absR A := by
  rw [absR_echoAmp]
  have h : absR (-1 : Rat) = 1 := by
    rw [absR_of_nonpos (by grind)]; grind
  rw [h]
  have h2 : powR (1 : Rat) n = 1 := by
    induction n with
    | zero => grind [powR]
    | succ k ih => rw [powR_succ, ih]; grind
  rw [h2]; grind

theorem echo_growth_step {A R : Rat}
    (hR : 1 < absR R) (hA : A ≠ 0) (n : Nat) :
    absR (echoAmp A R n)
      < absR (echoAmp A R (n + 1)) := by
  rw [echoAmp_succ, absR_mul]
  have hpos : 0 < absR (echoAmp A R n) := by
    rw [absR_echoAmp]
    apply Rat.mul_pos (absR_pos_of_ne hA)
    apply powR_pos
    have := absR_nonneg R; grind
  have hm := (Rat.mul_lt_mul_right hpos).mpr hR
  grind

theorem width_critical_one_step (R target A w : Rat) :
    (evolve R 1 target A w 1).2 = target := by
  rw [evolve_snd]; grind [powR]

theorem width_gain_two_negates (R target A w : Rat) :
    (evolve R 2 target A w 1).2 - target
      = - (w - target) := by
  rw [evolve_snd_sub_target]; grind [powR]

theorem width_unstable_step {R g target A w : Rat}
    (hg : 2 < g) (hw : w ≠ target) :
    absR (w - target)
      < absR ((evolve R g target A w 1).2 - target) := by
  rw [width_deviation_abs]
  have h1 : absR (1 - g) = g - 1 := by
    rw [absR_of_nonpos (by grind)]; grind
  rw [h1]
  have hpos : 0 < absR (w - target) :=
    absR_pos_of_ne (by intro hc; exact hw (by grind))
  have hm := (Rat.mul_lt_mul_right hpos).mpr
    (show (1:Rat) < g - 1 by grind)
  grind [powR]

theorem powR_one (n : Nat) : powR (1 : Rat) n = 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ, ih]; grind

theorem width_frozen_zero_gain (R target A w : Rat)
    (n : Nat) :
    (evolve R 0 target A w n).2 = w := by
  rw [evolve_snd]
  have h : (1 : Rat) - 0 = 1 := by grind
  rw [h, powR_one]; grind


/-! ## Main declarations -/

theorem retention_gain_regimes {A R target w : Rat} (hA : A ≠ 0) (n : Nat) :
    echoAmp A 0 (n + 1) = 0 ∧ echoAmp A 1 n = A ∧ absR (echoAmp A (-1) n) = absR A ∧ (1 < absR R → absR (echoAmp A R n) < absR (echoAmp A R (n + 1))) ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ (evolve R 1 target A w 1).2 = target ∧ (evolve R 0 target A w n).2 = w :=
  ⟨echo_zero_retention A n, echo_unit_retention A n, echo_neg_unit_abs A n, fun h => echo_growth_step h hA n, fun h hr => echoAmp_abs_decay_step h hA n hr, width_critical_one_step R target A w, width_frozen_zero_gain R target A w n⟩
