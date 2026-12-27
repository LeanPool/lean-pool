/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Timing observations in a cavity with evolving width

Each round trip takes the delay corresponding to the width at the beginning
of that round trip. Three consecutive measured spacings at known propagation
speed determine the width at the first observation, the relaxation gain, and
the target width when the first two spacings differ. Amplitude observations
constrain the reflectivity product independently.
-/

namespace LeanPool.GravitationalWaveEchoInterface

public section

/-- Cavity width at the start of a round trip, which is independent of amplitude and retention. -/
@[expose] def cavityWidth (gain target initial : Rat) (n : Nat) : Rat :=
  (evolve 0 gain target 0 initial n).2

/-- Arrival time obtained by adding the round-trip delays at the successive cavity widths. -/
@[expose] def evolvingArrival (start speed gain target initial : Rat) (n : Nat) : Rat :=
  start + sumR (fun j => delay (cavityWidth gain target initial j) speed) n

/-- Measured time between two successive echoes from the evolving cavity. -/
@[expose] def echoSpacing (start speed gain target initial : Rat) (n : Nat) : Rat :=
  evolvingArrival start speed gain target initial (n + 1) -
    evolvingArrival start speed gain target initial n

/-- An echo spacing measures the delay at the width at the beginning of its round trip. -/
theorem echoSpacing_eq_delay (start speed gain target initial : Rat) (n : Nat) :
    echoSpacing start speed gain target initial n =
      delay (cavityWidth gain target initial n) speed := by
  unfold echoSpacing evolvingArrival
  rw [sumR_succ]
  ring

/-- Under a convex update, any common lower bound on the target and initial width is preserved. -/
theorem cavityWidth_lower_bound {gain target initial lower : Rat} (hgain : 0 ≤ gain)
    (hgain_le : gain ≤ 1) (htarget : lower ≤ target) (hinitial : lower ≤ initial) (n : Nat) :
    lower ≤ cavityWidth gain target initial n := by
  induction n with
  | zero => exact hinitial
  | succ n ih =>
    change lower ≤ widthStep gain target (cavityWidth gain target initial n)
    unfold widthStep
    nlinarith only [mul_nonneg hgain (sub_nonneg.mpr htarget),
      mul_nonneg (sub_nonneg.mpr hgain_le) (sub_nonneg.mpr ih)]

/-- Positive initial and target widths yield positive round-trip delays and increasing arrivals
for nonnegative gain at most one and positive propagation speed. -/
theorem evolvingArrival_lt_next {start speed gain target initial : Rat} (hspeed : 0 < speed)
    (hgain : 0 ≤ gain) (hgain_le : gain ≤ 1) (htarget : 0 < target) (hinitial : 0 < initial)
    (n : Nat) : evolvingArrival start speed gain target initial n <
      evolvingArrival start speed gain target initial (n + 1) := by
  apply sub_pos.mp
  change 0 < echoSpacing start speed gain target initial n
  rw [echoSpacing_eq_delay]
  have hw := cavityWidth_lower_bound hgain hgain_le (min_le_left target initial)
    (min_le_right target initial) n
  exact delay_pos (lt_of_lt_of_le (lt_min htarget hinitial) hw) hspeed

private theorem echoSpacing_succ (start speed gain target initial : Rat) (n : Nat) :
    echoSpacing start speed gain target initial (n + 1) =
      (1 - gain) * echoSpacing start speed gain target initial n + gain * delay target speed := by
  rw [echoSpacing_eq_delay, echoSpacing_eq_delay]
  change delay (widthStep gain target (cavityWidth gain target initial n)) speed =
    (1 - gain) * delay (cavityWidth gain target initial n) speed + gain * delay target speed
  simp only [delay, widthStep, div_eq_mul_inv]
  ring

/-- Three consecutive spacings identify the current width, gain, and target at nonzero known
speed whenever the first two spacings differ. The gain is then nonzero. -/
theorem echoSpacing_identifies_relaxation {start speed gain target initial : Rat}
    (hspeed : speed ≠ 0) (n : Nat)
    (varies : echoSpacing start speed gain target initial (n + 1) ≠
      echoSpacing start speed gain target initial n) :
    let spacing := echoSpacing start speed gain target initial
    cavityWidth gain target initial n = spacing n * speed / 2 ∧
      gain = 1 - (spacing (n + 2) - spacing (n + 1)) / (spacing (n + 1) - spacing n) ∧
      target = (spacing (n + 1) - (1 - gain) * spacing n) / gain * speed / 2 := by
  let spacing := echoSpacing start speed gain target initial
  have first : spacing (n + 1) = (1 - gain) * spacing n + gain * delay target speed :=
    echoSpacing_succ start speed gain target initial n
  have second : spacing (n + 2) = (1 - gain) * spacing (n + 1) + gain * delay target speed :=
    echoSpacing_succ start speed gain target initial (n + 1)
  have hg : gain ≠ 0 := by
    intro hz
    exact varies (by simpa [hz, spacing] using first)
  have ratio : (spacing (n + 2) - spacing (n + 1)) / (spacing (n + 1) - spacing n) = 1 - gain := by
    apply (div_eq_iff (sub_ne_zero.mpr varies)).2
    linear_combination second - first
  have targetDelay : (spacing (n + 1) - (1 - gain) * spacing n) / gain = delay target speed := by
    apply (div_eq_iff hg).2
    linear_combination first
  refine ⟨?_, ?_, ?_⟩
  · rw [echoSpacing_eq_delay, delay_identifies_width hspeed]
  · change gain = 1 - (spacing (n + 2) - spacing (n + 1)) / (spacing (n + 1) - spacing n)
    rw [ratio]
    ring
  · change target = (spacing (n + 1) - (1 - gain) * spacing n) / gain * speed / 2
    rw [targetDelay, delay_identifies_width hspeed]

/-- The two impedance chains have different reflectivities and identical echo amplitudes
at every round trip. -/
theorem echo_retention_ambiguity :
    reflect 1 3 ≠ reflect 1 2 ∧ reflect 3 9 ≠ reflect 2 14 ∧
      ∀ amplitude : Rat, ∀ n : Nat,
        echoAmp amplitude (retention (reflect 1 3) (reflect 3 9)) n =
          echoAmp amplitude (retention (reflect 1 2) (reflect 2 14)) n := by
  norm_num [reflect, retention]

/-- If the first reflectivity is known and nonzero, a valid amplitude ratio recovers the second. -/
theorem echo_recovers_second_reflectivity {amplitude first second : Rat} (hamp : amplitude ≠ 0)
    (hfirst : first ≠ 0) (n : Nat) (hret : retention first second ≠ 0 ∨ n = 0) :
    (echoAmp amplitude (retention first second) (n + 1) /
      echoAmp amplitude (retention first second) n) / first = second := by
  rw [echo_ratio hamp n hret, retention, div_eq_iff hfirst, mul_comm]

end

end LeanPool.GravitationalWaveEchoInterface
