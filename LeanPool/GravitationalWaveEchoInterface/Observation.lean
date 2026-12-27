/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Evolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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

private theorem echoSpacing_zero (start speed gain target initial : Rat) :
    echoSpacing start speed gain target initial 0 = delay initial speed := by
  rw [echoSpacing_eq_delay]
  rfl

/-- Three consecutive spacings come from positive rational initial and target widths and
a gain in `[0, 1]` exactly when the first spacing is positive and either they are all equal,
or their reconstructed gain and target spacing satisfy the indicated physical bounds. -/
theorem echo_spacings_feasible_iff (start speed first second third : Rat) (hSpeed : 0 < speed) :
    let inferredGain := 1 - (third - second) / (second - first)
    (∃ gain target initial : Rat, 0 ≤ gain ∧ gain ≤ 1 ∧ 0 < target ∧ 0 < initial ∧
      echoSpacing start speed gain target initial 0 = first ∧
      echoSpacing start speed gain target initial 1 = second ∧
      echoSpacing start speed gain target initial 2 = third) ↔
    0 < first ∧
      ((second = first ∧ third = second) ∨
        (second ≠ first ∧ 0 < inferredGain ∧ inferredGain ≤ 1 ∧
          0 < (second - (1 - inferredGain) * first) / inferredGain)) := by
  dsimp only
  constructor
  · rintro ⟨gain, target, initial, hg0, hg1, hTarget, hInitial, hFirst, hSecond, hThird⟩
    have hFirstPos : 0 < first := by
      rw [echoSpacing_zero] at hFirst
      exact hFirst ▸ delay_pos hInitial hSpeed
    refine ⟨hFirstPos, ?_⟩
    have hFirstStep := echoSpacing_succ start speed gain target initial 0
    have hSecondStep := echoSpacing_succ start speed gain target initial 1
    rw [hFirst, hSecond] at hFirstStep
    rw [hSecond, hThird] at hSecondStep
    by_cases hConstant : second = first
    · refine Or.inl ⟨hConstant, ?_⟩
      rw [hConstant] at hFirstStep hSecondStep ⊢
      linarith only [hFirstStep, hSecondStep]
    · have hGain : 0 < gain := by
        rcases eq_or_lt_of_le hg0 with hZero | hPositive
        · rw [← hZero] at hFirstStep
          exact False.elim (hConstant (by linarith only [hFirstStep]))
        · exact hPositive
      have hRatio : (third - second) / (second - first) = 1 - gain := by
        apply (div_eq_iff (sub_ne_zero.mpr hConstant)).2
        linear_combination hSecondStep - hFirstStep
      have hDelay : (second - (1 - gain) * first) / gain = delay target speed := by
        apply (div_eq_iff hGain.ne').2
        linear_combination hFirstStep
      rw [hRatio, sub_sub_cancel, hDelay]
      exact Or.inr ⟨hConstant, hGain, hg1, delay_pos hTarget hSpeed⟩
  · rintro ⟨hFirst, hConstant | hVarying⟩
    · obtain ⟨hSecond, hThird⟩ := hConstant
      let initial := first * speed / 2
      have hInitial : 0 < initial := by dsimp [initial]; positivity
      have hDelay : delay initial speed = first := by
        unfold delay initial
        field_simp [hSpeed.ne']
      have hZero := echoSpacing_zero start speed 0 initial initial
      rw [hDelay] at hZero
      have hNext := echoSpacing_succ start speed 0 initial initial 0
      have hLast := echoSpacing_succ start speed 0 initial initial 1
      have hOne : echoSpacing start speed 0 initial initial 1 = first := by
        rw [hZero] at hNext
        linarith only [hNext]
      refine ⟨0, initial, initial, le_rfl, zero_le_one, hInitial, hInitial,
        hZero, hOne.trans hSecond.symm, ?_⟩
      rw [hOne] at hLast
      linarith only [hLast, hSecond, hThird]
    · obtain ⟨hDifferent, hGain, hGainLe, hTarget⟩ := hVarying
      let gain := 1 - (third - second) / (second - first)
      let targetSpacing := (second - (1 - gain) * first) / gain
      let target := targetSpacing * speed / 2
      let initial := first * speed / 2
      change 0 < gain at hGain
      change gain ≤ 1 at hGainLe
      change 0 < targetSpacing at hTarget
      have hTargetPos : 0 < target := by dsimp only [target]; positivity
      have hInitialPos : 0 < initial := by dsimp only [initial]; positivity
      have hDelayTarget : delay target speed = targetSpacing := by
        unfold delay target
        field_simp [hSpeed.ne']
      have hDelayInitial : delay initial speed = first := by
        unfold delay initial
        field_simp [hSpeed.ne']
      have hZero := echoSpacing_zero start speed gain target initial
      rw [hDelayInitial] at hZero
      have hRecoversSecond : targetSpacing * gain = second - (1 - gain) * first :=
        (div_mul_cancel₀ _ hGain.ne')
      have hOne := echoSpacing_succ start speed gain target initial 0
      rw [hZero, hDelayTarget] at hOne
      have hOneEq : echoSpacing start speed gain target initial 1 = second := by
        linear_combination hOne + hRecoversSecond
      have hTwo := echoSpacing_succ start speed gain target initial 1
      rw [hOneEq, hDelayTarget] at hTwo
      have hRatio : (1 - gain) * (second - first) = third - second := by
        apply (eq_div_iff (sub_ne_zero.mpr hDifferent)).1
        dsimp [gain]
        ring
      exact ⟨gain, target, initial, hGain.le, hGainLe, hTargetPos, hInitialPos, hZero,
        hOneEq, by linear_combination hTwo + hRatio + hRecoversSecond⟩

/-- Constant spacings identify the initial width at known speed. All gains work with
target equal to that width, and zero gain works with any target. -/
theorem constant_echo_spacings_iff {start speed gain target initial datum : Rat}
    (hSpeed : speed ≠ 0) :
    (∀ n, echoSpacing start speed gain target initial n = datum) ↔
      initial = datum * speed / 2 ∧ (gain = 0 ∨ target = initial) := by
  have hZero := echoSpacing_zero start speed gain target initial
  have hInitial (hDatum : delay initial speed = datum) : initial = datum * speed / 2 := by
    rw [← hDatum, delay_identifies_width hSpeed]
  constructor
  · intro hAll
    have hDatum : delay initial speed = datum := hZero.symm.trans (hAll 0)
    refine ⟨hInitial hDatum, ?_⟩
    have hNext := echoSpacing_succ start speed gain target initial 0
    rw [hAll, hAll] at hNext
    have hProduct : gain * (delay target speed - datum) = 0 := by
      linear_combination -hNext
    rcases mul_eq_zero.mp hProduct with hGain | hTarget
    · exact Or.inl hGain
    · have hEq := sub_eq_zero.mp hTarget
      have hTargetWidth : target = datum * speed / 2 := by
        rw [← hEq, delay_identifies_width hSpeed]
      exact Or.inr (hTargetWidth.trans (hInitial hDatum).symm)
  · rintro ⟨hWidth, hDegenerate⟩ n
    have hDatum : delay initial speed = datum := by
      rw [hWidth]
      unfold delay
      field_simp [hSpeed]
    induction n with
    | zero => exact hZero.trans hDatum
    | succ n ih =>
      rw [echoSpacing_succ, ih]
      rcases hDegenerate with rfl | rfl
      · ring
      · rw [hDatum]
        ring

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
