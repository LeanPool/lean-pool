/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaBeat.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Implicit midpoint origin of the width turn

Let a sector consist of two rational quadratures, with angular velocity the
reciprocal of the sector width. The implicit midpoint equations evaluate
their skew-linear right-hand sides at the average of the old and new states.
Solving these equations gives exactly the width-parametrized unit turn.
-/

namespace LeanPool

namespace DensitySigmaBeat

open scoped QuadraticAlgebra

public section

/-- The implicit midpoint equations for a skew-linear oscillator of width `sigma`. -/
@[expose] def widthMidpoint (sigma dt : Rat) (before after : Phasor) : Prop :=
  2 * sigma * (after.re - before.re) = -dt * (before.im + after.im) ∧
    2 * sigma * (after.im - before.im) = dt * (before.re + after.re)

private theorem rotateBy_iff_midpoint_turn (q : Rat) (before after : Phasor) :
    after = rotateBy q before ↔
      after.re - before.re = -q * (before.im + after.im) ∧
        after.im - before.im = q * (before.re + after.re) := by
  let generator : QuadraticAlgebra Rat (-1) 0 := ⟨0, -q⟩
  have hunit : IsUnit (1 + generator) := unitTurn_cayleyDenominator q
  have hstep : (1 + generator) * asQuadratic (rotateBy q before) =
      (1 - generator) * asQuadratic before := by
    rw [rotateBy, asQuadratic_mul, ← mul_assoc]
    rw [show (1 + generator) * asQuadratic (unitTurn q) = 1 - generator
      from unitTurn_cayleyEquation q]
  rw [← asQuadratic_injective.eq_iff, ← hunit.mul_right_inj, hstep]
  constructor
  · intro h
    have hr : after.re + q * after.im = before.re - q * before.im := by
      simpa [generator, asQuadratic, sub_eq_add_neg] using congrArg QuadraticAlgebra.re h
    have hi : after.im - q * after.re = before.im + q * before.re := by
      simpa [generator, asQuadratic, sub_eq_add_neg] using congrArg QuadraticAlgebra.im h
    exact ⟨by linear_combination hr, by linear_combination hi⟩
  · rintro ⟨hr, hi⟩
    ext <;> simp [generator, asQuadratic]
    · linear_combination hr
    · linear_combination hi

/-- A nonzero width determines a unique implicit midpoint update.
Its rotation has half-angle tangent `dt / (2 * sigma)`. -/
theorem widthMidpoint_iff_rotate {sigma : Rat} (hsigma : sigma ≠ 0)
    (dt : Rat) (before after : Phasor) :
    widthMidpoint sigma dt before after ↔ after = rotateBy (dt / (2 * sigma)) before := by
  have hden : 2 * sigma ≠ 0 := mul_ne_zero (by decide) hsigma
  rw [rotateBy_iff_midpoint_turn]
  unfold widthMidpoint
  rw [← neg_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff hden, eq_div_iff hden]
  exact ⟨fun h => ⟨by simpa only [mul_comm] using h.1, by simpa only [mul_comm] using h.2⟩,
    fun h => ⟨by simpa only [mul_comm] using h.1, by simpa only [mul_comm] using h.2⟩⟩

/-- The two sector midpoint equations uniquely specify each beat-model step.
The sector widths and duration are supplied parameters. -/
theorem midpoint_step_iff {p : BeatParams} (hA : p.sigmaA ≠ 0) (hB : p.sigmaB ≠ 0)
    (before after : BeatState) :
    widthMidpoint p.sigmaA p.dt before.a after.a ∧
      widthMidpoint p.sigmaB p.dt before.b after.b ↔ after = stepState p before := by
  rw [widthMidpoint_iff_rotate hA, widthMidpoint_iff_rotate hB]
  constructor
  · rintro ⟨ha, hb⟩
    cases after
    simp only [stepState, turnA, turnB, BeatState.mk.injEq]
    exact ⟨ha, hb⟩
  · rintro rfl
    exact ⟨rfl, rfl⟩

end

end DensitySigmaBeat

end LeanPool
