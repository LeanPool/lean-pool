/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200Jump
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Jump Semigroup -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory
namespace C200.Physical.Jump
variable {X : Type*}

/-- Mix a family of probability rows by a Poisson count. -/
def mix (a : ℝ≥0) (F : ℕ → PMF X) := (poissonMeasure a).toPMF.bind F

/-- Integration formula identifying the PMF clock with the standard Poisson measure. -/
theorem mix_apply (a : ℝ≥0) (F : ℕ → PMF X) (x : X) :
    mix a F x = ∫⁻ n, F n x ∂(poissonMeasure a) := by
  simp only [mix, PMF.bind_apply, Measure.toPMF_apply, lintegral_countable', mul_comm]

/-- Mixing independent clocks adds the rate, including all unbounded jump counts. -/
theorem mix_add (a b : ℝ≥0) (F : ℕ → PMF X) :
    mix (a + b) F = mix a (fun n => mix b (fun m => F (n + m))) := by
  apply PMF.ext; intro x
  simp_rw [mix_apply]
  rw [←poissonMeasure_conv_poissonMeasure, Measure.lintegral_conv (.of_discrete (f := fun n => F n
    x))]

/-- Zero elapsed time leaves every configuration exactly at its starting atom. -/
theorem heat_zero (K : X → PMF X) (rate : ℝ≥0) (x : X) :
    heat K rate 0 x = PMF.pure x := by
  have h0 : (poissonMeasure 0).toPMF = PMF.pure 0 := by
    apply PMF.ext; intro n
    cases n <;> simp [Measure.toPMF_apply, poissonMeasure_singleton, PMF.pure_apply]
  simp [heat, h0, steps]

/-- Chapman–Kolmogorov for the conservative Poisson jump kernel: no exploding
clock, boundary kill, or normalization adjustment is needed on the infinite lattice. -/
theorem heat_add (K : X → PMF X) (rate s t : ℝ≥0) (x : X) :
    heat K rate (s + t) x = (heat K rate s x).bind (heat K rate t) := by
  change mix (rate * (s + t)) (fun n => steps K n x) = _
  rw [mul_add, mix_add]
  unfold mix heat
  rw [PMF.bind_bind]
  congr 1; funext n
  simp only [steps_add]
  exact PMF.bind_comm _ _ _
end C200.Physical.Jump
