/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Poisson moments for the C153 prepared clock
The measure is Mathlib's Poisson distribution. Falling factorial sums give its
centered moments directly from its mass function.
-/

@[expose] public section

open scoped NNReal Nat ProbabilityTheory
open ProbabilityTheory

namespace C153.PoissonRounding

/-- The mass at a natural-number count of a Poisson law. -/
noncomputable def mass (r : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ)

theorem mass_nonneg (r : ℝ≥0) (k : ℕ) : 0 ≤ mass r k := by
  unfold mass
  positivity

/-- The mass used here is the exact Poisson singleton mass. -/
theorem mass_eq_measure (r : ℝ≥0) (k : ℕ) : mass r k = (Po(r)).real {k} :=
  (poissonMeasure_real_singleton r k).symm

private theorem mass_mul_falling_shift (r : ℝ≥0) (j k : ℕ) :
    mass r (k + j) * ((k + j).descFactorial j : ℝ) = (r : ℝ) ^ j * mass r k := by
  have hNat := Nat.factorial_mul_descFactorial (n := k+j) (k := j) (by omega)
  rw [Nat.add_sub_cancel] at hNat
  have hReal : (k ! : ℝ) * ((k+j).descFactorial j : ℝ) = ((k+j)! : ℝ) := by
    exact_mod_cast hNat
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hkj : ((k+j)! : ℝ) ≠ 0 := by positivity
  unfold mass
  rw [pow_add]
  field_simp
  rw [← hReal]
  ring

/-- The (j)-th falling factorial moment of a Poisson law equals its rate to power (j). -/
theorem hasSum_falling (r : ℝ≥0) (j : ℕ) :
    HasSum (fun k : ℕ ↦ mass r k * (k.descFactorial j : ℝ)) ((r : ℝ) ^ j) := by
  have hShift : HasSum (fun k : ℕ ↦ mass r (k+j) * ((k+j).descFactorial j : ℝ))
      ((r : ℝ) ^ j) := by
    simp_rw [mass_mul_falling_shift]
    simpa only [mass, mul_one] using (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ j)
  have hPrefix : ∑ k ∈ Finset.range j, mass r k * (k.descFactorial j : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
  simpa only [hPrefix, zero_add] using
    HasSum.sum_range_add (f := fun k ↦ mass r k * (k.descFactorial j : ℝ)) hShift

private theorem cast_falling_succ (k j : ℕ) :
    (k.descFactorial (j+1) : ℝ) = ((k : ℝ) - j) * (k.descFactorial j : ℝ) := by
  by_cases h : j ≤ k
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
  · have h' : k < j := by omega
    rw [Nat.descFactorial_of_lt h', Nat.descFactorial_of_lt (lt_trans h' (Nat.lt_succ_self _))]
    simp

private theorem cast_falling_one (k : ℕ) : (k.descFactorial 1 : ℝ) = k := by
  simp

/-- The centered second moment of the Poisson law is the rate. -/
theorem hasSum_centered_sq (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ mass r k * ((k : ℝ) - r)^2) (r : ℝ) := by
  have h := ((hasSum_falling r 2).add ((hasSum_falling r 1).mul_left (1 - 2 * (r : ℝ)))).add
    ((hasSum_falling r 0).mul_left ((r : ℝ)^2))
  convert h using 1
  · funext k
    rw [cast_falling_succ k 1, cast_falling_one]
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one]
    ring
  · ring

/-- The centered fourth moment of the Poisson law is (3r^2+r). -/
theorem hasSum_centered_fourth (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ mass r k * ((k : ℝ) - r)^4) (3 * (r : ℝ)^2 + r) := by
  let x := (r : ℝ)
  have h := ((((hasSum_falling r 4).add
    ((hasSum_falling r 3).mul_left (6 - 4*x))).add
    ((hasSum_falling r 2).mul_left (7 - 12*x + 6*x^2))).add
    ((hasSum_falling r 1).mul_left (1 - 4*x + 6*x^2 - 4*x^3))).add
    ((hasSum_falling r 0).mul_left (x^4))
  convert h using 1
  · funext k
    simp only [cast_falling_succ k 3, cast_falling_succ k 2, cast_falling_succ k 1,
      cast_falling_one, Nat.descFactorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one, x]
    ring
  · dsimp [x]
    ring

end C153.PoissonRounding
