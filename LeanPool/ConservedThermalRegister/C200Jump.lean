/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-! # Countable Metropolis jump kernel and exact Poisson uniformization

The lattice stays unbounded. Neither a finite box nor a cutoff on jump count is used.
-/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*} [AddCommGroup X]

/-- Accepted jump weight before the rejected proposals are added to the diagonal. -/
def accept (μ : X → ℝ≥0∞) (ν : PMF X) (x y : X) : ℝ≥0∞ :=
  ν (y - x) * min 1 (μ y / μ x)

/-- The total accepted mass cannot exceed the mass of all proposals. -/
theorem accept_total_le_one (μ : X → ℝ≥0∞) (ν : PMF X) (x : X) :
    ∑' y, accept μ ν x y ≤ 1 := by
  calc
    _ ≤ ∑' y, ν (y - x) := by
      apply tsum_le_tsum
      intro y
      unfold accept
      exact (mul_le_mul_right (min_le_left 1 _) _).trans_eq (mul_one _)
    _ = 1 := ((Equiv.subRight x).tsum_eq ν).trans ν.tsum_coe

/-- One actual proposal, with Metropolis acceptance and rejection at the current state. -/
def row (μ : X → ℝ≥0∞) (ν : PMF X) (x : X) : PMF X :=
  ⟨fun y => accept μ ν x y + (1 - ∑' z, accept μ ν x z) * (PMF.pure x y), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact add_tsub_cancel_of_le (accept_total_le_one μ ν x)⟩

/-- Exact row at a different configuration. -/
theorem row_off_diag (μ : X → ℝ≥0∞) (ν : PMF X) {x y : X} (h : y ≠ x) :
    row μ ν x y = ν (y - x) * min 1 (μ y / μ x) := by
  change accept μ ν x y + _ * (PMF.pure x y) = _
  rw [PMF.pure_apply_of_ne _ _ h, mul_zero, add_zero]; rfl

/-- Multiplying the accepted probability by the origin mass gives the symmetric
edge conductance, with no positivity required for the destination mass. -/
theorem mass_accept (μ : X → ℝ≥0∞) (ν : PMF X) (x y : X) (hx : μ x ≠ 0) (hf : μ x ≠ ∞) :
    μ x * accept μ ν x y = ν (y - x) * min (μ x) (μ y) := by
  unfold accept
  rw [mul_left_comm, mul_min, mul_one]
  congr 2
  exact ENNReal.mul_div_cancel hx hf

/-- Pointwise detailed balance for the complete one-jump stochastic kernel. -/
theorem row_balance (μ : X → ℝ≥0∞) (ν : PMF X) (hν : ∀ v, ν (-v) = ν v)
    (hμ : ∀ z, μ z ≠ 0) (hf : ∀ z, μ z ≠ ∞) (x y : X) :
    μ x * row μ ν x y = μ y * row μ ν y x := by
  by_cases h : y = x
  · subst y; rfl
  · rw [row_off_diag μ ν h, row_off_diag μ ν (Ne.symm h)]
    change μ x * accept μ ν x y = μ y * accept μ ν y x
    rw [mass_accept μ ν x y (hμ x) (hf x), mass_accept μ ν y x (hμ y) (hf y), min_comm (μ y) (μ x)]
    rw [show x - y = -(y - x) by abel, hν]

section
omit [AddCommGroup X]
/-- Number of proposals is not a physical time cutoff: this is the n-step
discrete transition used as a summand of the exact continuous-time kernel. -/
def steps (K : X → PMF X) : ℕ → X → PMF X
  | 0, x => PMF.pure x
  | n + 1, x => (steps K n x).bind K

/-- Iteration concatenates stochastic kernels. -/
theorem steps_add (K : X → PMF X) (n m : ℕ) (x : X) :
    steps K (n + m) x = (steps K n x).bind (steps K m) := by
  induction m with
  | zero => simp [steps]
  | succ m ih =>
    change (steps K (n + m) x).bind K = (steps K n x).bind (fun y => (steps K m y).bind K)
    rw [ih, PMF.bind_bind]

/-- Poisson mixture at physical time t with total proposal intensity λ. -/
def heat (K : X → PMF X) (rate t : ℝ≥0) (x : X) : PMF X :=
  (ProbabilityTheory.poissonMeasure (rate * t)).toPMF.bind (fun n => steps K n x)

/-- Every finite time defines a probability row on the original lattice. -/
theorem heat_conservative (K : X → PMF X) (rate t : ℝ≥0) (x : X) :
    ∑' y, heat K rate t x y = 1 := (heat K rate t x).tsum_coe

/-- Discrete powers with the first proposal taken first, not last. -/
theorem steps_succ_left (K : X → PMF X) (n : ℕ) (x : X) :
    steps K (n + 1) x = (K x).bind (steps K n) := by
  rw [Nat.add_comm, steps_add]
  simp [steps]

/-- Two orientations of a reversible chain's n-step equilibrium path have equal mass. -/
theorem steps_balance (K : X → PMF X) (μ : X → ℝ≥0∞)
    (h : ∀ x y, μ x * K x y = μ y * K y x) (n : ℕ) (x y : X) :
    μ x * steps K n x y = μ y * steps K n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst y; rfl
    · simp [steps, PMF.pure_apply, hxy, Ne.symm hxy]
  | succ n ih =>
    rw [show steps K (n + 1) x = (steps K n x).bind K by rfl, steps_succ_left K n y]
    simp only [PMF.bind_apply, ←ENNReal.tsum_mul_left]
    apply tsum_congr; intro z
    calc
      _ = (μ x * steps K n x z) * K z y := (mul_assoc ..).symm
      _ = (μ z * K z y) * steps K n z x := by rw [ih]; ac_rfl
      _ = _ := by rw [h, mul_assoc]

/-- Poissonization preserves detailed balance on the actual countable state space. -/
theorem heat_balance (K : X → PMF X) (μ : X → ℝ≥0∞)
    (h : ∀ x y, μ x * K x y = μ y * K y x) (rate t : ℝ≥0) (x y : X) :
    μ x * heat K rate t x y = μ y * heat K rate t y x := by
  simp only [heat, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro n
  rw [mul_left_comm (μ x), steps_balance K μ h n x y, mul_left_comm (μ y)]

/-- Summing detailed balance gives Gibbs stationarity at each elapsed time. -/
theorem heat_stationary (K : X → PMF X) (μ : X → ℝ≥0∞)
    (h : ∀ x y, μ x * K x y = μ y * K y x) (rate t : ℝ≥0) (y : X) :
    ∑' x, μ x * heat K rate t x y = μ y := by
  simp_rw [heat_balance K μ h rate t _ y]
  rw [ENNReal.tsum_mul_left, heat_conservative, mul_one]
end
end C200.Physical.Jump
