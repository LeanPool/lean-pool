/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153D1

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-! # The physical slow alternating process and Poisson series -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Matrix.Norms.Operator

namespace C153.SlowParity

open IntegerSmoothing FastSmoothing

/-- In (22), the transition out of state zero counts one, while the transition
out of state one counts zero. Every slow attempt switches the bit. -/
def displacement : Bool → ℕ → ℕ
  | _, 0 => 0
  | b, n + 1 => (if b then 0 else 1) + displacement (!b) n

theorem displacement_eq (b : Bool) (n : ℕ) :
    displacement b n = (n + (if b then 0 else 1)) / 2 := by
  induction n generalizing b with
  | zero => cases b <;> decide
  | succ n ih =>
    cases b
    · simp [displacement, ih]; omega
    · simp [displacement, ih]

/-- The expected value of a test after exactly (n) physical slow jumps
from the uniform stationary bit. -/
def testAtCount (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  (F (n / 2) + F ((n + 1) / 2)) / 2

/-- The next-state/previous-state mark matrix at one sure slow jump. -/
def slowKernel (z : ℂ) : Matrix Bool Bool ℂ :=
  fun next prev ↦ if next = !prev then
    z ^ (if prev then (0 : ℕ) else 1) else 0

/-- The slow generator with rate `a`, as printed in (22) for `a = π`. -/
def slowGenerator (a : ℝ) (z : ℂ) : Matrix Bool Bool ℂ :=
  fun next prev ↦ if prev then
    if next then -(a : ℂ) else (a : ℂ)
  else
    if next then (a : ℂ) * z else -(a : ℂ)

theorem slowGenerator_eq_attempts (a : ℝ) (z : ℂ) :
    slowGenerator a z = (a : ℂ) • (slowKernel z - 1) := by
  ext next prev
  cases next <;> cases prev <;> simp [slowGenerator, slowKernel]

theorem slow_colsum (z : ℂ) (b : Bool) (n : ℕ) :
    (∑ i : Bool, (slowKernel z ^ n) i b) = z ^ displacement b n := by
  induction n generalizing b with
  | zero => cases b <;> simp [displacement]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have ht := ih true
    have hf := ih false
    simp only [Fintype.sum_bool] at ht hf
    cases b
    · simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton]
      simpa [slowKernel, displacement, pow_succ, mul_comm, pow_add, mul_add] using
        congrArg (fun x : ℂ ↦ z * x) ht
    · simpa [slowKernel, displacement] using hf

/-- The literal slow Poisson atom mixture, including zero jumps and either
initial state. For (22), the rate argument is (πt). -/
def slowLawAtRate (r : ℝ≥0) : Mass :=
  ∑' n : ℕ, (poissonNat r n / 2) •
    (atom (displacement false n : ℤ) + atom (displacement true n : ℤ))

private theorem summable_slowLawAtRate (r : ℝ≥0) :
    Summable (fun n : ℕ ↦ (poissonNat r n / 2) •
      (atom (displacement false n : ℤ) + atom (displacement true n : ℤ))) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (poissonNat_hasSum r).summable
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (poissonNat_nonneg _ _) (by norm_num))]
  calc
    _ ≤ (poissonNat r n / 2) * (‖atom (displacement false n : ℤ)‖ +
          ‖atom (displacement true n : ℤ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (div_nonneg (poissonNat_nonneg _ _) (by norm_num))
    _ = _ := by simp only [norm_atom]; ring

/-- The printed π rate as a nonnegative scalar. -/
def slowRate : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩

/-- Actual slow endpoint law at time `t` with the printed rate `π`. -/
def slowLaw (t : ℝ≥0) : Mass :=
  slowLawAtRate (slowRate * t)

private theorem observe_slow_pow (z : ℂ) (n : ℕ) :
    observe (1 / 2) (slowKernel z ^ n) =
      (z ^ displacement false n + z ^ displacement true n) / 2 := by
  simp_rw [observe, slow_colsum]
  simp [bitWeight]
  ring

/-- The atom mixture above agrees with the observed physical slow semigroup,
for the literal rate and uniform entrance of (22). -/
theorem slowLaw_fourier_eq_physical (t : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1) :
    massFourier z hz (slowLaw t) =
      observe (1 / 2) (NormedSpace.exp (((t : ℝ) : ℂ) • slowGenerator Real.pi z)) := by
  let r : ℝ≥0 := slowRate * t
  change massFourier z hz (slowLawAtRate r) = _
  rw [slowLawAtRate, (massFourier z hz).map_tsum (summable_slowLawAtRate r)]
  simp only [map_smul, map_add, massFourier_atom, zpow_natCast, Complex.real_smul]
  have hm := (matrix_poisson_hasSum r (slowKernel z)).mapL (observeCLM (1 / 2))
  have h := hm.tsum_eq
  have hk : (((r : ℝ) : ℂ) • (slowKernel z - 1)) =
      (((t : ℝ) : ℂ) • slowGenerator Real.pi z) := by
    rw [slowGenerator_eq_attempts, smul_smul]
    congr 1
    change ((Real.pi * (t : ℝ) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, mul_comm]
  simp only [map_smul, observeCLM_apply, observe_slow_pow, smul_eq_mul, hk] at h
  convert h using 1
  apply tsum_congr
  intro n
  push_cast
  ring

end C153.SlowParity
