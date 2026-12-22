/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153ActualFastSmoothing

public import Mathlib.Analysis.Matrix.Normed

public import Mathlib.Analysis.Normed.Algebra.Exponential
/-! # Marked transition matrix for the literal reset-word law -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix.Norms.Operator NNReal

namespace C153.FastSmoothing

/-- The mark at an attempt records a genuine state change. -/
def attemptMark (prev next : Bool) : ℕ := if prev = next then 0 else 1

/-- Marked reset kernel, written with next-state rows and previous-state columns. -/
def resetMatrix (p : ℝ) (z : ℂ) : Matrix Bool Bool ℂ :=
  fun next prev ↦ (bitWeight p next : ℂ) * z ^ attemptMark prev next

/-- Recursive count starting from a supplied bit and reading every later bit. -/
def flipsFrom : (n : ℕ) → Bool → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | n + 1, prev, w => attemptMark prev (w 0) + flipsFrom n (w 0) (Fin.tail w)

private theorem flip_tail_shift (n : ℕ) (w : Fin (n + 2) → Bool) (j : ℕ) (hj : j < n) :
    flip (extendWord (n + 1) w) (j + 1) = flip (extendWord n (Fin.tail w)) j := by
  have h₁ : j < n + 1 := by omega
  have h₂ : j + 1 < n + 1 := by omega
  have h₃ : j + 1 < n + 1 + 1 := by omega
  have h₄ : j + 1 + 1 < n + 1 + 1 := by omega
  simp [flip, extendWord, h₁, h₂, h₃, h₄, Fin.tail]

/-- Recursion by removal of the first bit preserves the native path count. -/
theorem displacement_eq_flipsFrom (n : ℕ) (w : Fin (n + 1) → Bool) :
    displacement n w = flipsFrom n (w 0) (Fin.tail w) := by
  induction n with
  | zero => simp [displacement, flipsFrom]
  | succ n ih =>
    rw [displacement, Finset.sum_range_succ', flipsFrom, ← ih]
    have h : (∑ j ∈ Finset.range n, flip (extendWord (n + 1) w) (j + 1)) =
        displacement n (Fin.tail w) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact flip_tail_shift n w j (Finset.mem_range.mp hj)
    rw [h, add_comm]
    congr 1

/-- Fixed-start generating function for the next (n) actual attempts. -/
def fromPGF (n : ℕ) (prev : Bool) (p : ℝ) (z : ℂ) : ℂ :=
  ∑ w : Fin n → Bool, (independentWeight p w : ℂ) * z ^ flipsFrom n prev w

private theorem fromPGF_succ (n : ℕ) (prev : Bool) (p : ℝ) (z : ℂ) :
    fromPGF (n + 1) prev p z =
      ∑ b : Bool, resetMatrix p z b prev * fromPGF n b p z := by
  unfold fromPGF
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (independentWeight p (Fin.cons b w) : ℂ) *
    z ^ flipsFrom (n + 1) prev (Fin.cons b w) = _
  simp [independentWeight, Fin.prod_univ_succ, flipsFrom, resetMatrix, pow_add]
  ring

/-- Exact observation of the (n)th power of the marked reset matrix, with no
assumption about distinct eigenvalues or matrix diagonalization. -/
theorem fromPGF_eq_resetMatrix_pow (n : ℕ) (prev : Bool) (p : ℝ) (z : ℂ) :
    fromPGF n prev p z = ∑ i : Bool, (resetMatrix p z ^ n) i prev := by
  induction n generalizing prev with
  | zero =>
    have h : (∑ w : Fin 0 → Bool, (independentWeight p w : ℂ) * z ^ flipsFrom 0 prev w) = 1 := by
      simp [flipsFrom, independentWeight]
    simpa [fromPGF, Matrix.one_apply, eq_comm] using h
  | succ n ih =>
    rw [fromPGF_succ, pow_succ]
    simp_rw [ih, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Generating function with the manuscript's stationary Bernoulli preparation. -/
def countPGF (n : ℕ) (p : ℝ) (z : ℂ) : ℂ :=
  ∑ w : Fin (n + 1) → Bool,
    (independentWeight p w : ℂ) * z ^ displacement n w

/-- The marked evolution observes the correct entrance distribution. -/
def observe (p : ℝ) (A : Matrix Bool Bool ℂ) : ℂ :=
  ∑ j : Bool, (bitWeight p j : ℂ) * ∑ i : Bool, A i j

theorem countPGF_eq_matrix_pow (n : ℕ) (p : ℝ) (z : ℂ) :
    countPGF n p z = observe p (resetMatrix p z ^ n) := by
  unfold countPGF observe
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← fromPGF_eq_resetMatrix_pow, fromPGF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (independentWeight p (Fin.cons b w) : ℂ) *
    z ^ displacement n (Fin.cons b w) = _
  rw [displacement_eq_flipsFrom]
  simp [independentWeight, Fin.prod_univ_succ, Complex.ofReal_mul, mul_assoc]

/-- The explicit fast marked generator from (22), with arbitrary positive
rates (h,M) in place of (s,s^3). -/
def fastGenerator (h M : ℝ) (z : ℂ) : Matrix Bool Bool ℂ :=
  fun j i ↦
    if i then
      if j then -(M : ℂ) else (M : ℂ) * z
    else
      if j then (h : ℂ) * z else -(h : ℂ)

theorem fastGenerator_eq_attempts {h M : ℝ} (ha : h + M ≠ 0) (z : ℂ) :
    fastGenerator h M z = ((h + M : ℝ) : ℂ) •
      (resetMatrix (h / (h + M)) z - 1) := by
  have hc : (↑h + ↑M : ℂ) ≠ 0 := by exact_mod_cast ha
  ext j i
  cases j <;> cases i <;>
    simp [fastGenerator, resetMatrix, bitWeight, attemptMark] <;>
    field_simp <;> ring

end C153.FastSmoothing
