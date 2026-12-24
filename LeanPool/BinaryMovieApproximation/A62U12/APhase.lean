/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite phase-clock Doob transform, including any number of virtual steps. -/

@[expose] public section
noncomputable section
namespace A62U12
open scoped BigOperators
variable {X : Type*} [Fintype X]

/-- Action of the finite kernel `P` on an observable, evaluated at the initial state `x`. -/
def act (P : X → X → ℝ) (v : X → ℝ) (x : X) : ℝ := ∑ y, P x y * v y
/-- Iterate the kernel action `n` times; at zero steps the observable is unchanged. -/
def step (P : X → X → ℝ) : ℕ → (X → ℝ) → X → ℝ
  | 0, v => v
  | n+1, v => act P (step P n v)

/-- Doob tilt of a transition weight by the potential ratio `h y / h x`. -/
def tilt (P : X → X → ℝ) (h : X → ℝ) (x y : X) := P x y * h y / h x

theorem tilt_step (P : X → X → ℝ) (h v : X → ℝ) (hp : ∀ i, h i ≠ 0)
    (n : ℕ) (x : X) :
    step (tilt P h) n (fun i => v i / h i) x = step P n v x / h x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [step, act, tilt, ih, Finset.sum_div]
    apply Finset.sum_congr rfl; intro y _
    field_simp [hp]

/-- A killed clock: transformed exit and continuation sum to one provided the
original potential solves the killed harmonic equation. -/
theorem tilted_exit_balance (P : X → X → ℝ) (h B : X → ℝ) (x : X)
    (hp : h x ≠ 0) (hh : act P h x + B x = h x) :
    (∑ y, tilt P h x y) + B x / h x = 1 := by
  simp only [tilt, ← Finset.sum_div, ← add_div]
  exact (div_eq_one_iff_eq hp).mpr hh

theorem tilted_joint_weight (P : X → X → ℝ) (h B α : X → ℝ) (p : ℝ)
    (hp : p ≠ 0) (hh : ∀ x, h x ≠ 0) (n : ℕ) :
    p * (∑ x, (α x * h x / p) * step (tilt P h) n (fun y => B y / h y) x) =
    ∑ x, α x * step P n B x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [tilt_step _ _ _ hh]; field_simp [hh, hp]
end A62U12
