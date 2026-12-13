/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.DiscreteCombesThomas
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sum_sq_exp_mul_le :
    ∀ {V : Type u_1} [Fintype V] {a : V → V → ℝ}, (∀ x y, 0 ≤ a x y) → (∀ x y, a x y = a y x) →
      ∀ {Λ : ℝ}, (∀ x, ∑ y, a x y ≤ Λ) → ∀ {k : V → ℝ}, (∀ x, 0 ≤ k x) →
      ∀ {ψ : V → ℝ}, (∀ x y, a x y ≠ 0 → |ψ x - ψ y| ≤ 1) →
      ∀ {m μ : ℝ}, 0 < m → 0 ≤ μ → Λ * (Real.cosh μ - 1) ≤ m / 2 →
      ∀ {u f : V → ℝ}, (∀ x, m * u x + k x * u x + ∑ y, a x y * (u x - u y) = f x) →
        ∑ x, (Real.exp (μ * ψ x) * u x) ^ 2 ≤
          (2 / m) ^ 2 * ∑ x, (Real.exp (μ * ψ x) * f x) ^ 2 :=
  _root_.LeanPool.DiscreteCombesThomas.sum_sq_exp_mul_le

public theorem problem_abs_le_of_combesThomas :
    ∀ {V : Type u_1} [Fintype V] {a : V → V → ℝ}, (∀ x y, 0 ≤ a x y) → (∀ x y, a x y = a y x) →
      ∀ {Λ : ℝ}, (∀ x, ∑ y, a x y ≤ Λ) → ∀ {k : V → ℝ}, (∀ x, 0 ≤ k x) →
      ∀ {ψ : V → ℝ}, (∀ x y, a x y ≠ 0 → |ψ x - ψ y| ≤ 1) →
      ∀ {m μ : ℝ}, 0 < m → 0 ≤ μ → Λ * (Real.cosh μ - 1) ≤ m / 2 →
      ∀ {u f : V → ℝ}, (∀ x, m * u x + k x * u x + ∑ y, a x y * (u x - u y) = f x) →
      ∀ (x : V), |u x| ≤
        2 / m * Real.exp (-(μ * ψ x)) * √(∑ y, (Real.exp (μ * ψ y) * f y) ^ 2) :=
  _root_.LeanPool.DiscreteCombesThomas.abs_le_of_combesThomas

public theorem problem_combesThomasRate_admissible :
    ∀ {m Λ : ℝ}, 0 ≤ m → 0 < Λ →
      Λ * (Real.cosh (LeanPool.DiscreteCombesThomas.combesThomasRate m Λ) - 1) ≤ m / 2 :=
  _root_.LeanPool.DiscreteCombesThomas.combesThomasRate_admissible
