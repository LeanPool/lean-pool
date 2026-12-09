/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite pushforwards of finite laws

A deterministic map sends a finite law to the law obtained by summing its masses over each fiber.
This is the finite-law pushforward used in Kamae (1973), Lemma 5.1.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- The mass of a finite law after a deterministic map, as used in Kamae (1973), Lemma 5.1. -/
noncomputable def finitePushforward
    {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then p a else 0

/-- A deterministic pushforward of a nonnegative finite law is nonnegative;
Kamae (1973), Lemma 5.1. -/
theorem finitePushforward_nonneg
    {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (b : B) :
    0 ≤ finitePushforward f p b := by
  classical
  unfold finitePushforward
  apply Finset.sum_nonneg
  intro a _
  by_cases h : f a = b <;> simp [h, hp a]

/-- A deterministic pushforward preserves the total mass of a finite law;
Kamae (1973), Lemma 5.1. -/
theorem finitePushforward_sum
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) :
    (∑ b, finitePushforward f p b) = ∑ a, p a := by
  classical
  unfold finitePushforward
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp


end

end Agafonov.Kamae1973
