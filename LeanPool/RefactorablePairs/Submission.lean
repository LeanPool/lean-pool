/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RefactorablePairs.Main
public import LeanPool.RefactorablePairs.SquarefreeSieve
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_infinitely_many_consecutive_refactorable_pairs :
    Set.Infinite (α := ℕ) {n : ℕ | n.IsRefactorable ∧ (n + 1).IsRefactorable} :=
  _root_.RefactorableNumber.infinitely_many_consecutive_refactorable_pairs

public theorem problem_exists_consecutive_refactorable_gt :
    ∀ (r : ℕ), ∃ (n : ℕ), r < n ∧ n.IsRefactorable ∧ (n + 1).IsRefactorable :=
  _root_.RefactorableNumber.exists_consecutive_refactorable_gt

public theorem problem_exists_simultaneous_squarefree :
    ∀ (a₀ b₀ a₁ b₁ a₂ b₂ T Q : ℕ),
      1 ≤ T →
        24 * Q ≤ T →
          (∀ t ∈ Finset.Icc 1 T, a₀ + b₀ * t < Q ^ 2) →
            (∀ t ∈ Finset.Icc 1 T, a₁ + b₁ * t < Q ^ 2) →
              (∀ t ∈ Finset.Icc 1 T, a₂ + b₂ * t < Q ^ 2) →
                (∀ t ∈ Finset.Icc 1 T, ¬2 ∣ a₀ + b₀ * t) →
                  (∀ t ∈ Finset.Icc 1 T, ¬2 ∣ a₁ + b₁ * t) →
                    (∀ t ∈ Finset.Icc 1 T, ¬2 ∣ a₂ + b₂ * t) →
                      (∀ t ∈ Finset.Icc 1 T, ¬3 ∣ a₀ + b₀ * t) →
                        (∀ t ∈ Finset.Icc 1 T, ¬3 ∣ a₁ + b₁ * t) →
                          (∀ t ∈ Finset.Icc 1 T, ¬3 ∣ a₂ + b₂ * t) →
                            (∀ (q : ℕ), Nat.Prime q → 5 ≤ q → b₀.Coprime q) →
                              (∀ (q : ℕ), Nat.Prime q → 5 ≤ q → b₁.Coprime q) →
                                (∀ (q : ℕ), Nat.Prime q → 5 ≤ q → b₂.Coprime q) →
                                  ∃ t ∈ Finset.Icc 1 T,
                                    Squarefree (a₀ + b₀ * t) ∧
                                      Squarefree (a₁ + b₁ * t) ∧ Squarefree (a₂ + b₂ * t) :=
  _root_.RefactorablePairs.exists_simultaneous_squarefree
