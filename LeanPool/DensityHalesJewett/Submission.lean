/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DensityHalesJewett.DensityHalesJewett.Main
public import LeanPool.DensityHalesJewett.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_of_density_atTop.{u_1} :
    ∀ (α : Type u_1) [Fintype α] (δ : ℝ),
      0 < δ →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (A : Finset (Fin n → α)),
            δ * HPow.hPow (α := ℝ) (↑(Fintype.card α) : ℝ) n ≤ (↑A.card : ℝ) →
              ∃ (l : Combinatorics.Line α (Fin n)), ∀ (x : α), (↑l : α → Fin n → α) x ∈ A :=
  _root_.Combinatorics.Line.exists_of_density_atTop

public theorem problem_exists_of_density.{u_1} :
    ∀ {α : Type u_1} [Fintype α] {δ : ℝ},
      0 < δ →
        ∀ {n : ℕ},
          ack (4 * Fintype.card α) (Fintype.card α + ⌈1 / δ⌉₊) ≤ n →
            ∀ (A : Finset (Fin n → α)),
              δ * HPow.hPow (α := ℝ) (↑(Fintype.card α) : ℝ) n ≤ (↑A.card : ℝ) →
                ∃ (l : Combinatorics.Line α (Fin n)), ∀ (x : α), (↑l : α → Fin n → α) x ∈ A :=
  _root_.Combinatorics.Line.exists_of_density

public theorem problem_exists_of_density_nat :
    ∀ {k : ℕ},
      3 ≤ k →
        ∀ {δ : ℝ},
          0 < δ →
            ∀ {n : ℕ},
              ack (4 * k + 1) (k + ⌈1 / δ⌉₊) ≤ n →
                ∀ A ⊆ Finset.range n,
                  δ * (↑n : ℝ) ≤ (↑A.card : ℝ) →
                    ∃ (P : Combinatorics.ArithmeticProgression ℕ k), P.IsSubset A :=
  _root_.Combinatorics.ArithmeticProgression.exists_of_density_nat
