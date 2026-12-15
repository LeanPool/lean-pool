/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos1196.FormalConjecturesErdos1196
public import LeanPool.Erdos1196.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Chebyshev
meta import LeanPoolLinters.Challenge

/-! # Main theorems for Erdős Problem 1196 -/

challenge_pair

open scoped Asymptotics BigOperators

public theorem problem_mainTheorem :
    ∃ C : ℝ, ∃ x₀ : ℕ,
      ∀ ⦃x : ℕ⦄, x₀ ≤ x →
        ∀ {A : Set ℕ}, PrimitiveSetsAboveX.PrimitiveSet A → A ⊆ Set.Ici x →
          Summable (A.indicator (fun m : ℕ => 1 / ((m : ℝ) * Real.log (m : ℝ)))) ∧
            (∑' m : ℕ, A.indicator (fun k : ℕ => 1 / ((k : ℝ) * Real.log (k : ℝ))) m) ≤
              1 + C / Real.log (x : ℝ) :=
  _root_.PrimitiveSetsAboveX.mainTheorem

public theorem problem_erdos_1196 :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ x > (0 : ℕ), ∀ A ⊆ Set.Ici x, Erdos1196.IsPrimitive A →
        ∑' (a : A), (1 / ((a.val : ℝ).log * a)) < 1 + o x :=
  _root_.Erdos1196.erdos_1196
