/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RunsOfMultiples.Alt.Main
public import LeanPool.RunsOfMultiples.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem :
    (∃ (C : ℝ) (N : ℕ),
        ∀ (S : Finset ℕ),
          (∀ a ∈ S, 0 < a) →
            N ≤ S.card →
              (↑(∑ a ∈ S, RunsOfMultiples.kVal S a) : ℝ) ≤
                C * (↑S.card : ℝ) * Real.log (↑S.card : ℝ) *
                  Real.log (Real.log (↑S.card : ℝ))) ∧
      ∃ (c : ℝ),
        0 < c ∧
          ∃ (N : ℕ),
            ∀ (n : ℕ),
              N ≤ n →
                ∃ (S : Finset ℕ),
                  (∀ a ∈ S, 0 < a) ∧
                    S.card = n ∧
                      c * (↑n : ℝ) * Real.log (↑n : ℝ) * Real.log (Real.log (↑n : ℝ)) ≤
                        (↑(∑ a ∈ S, RunsOfMultiples.kVal S a) : ℝ) :=
  _root_.RunsOfMultiples.main_theorem

public theorem problem_main_theorem_alt :
    (∃ (C : ℝ) (N : ℕ),
        ∀ (S : Finset ℕ),
          (∀ a ∈ S, 0 < a) →
            N ≤ S.card →
              (↑(∑ a ∈ S, RunsOfMultiples.kVal S a) : ℝ) ≤
                C * (↑S.card : ℝ) * Real.log (↑S.card : ℝ) *
                  Real.log (Real.log (↑S.card : ℝ))) ∧
      ∃ (c : ℝ),
        0 < c ∧
          ∃ (N : ℕ),
            ∀ (n : ℕ),
              N ≤ n →
                ∃ (S : Finset ℕ),
                  (∀ a ∈ S, 0 < a) ∧
                    S.card = n ∧
                      c * (↑n : ℝ) * Real.log (↑n : ℝ) * Real.log (Real.log (↑n : ℝ)) ≤
                        (↑(∑ a ∈ S, RunsOfMultiples.kVal S a) : ℝ) :=
  _root_.RunsOfMultiples.main_theorem_alt
