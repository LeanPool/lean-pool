/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IwaniecLinearSieve.Jacobsthal
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_iwaniecBound :
    ∃ (C : ℝ),
      ∀ (S : Finset ℕ),
        (∀ p ∈ S, Nat.Prime p) →
          2 ≤ S.card →
            ∀ (x : ℤ) (m : ℕ),
              (∀ k < m, ∃ p ∈ S, (↑p : ℤ) ∣ x + (↑k : ℤ)) →
                (↑m : ℝ) ≤ C * ((↑S.card : ℝ) * Real.log (↑S.card : ℝ)) ^ 2 :=
  _root_.IwaniecLinearSieve.iwaniecBound
