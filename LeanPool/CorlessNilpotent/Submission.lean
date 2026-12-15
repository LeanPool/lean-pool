/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CorlessNilpotent.Vectors
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_corless_conjecture :
    ∀ {u : List ℂ},
      (∀ x ∈ u, x = 1 ∨ x = Complex.I) →
        (IsNilpotent (R := Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) ℂ)
            (Corless.T (u.length + 1) fun i ↦ u.getD i 1) ↔
          ∃ k, Corless.CorlessVec k u) :=
  _root_.Corless.corless_conjecture

public theorem problem_card_nilpotent :
    ∀ (k : ℕ),
      Set.ncard (α := List ℂ)
          {u |
            u.length = 2 ^ (k + 1) - 2 ∧
              (∀ x ∈ u, x = 1 ∨ x = Complex.I) ∧
                IsNilpotent (R := Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) ℂ)
                  (Corless.T (u.length + 1) fun i ↦ u.getD i 1)} =
        2 ^ k :=
  _root_.Corless.card_nilpotent
