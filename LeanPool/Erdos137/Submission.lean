/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos137.Finiteness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos137_finite :
    ∀ (k : ℕ),
      3 ≤ k →
        Erdos137.RadLB k → Set.Finite (α := ℕ) {n | 1 ≤ n ∧ Erdos137.Powerful (Erdos137.F k n)} :=
  _root_.Erdos137.erdos137_finite

public theorem problem_erdos137_eventually_not_powerful :
    ∀ (k : ℕ),
      3 ≤ k → Erdos137.RadLB k → ∃ N₀, ∀ (n : ℕ), N₀ ≤ n → ¬Erdos137.Powerful (Erdos137.F k n) :=
  _root_.Erdos137.erdos137_eventually_not_powerful
