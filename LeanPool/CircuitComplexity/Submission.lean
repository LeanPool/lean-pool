/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CircuitComplexity.Internal.Bridge
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_shannon_lower_bound_circuit :
    ∀ (N : ℕ) [NeZero N],
      6 ≤ N →
        ∃ (f : CircuitComplexity.BitString N → Bool),
          ∀ (G : ℕ) (c : CircuitComplexity.Circuit CircuitComplexity.Basis.andOr2 N 1 G),
            G + 1 ≤ 2 ^ N / (5 * N) →
              (fun (x : CircuitComplexity.BitString N) ↦ c.eval x 0) ≠ f :=
  _root_.CircuitComplexity.shannon_lower_bound_circuit
