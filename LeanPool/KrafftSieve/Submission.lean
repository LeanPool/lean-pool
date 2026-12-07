/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KrafftSieve.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mu_min_lt_one_implies_tpc :
    Set.Infinite (α := ℕ) {n : ℕ | KrafftSieve.muMin n < 1} →
      Set.Infinite (α := ℕ) {p : ℕ | Prime p ∧ Prime (p + 2)} :=
  _root_.KrafftSieve.mu_min_lt_one_implies_tpc
