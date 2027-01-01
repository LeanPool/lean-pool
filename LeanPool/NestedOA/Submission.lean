/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NestedOA.P044
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem_explicit :
    ∀ s : ℕ, Odd s → 5 ≤ s → s ≤ 73 →
      (∃ D : P044B.Scheme s, P044B.IsD3 D ∧
        P044B.IndexOneOA (P044B.develop D) ∧
        P044B.ContainsBinary (P044B.develop D) ∧
        Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3) ∧ P044B.RunBound s :=
  _root_.P044B.main_theorem

public theorem problem_main_theorem :
    ∀ s : ℕ, Odd s → 5 ≤ s →
      (∃ D : P044.Scheme s, P044.IsD3 D ∧ P044.IndexOneOA (P044.develop D) ∧
        P044.ContainsBinary (P044.develop D) ∧
        Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3) ∧ P044.RunBound s :=
  _root_.P044.main_theorem
