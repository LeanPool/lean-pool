/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GraphMinor
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_graph_minor_theorem.{u_1, u_2} :
    ∀ {α : Type u_1} {β : Type u_2} (G : ℕ → Graph α β),
      (∀ (n : ℕ), (G n).vertexSet.Finite) →
        (∀ (n : ℕ), (G n).edgeSet.Finite) →
          ∃ (i : ℕ) (j : ℕ), i < j ∧ GraphMinor.IsIsoMinor (G i) (G j) :=
  _root_.GraphMinor.graph_minor_theorem
