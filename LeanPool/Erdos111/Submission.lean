/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos111
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_countably_colorable_of_linear.{u} :
    ∀ {V : Type u} (G : SimpleGraph V) (C : ℝ),
      (∀ (H : G.Subgraph),
          H.verts.Finite → (↑(Erdos111.bipartizationNumber H) : ℝ) ≤ C * (↑H.verts.ncard : ℝ)) →
        Nonempty.{max (u + 1) 1} (G.Coloring ℕ) :=
  _root_.Erdos111.countably_colorable_of_linear
