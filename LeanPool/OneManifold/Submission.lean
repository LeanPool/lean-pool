/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OneManifold.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_homeomorph_circle_or_unitInterval.{u_1} :
    ∀ (M : Type u_1) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
      [T2Space M] [ChartedSpace NNReal M],
      Nonempty.{max 1 (u_1 + 1)} (M ≃ₜ Circle) ∨
        Nonempty.{max 1 (u_1 + 1)} (M ≃ₜ { x : ℝ // 0 ≤ x ∧ x ≤ 1 }) :=
  _root_.OneMfld.homeomorph_circle_or_unitInterval
