/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.Highlights
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_brill_noether_existence_through_five :
    ∀ (G : Highlights.CFGraph.{0}),
      Highlights.graphConnected G →
        ∀ (g r d : ℤ),
          Highlights.genus G = g →
            g ≤ 5 →
              (r + 1) * (g - d + r) ≤ g →
                ∃ D, (Highlights.deg : Highlights.CFDiv G → ℤ) D = d ∧ Highlights.rankGeq G D r :=
  _root_.Highlights.brill_noether_existence_through_five
