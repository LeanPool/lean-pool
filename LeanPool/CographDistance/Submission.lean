/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CographDistance.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_family_theorem :
    ∀ (m : ℕ),
      1 ≤ m →
        (CographDist.fam m).Connected ∧
          ¬(SimpleGraph.pathGraph 4).IsIndContained (CographDist.fam m) ∧
            ∃ (l : ℝ),
              -2 - 1 / (2 * (↑m : ℝ)) < l ∧
                l < -2 ∧ CographDist.IsDistEigenvalue (CographDist.fam m) l :=
  _root_.CographDist.family_theorem

public theorem problem_openProblemI_negative :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ (V : Type) (_x : Fintype V) (G : SimpleGraph V),
          G.Connected ∧
            ¬(SimpleGraph.pathGraph 4).IsIndContained G ∧
              ∃ (μ : ℝ), -2 - ε < μ ∧ μ < -2 ∧ CographDist.IsDistEigenvalue G μ :=
  _root_.CographDist.openProblemI_negative
