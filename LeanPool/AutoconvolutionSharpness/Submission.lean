/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AutoconvolutionSharpness.Sharpness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sharpness :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ d p,
          (∀ (j : Fin (d + 1)), 0 ≤ p j) ∧
            (∃ j, 0 < p j) ∧ 1 - ε < Autoconvolutions.ratio (Autoconvolutions.step d p) :=
  _root_.Autoconvolutions.sharpness
