/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos132ThreeChain.Statement
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nonDiameterSqDists_ne_chain :
    ∀ {X : Finset Erdos132ThreeChain.Point} {D a : ℝ} {n h : ℕ},
      13 ≤ n →
        0 < a →
          X.card = n →
            Erdos132ThreeChain.IsSqDiameter X D →
              Erdos132ThreeChain.nonDiameterSqDists X D ≠ Erdos132ThreeChain.chain a h :=
  _root_.Erdos132ThreeChain.nonDiameterSqDists_ne_chain
