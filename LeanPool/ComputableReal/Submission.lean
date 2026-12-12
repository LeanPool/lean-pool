/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ComputableReal.ComputableRSeq
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_equiv_iff :
    ∀ {x y : ComputableℝSeq}, x ≈ y ↔ x.val = y.val :=
  _root_.ComputableℝSeq.equiv_iff
