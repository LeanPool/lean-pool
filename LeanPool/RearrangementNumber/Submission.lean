/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RearrangementNumber.NonMRR.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nonM_le_rr :
    NonMRR.nonM ≤ NonMRR.rr :=
  _root_.NonMRR.nonM_le_rr
