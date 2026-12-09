/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Chudnovsky.Chudnovsky
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_chudnovskySum_eq_pi_inv :
    chudnovskySum = Real.pi⁻¹ :=
  _root_.Chudnovsky.chudnovskySum_eq_pi_inv
