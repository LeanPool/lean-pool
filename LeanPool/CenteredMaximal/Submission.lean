/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CenteredMaximal
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ofReal_phi_le_weakTypeConstant_two :
    ENNReal.ofReal LeanPool.CenteredMaximal.phi ≤ LeanPool.CenteredMaximal.weakTypeConstant 2 :=
  _root_.LeanPool.CenteredMaximal.ofReal_phi_le_weakTypeConstant_two
