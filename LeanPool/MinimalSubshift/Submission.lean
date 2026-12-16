/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MinimalSubshift.Construction
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_non_finitely_generated_minimal_subshift :
    MinimalSubshift.ExistsNonFGMinimalSFT :=
  _root_.MinimalSubshift.exists_non_finitely_generated_minimal_subshift

public theorem problem_closure_SV_eq_top :
    Subgroup.closure MinimalSubshift.thompsonGeneratorSet = ⊤ :=
  _root_.MinimalSubshift.closure_SV_eq_top

public theorem problem_normalClosure_c3_eq_top :
    Subgroup.normalClosure ({MinimalSubshift.c₃} : Set ↥MinimalSubshift.V) = ⊤ :=
  _root_.MinimalSubshift.normalClosure_c3_eq_top
