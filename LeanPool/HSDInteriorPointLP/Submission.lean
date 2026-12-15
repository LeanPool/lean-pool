/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HSDInteriorPointLP.FixedYTMTheory
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_YTM_fixed_local_theory_from_paper :
    ∀ (n : ℕ), HSDInteriorPointLP.YTMFixedLocalTheory n :=
  _root_.HSDInteriorPointLP.YTM_fixed_local_theory_from_paper
