/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RootSystem.BCn
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isReflective_iff_isClassicalRoot :
    ∀ {n : ℕ} (x : BCn.Space n), (BCn.dotProduct n).IsReflective x ↔ BCn.IsClassicalRoot x :=
  _root_.BCn.isReflective_iff_isClassicalRoot
