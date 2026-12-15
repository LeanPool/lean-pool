/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MaxFlowMinCut
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_maxflow_eq_mincut.{u_1} :
    ∀ {N : Type u_1} [Fintype N] [DecidableEq N]
      (Net : Contrib.MaxFlowMinCut.Network N),
      ∃ (F : Contrib.MaxFlowMinCut.Flow Net) (C : Contrib.MaxFlowMinCut.Cut Net),
        F.value = C.capacity :=
  _root_.Contrib.MaxFlowMinCut.maxflow_eq_mincut
