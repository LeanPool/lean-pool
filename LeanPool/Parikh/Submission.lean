/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Parikh.Api
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_parikhImage_isSemilinear_of_isContextFree.{u_1} :
    ∀ {T : Type u_1} [Finite T] [DecidableEq T] (L : Language T),
      L.IsContextFree → IsSemilinearSet (Parikh.parikhImage L) :=
  _root_.Parikh.parikhImage_isSemilinear_of_isContextFree
