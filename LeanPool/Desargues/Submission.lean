/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Desargues.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_cen_proj_bij.{u_1} :
    ∀ {G : Type u_1} {ell : G → G → G → Prop} [_PG : Basic.ProjectiveGeometry G ell]
      [DecidableEq G] (a b c : G) (z : (↑(Basic.star ell a b) : Type u_1))
      [_CPQ : Basic.CentralProjectionQuadruple (ell := ell) a b c z],
      Function.Bijective (Basic.φ (ell := ell) a b c z) :=
  _root_.Basic.cen_proj_bij
