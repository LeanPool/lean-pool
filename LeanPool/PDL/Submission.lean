/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PDL.Beth
public import LeanPool.PDL.Interpolation.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_interpolation :
    ∀ {φ ψ : PDL.Formula},
      PDL.tautology (φ.and ψ.neg).neg → ∃ (θ : PDL.Formula), PDL.Interpolant φ ψ θ :=
  _root_.PDL.interpolation

public theorem problem_beth :
    ∀ {p : ℕ} (φ : PDL.Formula), φ.impDef p → ∃ (ψ : PDL.Formula), ψ.expDef p φ :=
  _root_.PDL.beth
