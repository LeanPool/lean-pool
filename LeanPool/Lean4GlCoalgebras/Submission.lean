/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Lean4GlCoalgebras.Interpolation.Interpolation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_interpolation :
    ∀ (φ ψ : Lean4GlCoalgebras.Formula),
      ⊨(~φ v ψ) → ∃ (χ : Lean4GlCoalgebras.Formula), Lean4GlCoalgebras.isInterpolant φ ψ χ :=
  _root_.Lean4GlCoalgebras.interpolation
