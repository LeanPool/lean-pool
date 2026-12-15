/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CongruenceNormalizers
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_newman_iff :
    ∀ {N : ℕ} [NeZero N] {g : Matrix.SpecialLinearGroup (Fin 2) ℝ},
      g ∈ CongruenceNormalizers.Norm0 N ↔ CongruenceNormalizers.IsNewmanForm N g :=
  _root_.CongruenceNormalizers.newman_iff

public theorem problem_newman_delta :
    ∀ {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
      {g : Matrix.SpecialLinearGroup (Fin 2) ℝ},
      g ∈ CongruenceNormalizers.NormG (CongruenceNormalizers.GammaDeltaR N Δ) →
        CongruenceNormalizers.IsNewmanFormH N (CongruenceNormalizers.hDelta N Δ) g :=
  _root_.CongruenceNormalizers.newman_delta
