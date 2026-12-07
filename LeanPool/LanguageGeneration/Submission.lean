/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LanguageGeneration.FiniteWitness.Simplified.Normalization
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ordinary_iff_finiteWitnesses.{u_1} :
    ∀ {α : Type u_1} [Countable α] [Infinite α] (H : GenLimit.Generic.LanguageClass α),
      GenLimit.Generic.UUS H →
        (GenLimit.Generic.GeneratableInLimit H ↔
          GenLimit.FiniteWitness.HasFiniteWitnesses H) :=
  _root_.GenLimit.FiniteWitness.Simplified.ordinary_iff_finiteWitnesses
