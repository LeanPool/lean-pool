/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SetTheory.KunenInconsistency
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kunen_inconsistency_V :
    ∀ (j : 𝓛ZF.ElementaryEmbedding SetTheory.V SetTheory.V),
      j = FirstOrder.Language.ElementaryEmbedding.refl 𝓛ZF SetTheory.V :=
  _root_.SetTheory.kunen_inconsistency_V
