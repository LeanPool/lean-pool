/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.StallingsFolding.Recognizer
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_folded_recognizer_exists :
    ∀ (S : List (List (Fin 2 × Bool))), Stallings.completeStatement S :=
  _root_.Stallings.folded_recognizer_exists
