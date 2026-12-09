/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SmallUndecidableGroups
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_small_undecidable_presentations :
    (∃ (P : Undecidability.FP 3 9), ¬ComputablePred P.wordProblem) ∧
      (∃ (A : ℕ → Undecidability.FP 4 11), Undecidability.FP.IsAdianRabinFamily A) ∧
        ∃ (A : ℕ → Undecidability.FP 2 10), Undecidability.FP.IsAdianRabinFamily A :=
  _root_.Undecidability.exists_small_undecidable_presentations
