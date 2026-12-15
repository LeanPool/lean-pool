/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos548.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos_548 :
    ∀ (n k : ℕ),
      k + 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)),
          ((↑k : ℚ) - 1) / 2 * (↑n : ℚ) + 1 ≤ (↑G.edgeSet.ncard : ℚ) →
            ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.IsContained G :=
  _root_.Erdos548.erdos_548
