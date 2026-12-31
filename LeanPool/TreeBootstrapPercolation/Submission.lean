/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TreeBootstrapPercolation.Result
meta import LeanPoolLinters.Challenge

/-! # Quadratic running times for tree bootstrap percolation -/

challenge_pair

open FMS2311C83

public theorem quadratic_tree_bootstrap :
    ∀ {m k : ℕ}, 3 ≤ m → 3 ≤ k → Nat.Coprime m k →
      ∃ T : SimpleGraph (Fin (60 * m + 336 * k)), T.IsTree ∧
        ∀ n : ℕ, 60 * m + 336 * k ≤ n →
          (∃ G : SimpleGraph (Fin n), runningTime T G = (m * k) / 2) ∧
          (m * k) / 2 ≤ maxRuntime T n :=
  FMS2311C83.quadratic_tree_bootstrap

public theorem not_treeBootstrapConjecture : ¬ TreeBootstrapConjecture :=
  FMS2311C83.not_treeBootstrapConjecture
