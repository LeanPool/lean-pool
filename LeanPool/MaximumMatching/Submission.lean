/-
Copyright (c) 2026 Ziyang Jin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyang Jin
-/

module

public import LeanPool.MaximumMatching.BlockingPhase
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MaximumMatching

public theorem problem_blockingPhase_shortestBlocking :
    ∀ {n : Nat} {G : Graph (Fin n)} [DecidableRel G.Adj],
      PhaseDriver.ShortestBlocking (Search.blockingPhase (G := G)) :=
  _root_.MaximumMatching.Search.blockingPhase_shortestBlocking

public theorem problem_maximumMatching_isMaximum :
    ∀ {n : Nat} (G : Graph (Fin n)) [DecidableRel G.Adj],
      (Search.maximumMatching G).IsMaximum :=
  _root_.MaximumMatching.Search.maximumMatching_isMaximum
