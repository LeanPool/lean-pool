/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteGraphFundamentalGroup.TopologicalComparison
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_proved_topological_fundamental_group_free_rank.{u} :
    ∀ {V : Type u} [Quiver V] [Fintype V]
      [FiniteGraphFreeGroup.FiniteQuiver V] [FiniteGraphFreeGroup.WeaklyConnected V]
      (root : V),
      Nonempty.{max 1 (u + 1)}
        (FundamentalGroup (FiniteGraphFreeGroup.graphRealization V)
            (FiniteGraphFreeGroup.graphVertex root) ≃*
          FreeGroup
            (Fin
              (FiniteGraphFreeGroup.edgeCount.{u} (V := V) + 1 -
                FiniteGraphFreeGroup.vertexCount.{u} (V := V)))) :=
  _root_.FiniteGraphFreeGroup.proved_topological_fundamental_group_free_rank
