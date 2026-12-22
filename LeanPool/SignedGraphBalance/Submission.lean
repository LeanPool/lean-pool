/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SignedGraphBalance.CycleBalance
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open _root_.SignedGraphBalance

public theorem problem_balanced_iff_partition :
    ∀ {V : Type} (G : SignedGraph V), G.Balanced ↔ G.HasBalancedPartition :=
  _root_.SignedGraphBalance.balancedIffPartition

public theorem problem_simple_cycle_balanced_and_self_loop_pos_iff_partition :
    ∀ {V : Type} (G : SignedGraph V),
      (SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.HasBalancedPartition :=
  _root_.SignedGraphBalance.simpleCycleBalanced_and_selfLoopPos_iff_partition

public theorem problem_balanced_partition_iff_componentwise_flip :
    ∀ {V : Type} (G : SignedGraph V) {f g : V → Bool}, IsBalancedPartition G f →
      (IsBalancedPartition G g ↔
        ∃ ε : V → Bool, (∀ u v : V, G.Reach u v → ε u = ε v) ∧
          ∀ v : V, g v = (f v ^^ ε v)) :=
  _root_.SignedGraphBalance.isBalancedPartition_iff_exists_componentwise_flip
