/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.Endpoints
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_containsBicycle_of_excess :
    ∀ {V : Type} (G : SimpleGraph V) [Finite V],
      Nat.card V < Nat.card G.edgeSet → BicyclicCores.ContainsBicycle G :=
  _root_.BicyclicCores.containsBicycle_of_excess

public theorem problem_allSubgraphsSparse_iff :
    ∀ {V : Type} (G : SimpleGraph V),
      BicyclicCores.AllSubgraphsSparse G ↔ ¬ BicyclicCores.ContainsBicycle G :=
  _root_.BicyclicCores.allSubgraphsSparse_iff

public theorem problem_not_containsBicycle_iff_endpoints :
    ∀ {V : Type} (G : SimpleGraph V),
      ¬ BicyclicCores.ContainsBicycle G ↔
        ∃ f : G.edgeSet → V, Function.Injective f ∧ ∀ e, f e ∈ e.val :=
  _root_.BicyclicCores.not_containsBicycle_iff_endpoints
