/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ListEdgeColoringComplete.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_listEdgeColoring_complete.{u, v} :
    ∀ {V : Type u} {Color : Type v} [Fintype V]
      (lists : (⊤ : SimpleGraph V).edgeSet → Finset Color),
      (∀ e, Fintype.card V ≤ (lists e).card) →
        ∃ coloring : (⊤ : SimpleGraph V).lineGraph.Coloring Color,
          ∀ e, coloring e ∈ lists e :=
  _root_.LeanPool.ListEdgeColoringComplete.exists_listEdgeColoring_complete
