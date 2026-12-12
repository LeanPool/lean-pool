/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos81PaperIIIContrib.SimpleGraph
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_simpleGraph_triangle_packing.{u_1} :
    ∀ {V : Type u_1} [DecidableEq V] [Fintype V],
      ∃ P,
        (∀ t ∈ P, SimpleGraph.IsNClique ⊤ 3 t) ∧
          (∀ t ∈ P,
              ∀ t' ∈ P,
                t ≠ t' →
                  Disjoint (SumZeroTriangles.triangleGraph t)
                    (SumZeroTriangles.triangleGraph t')) ∧
            ∀ (v : V), (⊤ \ SumZeroTriangles.packingGraph P).degree v ≤ 3 :=
  _root_.SumZeroTriangles.exists_simpleGraph_triangle_packing
