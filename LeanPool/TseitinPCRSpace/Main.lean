/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.LemmaB
public import LeanPool.TseitinPCRSpace.Reduction
public import LeanPool.TseitinPCRSpace.ThreeEdge

/-!
# Assembly of the three layers

The statements `SemanticMainStatement` (layer 1), `PCRMainStatement` (layer 2) and
`PCRThreeEdgeConnectedStatement` (layer 3) of `Statement.lean`, proved from the layers:
`LemmaB.lean` (compression lemma and invariant), `Reduction.lean` (PCR to semantic
refutations) and `ThreeEdge.lean` (`|B| ≤ 3 r(B)` for 3-edge-connected graphs).
-/

@[expose] public section

namespace TseitinPCRSpace

theorem semantic_main_assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SemanticMainStatement G :=
  semantic_main_proof G

theorem pcr_main_assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRMainStatement G F :=
  pcr_main_of_semantic G F (semantic_main_proof G)

theorem pcr_three_edge_connected_assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRThreeEdgeConnectedStatement G F :=
  threeEdge_of_main G F (pcr_main_assembled G F)

end TseitinPCRSpace
