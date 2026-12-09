/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Main

/-!
# Layer 3, strong form (no degree bound)

`PCRThreeEdgeConnectedStrongStatement` of `Statement.lean`: connected, 3-edge-connected,
edge expansion `h`, odd charge, and arbitrary maximum degree. From layer 2
(`pcr_main_assembled`) and `card_le_three_cycleRank` (`K = 3`), through
`threeEdgeStrong_of_main` (`ThreeEdge.lean`).
-/

@[expose] public section

namespace TseitinPCRSpace

theorem pcr_three_edge_connected_strong_assembled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Type*) [Field F] [DecidableEq F] :
    PCRThreeEdgeConnectedStrongStatement G F :=
  threeEdgeStrong_of_main G F (pcr_main_assembled G F)

end TseitinPCRSpace
