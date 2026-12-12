/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

-- From openai/math at 231fff3d84657fd4e36282e32c099d048bbe6b68.
-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.OAI.Computability.BinPacking.Inventory.LocalCompletionCoverage

/-!
# Construct Local State
-/

@[expose] public section

namespace OAI

noncomputable section

namespace BinPackingGap.InventoryData

/-- The local packing state furnished by the depth-preserving allocation at a vertex. -/
def constructedLocalState (G : GraphInput) {d : ℕ} (T : CompetingTrees d)
    (hd : 0 < d) (R k : ℕ) (v : G.Vertex) (selected : Bool) :
    (ofCompetingTrees G T R k).LocalState v selected where
  localEquiv := LocalResourceAllocation.localEquiv G T hd R k v selected
  anchorEquiv := Classical.choose
    (LocalCompletionCoverage.exists_anchorEquiv G T hd R k v selected)
  completion_le_deadline := Classical.choose_spec
    (LocalCompletionCoverage.exists_anchorEquiv G T hd R k v selected)

end BinPackingGap.InventoryData

end

end OAI
