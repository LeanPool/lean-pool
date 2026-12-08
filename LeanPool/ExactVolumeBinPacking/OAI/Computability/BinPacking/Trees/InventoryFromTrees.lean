/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

-- From openai/math at 231fff3d84657fd4e36282e32c099d048bbe6b68.
-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.OAI.Computability.BinPacking.Inventory.InventoryScores
public import LeanPool.ExactVolumeBinPacking.OAI.Computability.BinPacking.Trees.TreeColorCounts

/-!
# Inventory From Trees
-/

@[expose] public section

namespace OAI

namespace BinPackingGap.InventoryData

/-- Constructs an inventory from a graph, a pair of competing trees, and the row and replication
counts. -/
def ofCompetingTrees (G : GraphInput) {d : ℕ} (T : CompetingTrees d) (R k : ℕ) :
    InventoryData where
  graph := G
  plus := T.plus
  minus := T.minus
  d := d
  R := R
  L := T.height
  quota := T.quota
  k := k

@[simp] theorem ofCompetingTrees_P (G : GraphInput) {d : ℕ}
    (T : CompetingTrees d) (R k : ℕ) :
    (ofCompetingTrees G T R k).P = T.quotaTotal := rfl

theorem ofCompetingTrees_plus_height (G : GraphInput) {d : ℕ}
    (T : CompetingTrees d) (R k : ℕ) :
    (ofCompetingTrees G T R k).plus.height = (ofCompetingTrees G T R k).L :=
  T.plus_height

theorem ofCompetingTrees_minus_height (G : GraphInput) {d : ℕ}
    (T : CompetingTrees d) (R k : ℕ) :
    (ofCompetingTrees G T R k).minus.height = (ofCompetingTrees G T R k).L :=
  T.minus_height

theorem ofCompetingTrees_height_pos (G : GraphInput) {d : ℕ}
    (T : CompetingTrees d) (R k : ℕ) : 0 < (ofCompetingTrees G T R k).L :=
  T.height_pos

end BinPackingGap.InventoryData

end OAI
