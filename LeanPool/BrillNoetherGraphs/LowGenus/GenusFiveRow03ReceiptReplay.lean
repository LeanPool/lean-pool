/-
Copyright (c) 2026 Nathan Pflueger and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger, Lean Pool contributors
-/
module

public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03FixedCoverData
public import LeanPool.BrillNoetherGraphs.LowGenus.PairedCoverReplay

/-! Kernel replay of row-03 receipts using bounded scans within the certificate blocks. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow03FixedCover

open Utilities.Certificate
open ExplicitPotential (AffineForm)
open GenusFiveClosedCover

/-- The number of row-03 cover cells is independent of the subtree being replayed. -/
theorem receiptReplayCellCount : 108 = cells.length := by
  decide +kernel

/-- Use the checked row count and the two blocked lookups during replay. -/
@[instance_reducible]
noncomputable def decidableCheckPairedRow03 (tree : CompactCellTree)
    (forms active : List (AffineForm 12)) :
    Decidable (tree.checkPaired forms farkasReceiptLookup cells active = true) :=
  tree.decidableCheckPairedWithinBlocks forms farkasReceiptChunks cells active
    108 receiptReplayCellCount

end AtanasovRanganathan.GenusFiveRow03FixedCover
