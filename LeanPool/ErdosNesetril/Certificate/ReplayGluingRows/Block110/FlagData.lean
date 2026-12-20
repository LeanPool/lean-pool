/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedFlags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 110. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block110


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 31, 15, 0⟩,
  ⟨0, 31, 15, 1⟩,
  ⟨0, 31, 15, 2⟩,
  ⟨0, 31, 15, 3⟩,
  ⟨0, 31, 15, 4⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 31, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 31, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 31, 2⟩,
  ⟨1, 63, 31, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 31, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨1, 63, 31, 5⟩,
  ⟨1, 119, 15, 0⟩,
  ⟨1, 119, 31, 0⟩,
  ⟨1, 119, 15, 1⟩,
  ⟨1, 119, 31, 1⟩,
  ⟨1, 119, 15, 2⟩,
  ⟨1, 119, 31, 2⟩,
  ⟨1, 119, 15, 4⟩,
  ⟨1, 119, 31, 4⟩,
  ⟨1, 119, 15, 5⟩,
  ⟨1, 119, 31, 5⟩,
  ⟨1, 119, 31, 6⟩,
  ⟨1, 127, 31, 0⟩,
  ⟨1, 127, 31, 1⟩,
  ⟨1, 127, 31, 2⟩,
  ⟨1, 127, 31, 3⟩,
  ⟨1, 127, 31, 4⟩,
  ⟨1, 127, 31, 5⟩,
  ⟨1, 127, 31, 6⟩,
  ⟨1, 311, 15, 0⟩,
  ⟨1, 311, 31, 0⟩,
  ⟨1, 311, 15, 1⟩,
  ⟨1, 311, 31, 1⟩,
  ⟨1, 311, 15, 2⟩,
  ⟨1, 311, 31, 2⟩,
  ⟨1, 311, 15, 4⟩,
  ⟨1, 311, 31, 4⟩,
  ⟨1, 311, 15, 5⟩,
  ⟨1, 311, 31, 5⟩,
  ⟨1, 311, 31, 8⟩,
  ⟨1, 319, 31, 0⟩,
  ⟨1, 319, 31, 1⟩,
  ⟨1, 319, 31, 2⟩,
  ⟨1, 319, 31, 3⟩,
  ⟨1, 319, 31, 4⟩,
  ⟨1, 319, 31, 5⟩,
  ⟨1, 319, 31, 8⟩,
  ⟨1, 375, 31, 0⟩,
  ⟨1, 375, 31, 1⟩,
  ⟨1, 375, 31, 2⟩,
  ⟨1, 375, 31, 4⟩,
  ⟨1, 375, 31, 5⟩,
  ⟨1, 375, 31, 6⟩,
  ⟨1, 375, 31, 8⟩,
  ⟨1, 383, 31, 0⟩,
  ⟨1, 383, 31, 1⟩,
  ⟨1, 383, 31, 2⟩,
  ⟨1, 383, 31, 3⟩,
  ⟨1, 383, 31, 4⟩,
  ⟨1, 383, 31, 5⟩,
  ⟨1, 383, 31, 6⟩,
  ⟨1, 383, 31, 8⟩,
  ⟨1, 567, 15, 0⟩,
  ⟨1, 567, 31, 0⟩,
  ⟨1, 567, 15, 1⟩,
  ⟨1, 567, 31, 1⟩,
  ⟨1, 567, 15, 2⟩,
  ⟨1, 567, 31, 2⟩,
  ⟨1, 567, 15, 4⟩,
  ⟨1, 567, 31, 4⟩,
  ⟨1, 567, 15, 5⟩,
  ⟨1, 567, 31, 5⟩,
  ⟨1, 567, 31, 9⟩,
  ⟨1, 575, 31, 0⟩,
  ⟨1, 575, 31, 1⟩,
  ⟨1, 575, 31, 2⟩,
  ⟨1, 575, 31, 3⟩,
  ⟨1, 575, 31, 4⟩,
  ⟨1, 575, 31, 5⟩,
  ⟨1, 575, 31, 9⟩,
  ⟨1, 631, 31, 0⟩,
  ⟨1, 631, 31, 1⟩,
  ⟨1, 631, 31, 2⟩,
  ⟨1, 631, 31, 4⟩,
  ⟨1, 631, 31, 5⟩,
  ⟨1, 631, 31, 6⟩,
  ⟨1, 631, 31, 9⟩,
  ⟨1, 639, 31, 0⟩,
  ⟨1, 639, 31, 1⟩,
  ⟨1, 639, 31, 2⟩,
  ⟨1, 639, 31, 3⟩,
  ⟨1, 639, 31, 4⟩,
  ⟨1, 639, 31, 5⟩,
  ⟨1, 639, 31, 6⟩,
  ⟨1, 639, 31, 9⟩,
  ⟨1, 823, 31, 0⟩,
  ⟨1, 823, 31, 1⟩,
  ⟨1, 823, 31, 2⟩,
  ⟨1, 823, 31, 4⟩,
  ⟨1, 823, 31, 5⟩,
  ⟨1, 823, 31, 8⟩,
  ⟨1, 823, 31, 9⟩,
  ⟨1, 831, 31, 0⟩,
  ⟨1, 831, 31, 1⟩,
  ⟨1, 831, 31, 2⟩,
  ⟨1, 831, 31, 3⟩,
  ⟨1, 831, 31, 4⟩,
  ⟨1, 831, 31, 5⟩,
  ⟨1, 831, 31, 8⟩,
  ⟨1, 831, 31, 9⟩,
  ⟨1, 887, 31, 0⟩,
  ⟨1, 887, 31, 1⟩,
  ⟨1, 887, 31, 2⟩,
  ⟨1, 887, 31, 4⟩,
  ⟨1, 887, 31, 5⟩,
  ⟨1, 887, 31, 6⟩,
  ⟨1, 887, 31, 8⟩,
  ⟨1, 887, 31, 9⟩,
  ⟨1, 895, 31, 0⟩,
  ⟨1, 895, 31, 1⟩,
  ⟨1, 895, 31, 2⟩,
  ⟨1, 895, 31, 3⟩,
  ⟨1, 895, 31, 4⟩,
  ⟨1, 895, 31, 5⟩,
  ⟨1, 895, 31, 6⟩,
  ⟨1, 895, 31, 8⟩,
  ⟨1, 895, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

theorem flagsSize : block.flags.size = 132 := by
  decide +kernel

/-- Read a flag by an index into the checked size of this certificate block. -/
def flagAt (i : Fin 132) : FlagKey := block.flags[i.val]'(flagsSize.symm ▸ i.isLt)

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block110
