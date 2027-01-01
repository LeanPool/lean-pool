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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 340. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block340


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 191, 15, 0⟩,
  ⟨0, 191, 15, 1⟩,
  ⟨0, 191, 15, 2⟩,
  ⟨0, 191, 15, 4⟩,
  ⟨0, 191, 15, 5⟩,
  ⟨0, 191, 15, 7⟩,
  ⟨1, 639, 15, 0⟩,
  ⟨1, 639, 47, 0⟩,
  ⟨1, 639, 15, 1⟩,
  ⟨1, 639, 47, 1⟩,
  ⟨1, 639, 15, 2⟩,
  ⟨1, 639, 47, 2⟩,
  ⟨1, 639, 47, 4⟩,
  ⟨1, 639, 15, 5⟩,
  ⟨1, 639, 47, 5⟩,
  ⟨1, 639, 15, 6⟩,
  ⟨1, 639, 47, 6⟩,
  ⟨1, 639, 15, 9⟩,
  ⟨1, 639, 47, 9⟩,
  ⟨1, 879, 15, 0⟩,
  ⟨1, 879, 47, 0⟩,
  ⟨1, 879, 15, 1⟩,
  ⟨1, 879, 47, 1⟩,
  ⟨1, 879, 15, 2⟩,
  ⟨1, 879, 47, 2⟩,
  ⟨1, 879, 15, 5⟩,
  ⟨1, 879, 47, 5⟩,
  ⟨1, 879, 15, 6⟩,
  ⟨1, 879, 47, 6⟩,
  ⟨1, 879, 47, 8⟩,
  ⟨1, 879, 15, 9⟩,
  ⟨1, 879, 47, 9⟩,
  ⟨1, 895, 47, 0⟩,
  ⟨1, 895, 47, 1⟩,
  ⟨1, 895, 47, 2⟩,
  ⟨1, 895, 47, 4⟩,
  ⟨1, 895, 47, 5⟩,
  ⟨1, 895, 47, 6⟩,
  ⟨1, 895, 47, 8⟩,
  ⟨1, 895, 47, 9⟩,
  ⟨1, 2671, 15, 0⟩,
  ⟨1, 2671, 47, 0⟩,
  ⟨1, 2671, 15, 1⟩,
  ⟨1, 2671, 47, 1⟩,
  ⟨1, 2671, 15, 2⟩,
  ⟨1, 2671, 47, 2⟩,
  ⟨1, 2671, 15, 5⟩,
  ⟨1, 2671, 47, 5⟩,
  ⟨1, 2671, 15, 6⟩,
  ⟨1, 2671, 47, 6⟩,
  ⟨1, 2671, 15, 9⟩,
  ⟨1, 2671, 47, 9⟩,
  ⟨1, 2671, 47, 11⟩,
  ⟨1, 2687, 47, 0⟩,
  ⟨1, 2687, 47, 1⟩,
  ⟨1, 2687, 47, 2⟩,
  ⟨1, 2687, 47, 4⟩,
  ⟨1, 2687, 47, 5⟩,
  ⟨1, 2687, 47, 6⟩,
  ⟨1, 2687, 47, 9⟩,
  ⟨1, 2687, 47, 11⟩,
  ⟨1, 2927, 47, 0⟩,
  ⟨1, 2927, 47, 1⟩,
  ⟨1, 2927, 47, 2⟩,
  ⟨1, 2927, 47, 5⟩,
  ⟨1, 2927, 47, 6⟩,
  ⟨1, 2927, 47, 8⟩,
  ⟨1, 2927, 47, 9⟩,
  ⟨1, 2927, 47, 11⟩,
  ⟨1, 2943, 47, 0⟩,
  ⟨1, 2943, 47, 1⟩,
  ⟨1, 2943, 47, 2⟩,
  ⟨1, 2943, 47, 4⟩,
  ⟨1, 2943, 47, 5⟩,
  ⟨1, 2943, 47, 6⟩,
  ⟨1, 2943, 47, 8⟩,
  ⟨1, 2943, 47, 9⟩,
  ⟨1, 2943, 47, 11⟩,
  ⟨1, 8815, 15, 0⟩,
  ⟨1, 8815, 47, 0⟩,
  ⟨1, 8815, 15, 1⟩,
  ⟨1, 8815, 47, 1⟩,
  ⟨1, 8815, 15, 2⟩,
  ⟨1, 8815, 47, 2⟩,
  ⟨1, 8815, 15, 5⟩,
  ⟨1, 8815, 47, 5⟩,
  ⟨1, 8815, 15, 6⟩,
  ⟨1, 8815, 47, 6⟩,
  ⟨1, 8815, 15, 9⟩,
  ⟨1, 8815, 47, 9⟩,
  ⟨1, 8815, 47, 13⟩,
  ⟨1, 8831, 47, 0⟩,
  ⟨1, 8831, 47, 1⟩,
  ⟨1, 8831, 47, 2⟩,
  ⟨1, 8831, 47, 4⟩,
  ⟨1, 8831, 47, 5⟩,
  ⟨1, 8831, 47, 6⟩,
  ⟨1, 8831, 47, 9⟩,
  ⟨1, 8831, 47, 13⟩,
  ⟨1, 9071, 47, 0⟩,
  ⟨1, 9071, 47, 1⟩,
  ⟨1, 9071, 47, 2⟩,
  ⟨1, 9071, 47, 5⟩,
  ⟨1, 9071, 47, 6⟩,
  ⟨1, 9071, 47, 8⟩,
  ⟨1, 9071, 47, 9⟩,
  ⟨1, 9071, 47, 13⟩,
  ⟨1, 9087, 47, 0⟩,
  ⟨1, 9087, 47, 1⟩,
  ⟨1, 9087, 47, 2⟩,
  ⟨1, 9087, 47, 4⟩,
  ⟨1, 9087, 47, 5⟩,
  ⟨1, 9087, 47, 6⟩,
  ⟨1, 9087, 47, 8⟩,
  ⟨1, 9087, 47, 9⟩,
  ⟨1, 9087, 47, 13⟩,
  ⟨1, 10863, 47, 0⟩,
  ⟨1, 10863, 47, 1⟩,
  ⟨1, 10863, 47, 2⟩,
  ⟨1, 10863, 47, 5⟩,
  ⟨1, 10863, 47, 6⟩,
  ⟨1, 10863, 47, 9⟩,
  ⟨1, 10863, 47, 11⟩,
  ⟨1, 10863, 47, 13⟩,
  ⟨1, 10879, 47, 0⟩,
  ⟨1, 10879, 47, 1⟩,
  ⟨1, 10879, 47, 2⟩,
  ⟨1, 10879, 47, 4⟩,
  ⟨1, 10879, 47, 5⟩,
  ⟨1, 10879, 47, 6⟩,
  ⟨1, 10879, 47, 9⟩,
  ⟨1, 10879, 47, 11⟩,
  ⟨1, 10879, 47, 13⟩,
  ⟨1, 11119, 47, 0⟩,
  ⟨1, 11119, 47, 1⟩,
  ⟨1, 11119, 47, 2⟩,
  ⟨1, 11119, 47, 5⟩,
  ⟨1, 11119, 47, 6⟩,
  ⟨1, 11119, 47, 8⟩,
  ⟨1, 11119, 47, 9⟩,
  ⟨1, 11119, 47, 11⟩,
  ⟨1, 11119, 47, 13⟩,
  ⟨1, 11135, 47, 0⟩,
  ⟨1, 11135, 47, 1⟩,
  ⟨1, 11135, 47, 2⟩,
  ⟨1, 11135, 47, 4⟩,
  ⟨1, 11135, 47, 5⟩,
  ⟨1, 11135, 47, 6⟩,
  ⟨1, 11135, 47, 8⟩,
  ⟨1, 11135, 47, 9⟩,
  ⟨1, 11135, 47, 11⟩,
  ⟨1, 11135, 47, 13⟩,
  ⟨1, 17007, 15, 0⟩,
  ⟨1, 17007, 15, 1⟩,
  ⟨1, 17007, 15, 2⟩,
  ⟨1, 17007, 15, 5⟩,
  ⟨1, 17007, 15, 6⟩,
  ⟨1, 17007, 15, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

theorem flagsSize : block.flags.size = 158 := by
  decide +kernel

/-- Read a flag by an index into the checked size of this certificate block. -/
def flagAt (i : Fin 158) : FlagKey := block.flags[i.val]'(flagsSize.symm ▸ i.isLt)

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block340
