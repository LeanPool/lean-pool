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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 338. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block338


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 187, 15, 0⟩,
  ⟨0, 187, 15, 1⟩,
  ⟨0, 187, 15, 4⟩,
  ⟨0, 187, 15, 5⟩,
  ⟨0, 187, 15, 7⟩,
  ⟨1, 635, 15, 0⟩,
  ⟨1, 635, 47, 0⟩,
  ⟨1, 635, 15, 1⟩,
  ⟨1, 635, 47, 1⟩,
  ⟨1, 635, 47, 4⟩,
  ⟨1, 635, 15, 5⟩,
  ⟨1, 635, 47, 5⟩,
  ⟨1, 635, 15, 6⟩,
  ⟨1, 635, 47, 6⟩,
  ⟨1, 635, 15, 9⟩,
  ⟨1, 635, 47, 9⟩,
  ⟨1, 875, 15, 0⟩,
  ⟨1, 875, 47, 0⟩,
  ⟨1, 875, 15, 1⟩,
  ⟨1, 875, 47, 1⟩,
  ⟨1, 875, 15, 5⟩,
  ⟨1, 875, 47, 5⟩,
  ⟨1, 875, 15, 6⟩,
  ⟨1, 875, 47, 6⟩,
  ⟨1, 875, 47, 8⟩,
  ⟨1, 875, 15, 9⟩,
  ⟨1, 875, 47, 9⟩,
  ⟨1, 891, 47, 0⟩,
  ⟨1, 891, 47, 1⟩,
  ⟨1, 891, 47, 4⟩,
  ⟨1, 891, 47, 5⟩,
  ⟨1, 891, 47, 6⟩,
  ⟨1, 891, 47, 8⟩,
  ⟨1, 891, 47, 9⟩,
  ⟨1, 2667, 15, 0⟩,
  ⟨1, 2667, 47, 0⟩,
  ⟨1, 2667, 15, 1⟩,
  ⟨1, 2667, 47, 1⟩,
  ⟨1, 2667, 15, 5⟩,
  ⟨1, 2667, 47, 5⟩,
  ⟨1, 2667, 15, 6⟩,
  ⟨1, 2667, 47, 6⟩,
  ⟨1, 2667, 15, 9⟩,
  ⟨1, 2667, 47, 9⟩,
  ⟨1, 2667, 47, 11⟩,
  ⟨1, 2683, 47, 0⟩,
  ⟨1, 2683, 47, 1⟩,
  ⟨1, 2683, 47, 4⟩,
  ⟨1, 2683, 47, 5⟩,
  ⟨1, 2683, 47, 6⟩,
  ⟨1, 2683, 47, 9⟩,
  ⟨1, 2683, 47, 11⟩,
  ⟨1, 2923, 47, 0⟩,
  ⟨1, 2923, 47, 1⟩,
  ⟨1, 2923, 47, 5⟩,
  ⟨1, 2923, 47, 6⟩,
  ⟨1, 2923, 47, 8⟩,
  ⟨1, 2923, 47, 9⟩,
  ⟨1, 2923, 47, 11⟩,
  ⟨1, 2939, 47, 0⟩,
  ⟨1, 2939, 47, 1⟩,
  ⟨1, 2939, 47, 4⟩,
  ⟨1, 2939, 47, 5⟩,
  ⟨1, 2939, 47, 6⟩,
  ⟨1, 2939, 47, 8⟩,
  ⟨1, 2939, 47, 9⟩,
  ⟨1, 2939, 47, 11⟩,
  ⟨1, 8811, 15, 0⟩,
  ⟨1, 8811, 47, 0⟩,
  ⟨1, 8811, 15, 1⟩,
  ⟨1, 8811, 47, 1⟩,
  ⟨1, 8811, 15, 5⟩,
  ⟨1, 8811, 47, 5⟩,
  ⟨1, 8811, 15, 6⟩,
  ⟨1, 8811, 47, 6⟩,
  ⟨1, 8811, 15, 9⟩,
  ⟨1, 8811, 47, 9⟩,
  ⟨1, 8811, 47, 13⟩,
  ⟨1, 8827, 47, 0⟩,
  ⟨1, 8827, 47, 1⟩,
  ⟨1, 8827, 47, 4⟩,
  ⟨1, 8827, 47, 5⟩,
  ⟨1, 8827, 47, 6⟩,
  ⟨1, 8827, 47, 9⟩,
  ⟨1, 8827, 47, 13⟩,
  ⟨1, 9067, 47, 0⟩,
  ⟨1, 9067, 47, 1⟩,
  ⟨1, 9067, 47, 5⟩,
  ⟨1, 9067, 47, 6⟩,
  ⟨1, 9067, 47, 8⟩,
  ⟨1, 9067, 47, 9⟩,
  ⟨1, 9067, 47, 13⟩,
  ⟨1, 9083, 47, 0⟩,
  ⟨1, 9083, 47, 1⟩,
  ⟨1, 9083, 47, 4⟩,
  ⟨1, 9083, 47, 5⟩,
  ⟨1, 9083, 47, 6⟩,
  ⟨1, 9083, 47, 8⟩,
  ⟨1, 9083, 47, 9⟩,
  ⟨1, 9083, 47, 13⟩,
  ⟨1, 10859, 47, 0⟩,
  ⟨1, 10859, 47, 1⟩,
  ⟨1, 10859, 47, 5⟩,
  ⟨1, 10859, 47, 6⟩,
  ⟨1, 10859, 47, 9⟩,
  ⟨1, 10859, 47, 11⟩,
  ⟨1, 10859, 47, 13⟩,
  ⟨1, 10875, 47, 0⟩,
  ⟨1, 10875, 47, 1⟩,
  ⟨1, 10875, 47, 4⟩,
  ⟨1, 10875, 47, 5⟩,
  ⟨1, 10875, 47, 6⟩,
  ⟨1, 10875, 47, 9⟩,
  ⟨1, 10875, 47, 11⟩,
  ⟨1, 10875, 47, 13⟩,
  ⟨1, 11115, 47, 0⟩,
  ⟨1, 11115, 47, 1⟩,
  ⟨1, 11115, 47, 5⟩,
  ⟨1, 11115, 47, 6⟩,
  ⟨1, 11115, 47, 8⟩,
  ⟨1, 11115, 47, 9⟩,
  ⟨1, 11115, 47, 11⟩,
  ⟨1, 11115, 47, 13⟩,
  ⟨1, 11131, 47, 0⟩,
  ⟨1, 11131, 47, 1⟩,
  ⟨1, 11131, 47, 4⟩,
  ⟨1, 11131, 47, 5⟩,
  ⟨1, 11131, 47, 6⟩,
  ⟨1, 11131, 47, 8⟩,
  ⟨1, 11131, 47, 9⟩,
  ⟨1, 11131, 47, 11⟩,
  ⟨1, 11131, 47, 13⟩,
  ⟨1, 17003, 15, 0⟩,
  ⟨1, 17003, 15, 1⟩,
  ⟨1, 17003, 15, 5⟩,
  ⟨1, 17003, 15, 6⟩,
  ⟨1, 17003, 15, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

theorem flagsSize : block.flags.size = 137 := by
  decide +kernel

/-- Read a flag by an index into the checked size of this certificate block. -/
def flagAt (i : Fin 137) : FlagKey := block.flags[i.val]'(flagsSize.symm ▸ i.isLt)

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block338
