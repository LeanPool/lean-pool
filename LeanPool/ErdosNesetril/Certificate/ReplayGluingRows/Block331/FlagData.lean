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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 331. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block331


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 63, 15, 0⟩,
  ⟨0, 63, 15, 1⟩,
  ⟨0, 63, 15, 2⟩,
  ⟨0, 63, 15, 4⟩,
  ⟨0, 63, 15, 5⟩,
  ⟨1, 127, 15, 0⟩,
  ⟨1, 127, 47, 0⟩,
  ⟨1, 127, 15, 1⟩,
  ⟨1, 127, 47, 1⟩,
  ⟨1, 127, 15, 2⟩,
  ⟨1, 127, 47, 2⟩,
  ⟨1, 127, 47, 4⟩,
  ⟨1, 127, 15, 5⟩,
  ⟨1, 127, 47, 5⟩,
  ⟨1, 127, 15, 6⟩,
  ⟨1, 127, 47, 6⟩,
  ⟨1, 367, 15, 0⟩,
  ⟨1, 367, 47, 0⟩,
  ⟨1, 367, 15, 1⟩,
  ⟨1, 367, 47, 1⟩,
  ⟨1, 367, 15, 2⟩,
  ⟨1, 367, 47, 2⟩,
  ⟨1, 367, 15, 5⟩,
  ⟨1, 367, 47, 5⟩,
  ⟨1, 367, 15, 6⟩,
  ⟨1, 367, 47, 6⟩,
  ⟨1, 367, 47, 8⟩,
  ⟨1, 383, 47, 0⟩,
  ⟨1, 383, 47, 1⟩,
  ⟨1, 383, 47, 2⟩,
  ⟨1, 383, 47, 4⟩,
  ⟨1, 383, 47, 5⟩,
  ⟨1, 383, 47, 6⟩,
  ⟨1, 383, 47, 8⟩,
  ⟨1, 2159, 15, 0⟩,
  ⟨1, 2159, 47, 0⟩,
  ⟨1, 2159, 15, 1⟩,
  ⟨1, 2159, 47, 1⟩,
  ⟨1, 2159, 15, 2⟩,
  ⟨1, 2159, 47, 2⟩,
  ⟨1, 2159, 15, 5⟩,
  ⟨1, 2159, 47, 5⟩,
  ⟨1, 2159, 15, 6⟩,
  ⟨1, 2159, 47, 6⟩,
  ⟨1, 2159, 47, 11⟩,
  ⟨1, 2175, 47, 0⟩,
  ⟨1, 2175, 47, 1⟩,
  ⟨1, 2175, 47, 2⟩,
  ⟨1, 2175, 47, 4⟩,
  ⟨1, 2175, 47, 5⟩,
  ⟨1, 2175, 47, 6⟩,
  ⟨1, 2175, 47, 11⟩,
  ⟨1, 2415, 47, 0⟩,
  ⟨1, 2415, 47, 1⟩,
  ⟨1, 2415, 47, 2⟩,
  ⟨1, 2415, 47, 5⟩,
  ⟨1, 2415, 47, 6⟩,
  ⟨1, 2415, 47, 8⟩,
  ⟨1, 2415, 47, 11⟩,
  ⟨1, 2431, 47, 0⟩,
  ⟨1, 2431, 47, 1⟩,
  ⟨1, 2431, 47, 2⟩,
  ⟨1, 2431, 47, 4⟩,
  ⟨1, 2431, 47, 5⟩,
  ⟨1, 2431, 47, 6⟩,
  ⟨1, 2431, 47, 8⟩,
  ⟨1, 2431, 47, 11⟩,
  ⟨1, 8303, 15, 0⟩,
  ⟨1, 8303, 47, 0⟩,
  ⟨1, 8303, 15, 1⟩,
  ⟨1, 8303, 47, 1⟩,
  ⟨1, 8303, 15, 2⟩,
  ⟨1, 8303, 47, 2⟩,
  ⟨1, 8303, 15, 5⟩,
  ⟨1, 8303, 47, 5⟩,
  ⟨1, 8303, 15, 6⟩,
  ⟨1, 8303, 47, 6⟩,
  ⟨1, 8303, 47, 13⟩,
  ⟨1, 8319, 47, 0⟩,
  ⟨1, 8319, 47, 1⟩,
  ⟨1, 8319, 47, 2⟩,
  ⟨1, 8319, 47, 4⟩,
  ⟨1, 8319, 47, 5⟩,
  ⟨1, 8319, 47, 6⟩,
  ⟨1, 8319, 47, 13⟩,
  ⟨1, 8559, 47, 0⟩,
  ⟨1, 8559, 47, 1⟩,
  ⟨1, 8559, 47, 2⟩,
  ⟨1, 8559, 47, 5⟩,
  ⟨1, 8559, 47, 6⟩,
  ⟨1, 8559, 47, 8⟩,
  ⟨1, 8559, 47, 13⟩,
  ⟨1, 8575, 47, 0⟩,
  ⟨1, 8575, 47, 1⟩,
  ⟨1, 8575, 47, 2⟩,
  ⟨1, 8575, 47, 4⟩,
  ⟨1, 8575, 47, 5⟩,
  ⟨1, 8575, 47, 6⟩,
  ⟨1, 8575, 47, 8⟩,
  ⟨1, 8575, 47, 13⟩,
  ⟨1, 10351, 47, 0⟩,
  ⟨1, 10351, 47, 1⟩,
  ⟨1, 10351, 47, 2⟩,
  ⟨1, 10351, 47, 5⟩,
  ⟨1, 10351, 47, 6⟩,
  ⟨1, 10351, 47, 11⟩,
  ⟨1, 10351, 47, 13⟩,
  ⟨1, 10367, 47, 0⟩,
  ⟨1, 10367, 47, 1⟩,
  ⟨1, 10367, 47, 2⟩,
  ⟨1, 10367, 47, 4⟩,
  ⟨1, 10367, 47, 5⟩,
  ⟨1, 10367, 47, 6⟩,
  ⟨1, 10367, 47, 11⟩,
  ⟨1, 10367, 47, 13⟩,
  ⟨1, 10607, 47, 0⟩,
  ⟨1, 10607, 47, 1⟩,
  ⟨1, 10607, 47, 2⟩,
  ⟨1, 10607, 47, 5⟩,
  ⟨1, 10607, 47, 6⟩,
  ⟨1, 10607, 47, 8⟩,
  ⟨1, 10607, 47, 11⟩,
  ⟨1, 10607, 47, 13⟩,
  ⟨1, 10623, 47, 0⟩,
  ⟨1, 10623, 47, 1⟩,
  ⟨1, 10623, 47, 2⟩,
  ⟨1, 10623, 47, 4⟩,
  ⟨1, 10623, 47, 5⟩,
  ⟨1, 10623, 47, 6⟩,
  ⟨1, 10623, 47, 8⟩,
  ⟨1, 10623, 47, 11⟩,
  ⟨1, 10623, 47, 13⟩,
  ⟨1, 16495, 15, 0⟩,
  ⟨1, 16495, 15, 1⟩,
  ⟨1, 16495, 15, 2⟩,
  ⟨1, 16495, 15, 5⟩,
  ⟨1, 16495, 15, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block331
