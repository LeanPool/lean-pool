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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 105. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block105.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block105


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 13, 7, 0⟩,
  ⟨0, 13, 7, 3⟩,
  ⟨1, 29, 7, 0⟩,
  ⟨1, 29, 23, 0⟩,
  ⟨1, 29, 23, 3⟩,
  ⟨1, 29, 7, 4⟩,
  ⟨1, 29, 23, 4⟩,
  ⟨1, 85, 7, 0⟩,
  ⟨1, 85, 23, 0⟩,
  ⟨1, 85, 7, 4⟩,
  ⟨1, 85, 23, 4⟩,
  ⟨1, 85, 23, 6⟩,
  ⟨1, 93, 23, 0⟩,
  ⟨1, 93, 23, 3⟩,
  ⟨1, 93, 23, 4⟩,
  ⟨1, 93, 23, 6⟩,
  ⟨1, 277, 7, 0⟩,
  ⟨1, 277, 23, 0⟩,
  ⟨1, 277, 7, 4⟩,
  ⟨1, 277, 23, 4⟩,
  ⟨1, 277, 23, 8⟩,
  ⟨1, 285, 23, 0⟩,
  ⟨1, 285, 23, 3⟩,
  ⟨1, 285, 23, 4⟩,
  ⟨1, 285, 23, 8⟩,
  ⟨1, 341, 23, 0⟩,
  ⟨1, 341, 23, 4⟩,
  ⟨1, 341, 23, 6⟩,
  ⟨1, 341, 23, 8⟩,
  ⟨1, 349, 23, 0⟩,
  ⟨1, 349, 23, 3⟩,
  ⟨1, 349, 23, 4⟩,
  ⟨1, 349, 23, 6⟩,
  ⟨1, 349, 23, 8⟩,
  ⟨1, 533, 7, 0⟩,
  ⟨1, 533, 7, 4⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block105
end

/- EN.Certificate.ReplayGluingRows.Block106.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block106


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 13, 15, 0⟩,
  ⟨0, 13, 15, 2⟩,
  ⟨0, 13, 15, 3⟩,
  ⟨1, 29, 15, 0⟩,
  ⟨1, 29, 31, 0⟩,
  ⟨1, 29, 15, 2⟩,
  ⟨1, 29, 31, 2⟩,
  ⟨1, 29, 31, 3⟩,
  ⟨1, 29, 15, 4⟩,
  ⟨1, 29, 31, 4⟩,
  ⟨1, 85, 15, 0⟩,
  ⟨1, 85, 31, 0⟩,
  ⟨1, 85, 15, 2⟩,
  ⟨1, 85, 31, 2⟩,
  ⟨1, 85, 15, 4⟩,
  ⟨1, 85, 31, 4⟩,
  ⟨1, 85, 31, 6⟩,
  ⟨1, 93, 31, 0⟩,
  ⟨1, 93, 31, 2⟩,
  ⟨1, 93, 31, 3⟩,
  ⟨1, 93, 31, 4⟩,
  ⟨1, 93, 31, 6⟩,
  ⟨1, 277, 15, 0⟩,
  ⟨1, 277, 31, 0⟩,
  ⟨1, 277, 15, 2⟩,
  ⟨1, 277, 31, 2⟩,
  ⟨1, 277, 15, 4⟩,
  ⟨1, 277, 31, 4⟩,
  ⟨1, 277, 31, 8⟩,
  ⟨1, 285, 31, 0⟩,
  ⟨1, 285, 31, 2⟩,
  ⟨1, 285, 31, 3⟩,
  ⟨1, 285, 31, 4⟩,
  ⟨1, 285, 31, 8⟩,
  ⟨1, 341, 31, 0⟩,
  ⟨1, 341, 31, 2⟩,
  ⟨1, 341, 31, 4⟩,
  ⟨1, 341, 31, 6⟩,
  ⟨1, 341, 31, 8⟩,
  ⟨1, 349, 31, 0⟩,
  ⟨1, 349, 31, 2⟩,
  ⟨1, 349, 31, 3⟩,
  ⟨1, 349, 31, 4⟩,
  ⟨1, 349, 31, 6⟩,
  ⟨1, 349, 31, 8⟩,
  ⟨1, 533, 15, 0⟩,
  ⟨1, 533, 31, 0⟩,
  ⟨1, 533, 15, 2⟩,
  ⟨1, 533, 31, 2⟩,
  ⟨1, 533, 15, 4⟩,
  ⟨1, 533, 31, 4⟩,
  ⟨1, 533, 31, 9⟩,
  ⟨1, 541, 31, 0⟩,
  ⟨1, 541, 31, 2⟩,
  ⟨1, 541, 31, 3⟩,
  ⟨1, 541, 31, 4⟩,
  ⟨1, 541, 31, 9⟩,
  ⟨1, 597, 31, 0⟩,
  ⟨1, 597, 31, 2⟩,
  ⟨1, 597, 31, 4⟩,
  ⟨1, 597, 31, 6⟩,
  ⟨1, 597, 31, 9⟩,
  ⟨1, 605, 31, 0⟩,
  ⟨1, 605, 31, 2⟩,
  ⟨1, 605, 31, 3⟩,
  ⟨1, 605, 31, 4⟩,
  ⟨1, 605, 31, 6⟩,
  ⟨1, 605, 31, 9⟩,
  ⟨1, 789, 31, 0⟩,
  ⟨1, 789, 31, 2⟩,
  ⟨1, 789, 31, 4⟩,
  ⟨1, 789, 31, 8⟩,
  ⟨1, 789, 31, 9⟩,
  ⟨1, 797, 31, 0⟩,
  ⟨1, 797, 31, 2⟩,
  ⟨1, 797, 31, 3⟩,
  ⟨1, 797, 31, 4⟩,
  ⟨1, 797, 31, 8⟩,
  ⟨1, 797, 31, 9⟩,
  ⟨1, 853, 31, 0⟩,
  ⟨1, 853, 31, 2⟩,
  ⟨1, 853, 31, 4⟩,
  ⟨1, 853, 31, 6⟩,
  ⟨1, 853, 31, 8⟩,
  ⟨1, 853, 31, 9⟩,
  ⟨1, 861, 31, 0⟩,
  ⟨1, 861, 31, 2⟩,
  ⟨1, 861, 31, 3⟩,
  ⟨1, 861, 31, 4⟩,
  ⟨1, 861, 31, 6⟩,
  ⟨1, 861, 31, 8⟩,
  ⟨1, 861, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block106
end

/- EN.Certificate.ReplayGluingRows.Block107.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block107


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 15, 7, 0⟩,
  ⟨0, 15, 7, 1⟩,
  ⟨0, 15, 7, 3⟩,
  ⟨1, 31, 7, 0⟩,
  ⟨1, 31, 23, 0⟩,
  ⟨1, 31, 7, 1⟩,
  ⟨1, 31, 23, 1⟩,
  ⟨1, 31, 23, 3⟩,
  ⟨1, 31, 7, 4⟩,
  ⟨1, 31, 23, 4⟩,
  ⟨1, 87, 7, 0⟩,
  ⟨1, 87, 23, 0⟩,
  ⟨1, 87, 7, 1⟩,
  ⟨1, 87, 23, 1⟩,
  ⟨1, 87, 7, 4⟩,
  ⟨1, 87, 23, 4⟩,
  ⟨1, 87, 23, 6⟩,
  ⟨1, 95, 23, 0⟩,
  ⟨1, 95, 23, 1⟩,
  ⟨1, 95, 23, 3⟩,
  ⟨1, 95, 23, 4⟩,
  ⟨1, 95, 23, 6⟩,
  ⟨1, 279, 7, 0⟩,
  ⟨1, 279, 23, 0⟩,
  ⟨1, 279, 7, 1⟩,
  ⟨1, 279, 23, 1⟩,
  ⟨1, 279, 7, 4⟩,
  ⟨1, 279, 23, 4⟩,
  ⟨1, 279, 23, 8⟩,
  ⟨1, 287, 23, 0⟩,
  ⟨1, 287, 23, 1⟩,
  ⟨1, 287, 23, 3⟩,
  ⟨1, 287, 23, 4⟩,
  ⟨1, 287, 23, 8⟩,
  ⟨1, 343, 23, 0⟩,
  ⟨1, 343, 23, 1⟩,
  ⟨1, 343, 23, 4⟩,
  ⟨1, 343, 23, 6⟩,
  ⟨1, 343, 23, 8⟩,
  ⟨1, 351, 23, 0⟩,
  ⟨1, 351, 23, 1⟩,
  ⟨1, 351, 23, 3⟩,
  ⟨1, 351, 23, 4⟩,
  ⟨1, 351, 23, 6⟩,
  ⟨1, 351, 23, 8⟩,
  ⟨1, 535, 7, 0⟩,
  ⟨1, 535, 7, 1⟩,
  ⟨1, 535, 7, 4⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block107
end

/- EN.Certificate.ReplayGluingRows.Block108.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block108


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 15, 15, 0⟩,
  ⟨0, 15, 15, 1⟩,
  ⟨0, 15, 15, 2⟩,
  ⟨0, 15, 15, 3⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 31, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 31, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 31, 2⟩,
  ⟨1, 31, 31, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 31, 31, 4⟩,
  ⟨1, 87, 15, 0⟩,
  ⟨1, 87, 31, 0⟩,
  ⟨1, 87, 15, 1⟩,
  ⟨1, 87, 31, 1⟩,
  ⟨1, 87, 15, 2⟩,
  ⟨1, 87, 31, 2⟩,
  ⟨1, 87, 15, 4⟩,
  ⟨1, 87, 31, 4⟩,
  ⟨1, 87, 31, 6⟩,
  ⟨1, 95, 31, 0⟩,
  ⟨1, 95, 31, 1⟩,
  ⟨1, 95, 31, 2⟩,
  ⟨1, 95, 31, 3⟩,
  ⟨1, 95, 31, 4⟩,
  ⟨1, 95, 31, 6⟩,
  ⟨1, 279, 15, 0⟩,
  ⟨1, 279, 31, 0⟩,
  ⟨1, 279, 15, 1⟩,
  ⟨1, 279, 31, 1⟩,
  ⟨1, 279, 15, 2⟩,
  ⟨1, 279, 31, 2⟩,
  ⟨1, 279, 15, 4⟩,
  ⟨1, 279, 31, 4⟩,
  ⟨1, 279, 31, 8⟩,
  ⟨1, 287, 31, 0⟩,
  ⟨1, 287, 31, 1⟩,
  ⟨1, 287, 31, 2⟩,
  ⟨1, 287, 31, 3⟩,
  ⟨1, 287, 31, 4⟩,
  ⟨1, 287, 31, 8⟩,
  ⟨1, 343, 31, 0⟩,
  ⟨1, 343, 31, 1⟩,
  ⟨1, 343, 31, 2⟩,
  ⟨1, 343, 31, 4⟩,
  ⟨1, 343, 31, 6⟩,
  ⟨1, 343, 31, 8⟩,
  ⟨1, 351, 31, 0⟩,
  ⟨1, 351, 31, 1⟩,
  ⟨1, 351, 31, 2⟩,
  ⟨1, 351, 31, 3⟩,
  ⟨1, 351, 31, 4⟩,
  ⟨1, 351, 31, 6⟩,
  ⟨1, 351, 31, 8⟩,
  ⟨1, 535, 15, 0⟩,
  ⟨1, 535, 31, 0⟩,
  ⟨1, 535, 15, 1⟩,
  ⟨1, 535, 31, 1⟩,
  ⟨1, 535, 15, 2⟩,
  ⟨1, 535, 31, 2⟩,
  ⟨1, 535, 15, 4⟩,
  ⟨1, 535, 31, 4⟩,
  ⟨1, 535, 31, 9⟩,
  ⟨1, 543, 31, 0⟩,
  ⟨1, 543, 31, 1⟩,
  ⟨1, 543, 31, 2⟩,
  ⟨1, 543, 31, 3⟩,
  ⟨1, 543, 31, 4⟩,
  ⟨1, 543, 31, 9⟩,
  ⟨1, 599, 31, 0⟩,
  ⟨1, 599, 31, 1⟩,
  ⟨1, 599, 31, 2⟩,
  ⟨1, 599, 31, 4⟩,
  ⟨1, 599, 31, 6⟩,
  ⟨1, 599, 31, 9⟩,
  ⟨1, 607, 31, 0⟩,
  ⟨1, 607, 31, 1⟩,
  ⟨1, 607, 31, 2⟩,
  ⟨1, 607, 31, 3⟩,
  ⟨1, 607, 31, 4⟩,
  ⟨1, 607, 31, 6⟩,
  ⟨1, 607, 31, 9⟩,
  ⟨1, 791, 31, 0⟩,
  ⟨1, 791, 31, 1⟩,
  ⟨1, 791, 31, 2⟩,
  ⟨1, 791, 31, 4⟩,
  ⟨1, 791, 31, 8⟩,
  ⟨1, 791, 31, 9⟩,
  ⟨1, 799, 31, 0⟩,
  ⟨1, 799, 31, 1⟩,
  ⟨1, 799, 31, 2⟩,
  ⟨1, 799, 31, 3⟩,
  ⟨1, 799, 31, 4⟩,
  ⟨1, 799, 31, 8⟩,
  ⟨1, 799, 31, 9⟩,
  ⟨1, 855, 31, 0⟩,
  ⟨1, 855, 31, 1⟩,
  ⟨1, 855, 31, 2⟩,
  ⟨1, 855, 31, 4⟩,
  ⟨1, 855, 31, 6⟩,
  ⟨1, 855, 31, 8⟩,
  ⟨1, 855, 31, 9⟩,
  ⟨1, 863, 31, 0⟩,
  ⟨1, 863, 31, 1⟩,
  ⟨1, 863, 31, 2⟩,
  ⟨1, 863, 31, 3⟩,
  ⟨1, 863, 31, 4⟩,
  ⟨1, 863, 31, 6⟩,
  ⟨1, 863, 31, 8⟩,
  ⟨1, 863, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block108
end

/- EN.Certificate.ReplayGluingRows.Block109.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block109


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 30, 15, 1⟩,
  ⟨0, 30, 15, 2⟩,
  ⟨0, 30, 15, 3⟩,
  ⟨0, 30, 15, 4⟩,
  ⟨1, 62, 15, 1⟩,
  ⟨1, 62, 31, 1⟩,
  ⟨1, 62, 15, 2⟩,
  ⟨1, 62, 31, 2⟩,
  ⟨1, 62, 31, 3⟩,
  ⟨1, 62, 15, 4⟩,
  ⟨1, 62, 31, 4⟩,
  ⟨1, 62, 15, 5⟩,
  ⟨1, 62, 31, 5⟩,
  ⟨1, 118, 15, 1⟩,
  ⟨1, 118, 31, 1⟩,
  ⟨1, 118, 15, 2⟩,
  ⟨1, 118, 31, 2⟩,
  ⟨1, 118, 15, 4⟩,
  ⟨1, 118, 31, 4⟩,
  ⟨1, 118, 15, 5⟩,
  ⟨1, 118, 31, 5⟩,
  ⟨1, 118, 31, 6⟩,
  ⟨1, 126, 31, 1⟩,
  ⟨1, 126, 31, 2⟩,
  ⟨1, 126, 31, 3⟩,
  ⟨1, 126, 31, 4⟩,
  ⟨1, 126, 31, 5⟩,
  ⟨1, 126, 31, 6⟩,
  ⟨1, 310, 15, 1⟩,
  ⟨1, 310, 31, 1⟩,
  ⟨1, 310, 15, 2⟩,
  ⟨1, 310, 31, 2⟩,
  ⟨1, 310, 15, 4⟩,
  ⟨1, 310, 31, 4⟩,
  ⟨1, 310, 15, 5⟩,
  ⟨1, 310, 31, 5⟩,
  ⟨1, 310, 31, 8⟩,
  ⟨1, 318, 31, 1⟩,
  ⟨1, 318, 31, 2⟩,
  ⟨1, 318, 31, 3⟩,
  ⟨1, 318, 31, 4⟩,
  ⟨1, 318, 31, 5⟩,
  ⟨1, 318, 31, 8⟩,
  ⟨1, 374, 31, 1⟩,
  ⟨1, 374, 31, 2⟩,
  ⟨1, 374, 31, 4⟩,
  ⟨1, 374, 31, 5⟩,
  ⟨1, 374, 31, 6⟩,
  ⟨1, 374, 31, 8⟩,
  ⟨1, 382, 31, 1⟩,
  ⟨1, 382, 31, 2⟩,
  ⟨1, 382, 31, 3⟩,
  ⟨1, 382, 31, 4⟩,
  ⟨1, 382, 31, 5⟩,
  ⟨1, 382, 31, 6⟩,
  ⟨1, 382, 31, 8⟩,
  ⟨1, 566, 15, 1⟩,
  ⟨1, 566, 31, 1⟩,
  ⟨1, 566, 15, 2⟩,
  ⟨1, 566, 31, 2⟩,
  ⟨1, 566, 15, 4⟩,
  ⟨1, 566, 31, 4⟩,
  ⟨1, 566, 15, 5⟩,
  ⟨1, 566, 31, 5⟩,
  ⟨1, 566, 31, 9⟩,
  ⟨1, 574, 31, 1⟩,
  ⟨1, 574, 31, 2⟩,
  ⟨1, 574, 31, 3⟩,
  ⟨1, 574, 31, 4⟩,
  ⟨1, 574, 31, 5⟩,
  ⟨1, 574, 31, 9⟩,
  ⟨1, 630, 31, 1⟩,
  ⟨1, 630, 31, 2⟩,
  ⟨1, 630, 31, 4⟩,
  ⟨1, 630, 31, 5⟩,
  ⟨1, 630, 31, 6⟩,
  ⟨1, 630, 31, 9⟩,
  ⟨1, 638, 31, 1⟩,
  ⟨1, 638, 31, 2⟩,
  ⟨1, 638, 31, 3⟩,
  ⟨1, 638, 31, 4⟩,
  ⟨1, 638, 31, 5⟩,
  ⟨1, 638, 31, 6⟩,
  ⟨1, 638, 31, 9⟩,
  ⟨1, 822, 31, 1⟩,
  ⟨1, 822, 31, 2⟩,
  ⟨1, 822, 31, 4⟩,
  ⟨1, 822, 31, 5⟩,
  ⟨1, 822, 31, 8⟩,
  ⟨1, 822, 31, 9⟩,
  ⟨1, 830, 31, 1⟩,
  ⟨1, 830, 31, 2⟩,
  ⟨1, 830, 31, 3⟩,
  ⟨1, 830, 31, 4⟩,
  ⟨1, 830, 31, 5⟩,
  ⟨1, 830, 31, 8⟩,
  ⟨1, 830, 31, 9⟩,
  ⟨1, 886, 31, 1⟩,
  ⟨1, 886, 31, 2⟩,
  ⟨1, 886, 31, 4⟩,
  ⟨1, 886, 31, 5⟩,
  ⟨1, 886, 31, 6⟩,
  ⟨1, 886, 31, 8⟩,
  ⟨1, 886, 31, 9⟩,
  ⟨1, 894, 31, 1⟩,
  ⟨1, 894, 31, 2⟩,
  ⟨1, 894, 31, 3⟩,
  ⟨1, 894, 31, 4⟩,
  ⟨1, 894, 31, 5⟩,
  ⟨1, 894, 31, 6⟩,
  ⟨1, 894, 31, 8⟩,
  ⟨1, 894, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block109
end

/- EN.Certificate.ReplayGluingRows.Block111.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block111


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 63, 15, 0⟩,
  ⟨0, 63, 15, 1⟩,
  ⟨0, 63, 15, 2⟩,
  ⟨0, 63, 15, 3⟩,
  ⟨0, 63, 15, 4⟩,
  ⟨0, 63, 15, 5⟩,
  ⟨1, 191, 15, 0⟩,
  ⟨1, 191, 31, 0⟩,
  ⟨1, 191, 15, 1⟩,
  ⟨1, 191, 31, 1⟩,
  ⟨1, 191, 15, 2⟩,
  ⟨1, 191, 31, 2⟩,
  ⟨1, 191, 31, 3⟩,
  ⟨1, 191, 15, 4⟩,
  ⟨1, 191, 31, 4⟩,
  ⟨1, 191, 15, 5⟩,
  ⟨1, 191, 31, 5⟩,
  ⟨1, 191, 15, 7⟩,
  ⟨1, 191, 31, 7⟩,
  ⟨1, 247, 15, 0⟩,
  ⟨1, 247, 31, 0⟩,
  ⟨1, 247, 15, 1⟩,
  ⟨1, 247, 31, 1⟩,
  ⟨1, 247, 15, 2⟩,
  ⟨1, 247, 31, 2⟩,
  ⟨1, 247, 15, 4⟩,
  ⟨1, 247, 31, 4⟩,
  ⟨1, 247, 15, 5⟩,
  ⟨1, 247, 31, 5⟩,
  ⟨1, 247, 31, 6⟩,
  ⟨1, 247, 15, 7⟩,
  ⟨1, 247, 31, 7⟩,
  ⟨1, 255, 31, 0⟩,
  ⟨1, 255, 31, 1⟩,
  ⟨1, 255, 31, 2⟩,
  ⟨1, 255, 31, 3⟩,
  ⟨1, 255, 31, 4⟩,
  ⟨1, 255, 31, 5⟩,
  ⟨1, 255, 31, 6⟩,
  ⟨1, 255, 31, 7⟩,
  ⟨1, 439, 15, 0⟩,
  ⟨1, 439, 31, 0⟩,
  ⟨1, 439, 15, 1⟩,
  ⟨1, 439, 31, 1⟩,
  ⟨1, 439, 15, 2⟩,
  ⟨1, 439, 31, 2⟩,
  ⟨1, 439, 15, 4⟩,
  ⟨1, 439, 31, 4⟩,
  ⟨1, 439, 15, 5⟩,
  ⟨1, 439, 31, 5⟩,
  ⟨1, 439, 15, 7⟩,
  ⟨1, 439, 31, 7⟩,
  ⟨1, 439, 31, 8⟩,
  ⟨1, 447, 31, 0⟩,
  ⟨1, 447, 31, 1⟩,
  ⟨1, 447, 31, 2⟩,
  ⟨1, 447, 31, 3⟩,
  ⟨1, 447, 31, 4⟩,
  ⟨1, 447, 31, 5⟩,
  ⟨1, 447, 31, 7⟩,
  ⟨1, 447, 31, 8⟩,
  ⟨1, 503, 31, 0⟩,
  ⟨1, 503, 31, 1⟩,
  ⟨1, 503, 31, 2⟩,
  ⟨1, 503, 31, 4⟩,
  ⟨1, 503, 31, 5⟩,
  ⟨1, 503, 31, 6⟩,
  ⟨1, 503, 31, 7⟩,
  ⟨1, 503, 31, 8⟩,
  ⟨1, 511, 31, 0⟩,
  ⟨1, 511, 31, 1⟩,
  ⟨1, 511, 31, 2⟩,
  ⟨1, 511, 31, 3⟩,
  ⟨1, 511, 31, 4⟩,
  ⟨1, 511, 31, 5⟩,
  ⟨1, 511, 31, 6⟩,
  ⟨1, 511, 31, 7⟩,
  ⟨1, 511, 31, 8⟩,
  ⟨1, 695, 15, 0⟩,
  ⟨1, 695, 31, 0⟩,
  ⟨1, 695, 15, 1⟩,
  ⟨1, 695, 31, 1⟩,
  ⟨1, 695, 15, 2⟩,
  ⟨1, 695, 31, 2⟩,
  ⟨1, 695, 15, 4⟩,
  ⟨1, 695, 31, 4⟩,
  ⟨1, 695, 15, 5⟩,
  ⟨1, 695, 31, 5⟩,
  ⟨1, 695, 15, 7⟩,
  ⟨1, 695, 31, 7⟩,
  ⟨1, 695, 31, 9⟩,
  ⟨1, 703, 31, 0⟩,
  ⟨1, 703, 31, 1⟩,
  ⟨1, 703, 31, 2⟩,
  ⟨1, 703, 31, 3⟩,
  ⟨1, 703, 31, 4⟩,
  ⟨1, 703, 31, 5⟩,
  ⟨1, 703, 31, 7⟩,
  ⟨1, 703, 31, 9⟩,
  ⟨1, 759, 31, 0⟩,
  ⟨1, 759, 31, 1⟩,
  ⟨1, 759, 31, 2⟩,
  ⟨1, 759, 31, 4⟩,
  ⟨1, 759, 31, 5⟩,
  ⟨1, 759, 31, 6⟩,
  ⟨1, 759, 31, 7⟩,
  ⟨1, 759, 31, 9⟩,
  ⟨1, 767, 31, 0⟩,
  ⟨1, 767, 31, 1⟩,
  ⟨1, 767, 31, 2⟩,
  ⟨1, 767, 31, 3⟩,
  ⟨1, 767, 31, 4⟩,
  ⟨1, 767, 31, 5⟩,
  ⟨1, 767, 31, 6⟩,
  ⟨1, 767, 31, 7⟩,
  ⟨1, 767, 31, 9⟩,
  ⟨1, 951, 31, 0⟩,
  ⟨1, 951, 31, 1⟩,
  ⟨1, 951, 31, 2⟩,
  ⟨1, 951, 31, 4⟩,
  ⟨1, 951, 31, 5⟩,
  ⟨1, 951, 31, 7⟩,
  ⟨1, 951, 31, 8⟩,
  ⟨1, 951, 31, 9⟩,
  ⟨1, 959, 31, 0⟩,
  ⟨1, 959, 31, 1⟩,
  ⟨1, 959, 31, 2⟩,
  ⟨1, 959, 31, 3⟩,
  ⟨1, 959, 31, 4⟩,
  ⟨1, 959, 31, 5⟩,
  ⟨1, 959, 31, 7⟩,
  ⟨1, 959, 31, 8⟩,
  ⟨1, 959, 31, 9⟩,
  ⟨1, 1015, 31, 0⟩,
  ⟨1, 1015, 31, 1⟩,
  ⟨1, 1015, 31, 2⟩,
  ⟨1, 1015, 31, 4⟩,
  ⟨1, 1015, 31, 5⟩,
  ⟨1, 1015, 31, 6⟩,
  ⟨1, 1015, 31, 7⟩,
  ⟨1, 1015, 31, 8⟩,
  ⟨1, 1015, 31, 9⟩,
  ⟨1, 1023, 31, 0⟩,
  ⟨1, 1023, 31, 1⟩,
  ⟨1, 1023, 31, 2⟩,
  ⟨1, 1023, 31, 3⟩,
  ⟨1, 1023, 31, 4⟩,
  ⟨1, 1023, 31, 5⟩,
  ⟨1, 1023, 31, 6⟩,
  ⟨1, 1023, 31, 7⟩,
  ⟨1, 1023, 31, 8⟩,
  ⟨1, 1023, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block111
end

/- EN.Certificate.ReplayGluingRows.Block115.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block115


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 840, 31, 3⟩,
  ⟨1, 840, 31, 6⟩,
  ⟨1, 840, 31, 8⟩,
  ⟨1, 840, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block115
end

/- EN.Certificate.ReplayGluingRows.Block122.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block122


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 777, 29, 3⟩,
  ⟨1, 777, 29, 8⟩,
  ⟨1, 777, 29, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block122
end

/- EN.Certificate.ReplayGluingRows.Block123.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block123


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 777, 31, 0⟩,
  ⟨1, 777, 31, 3⟩,
  ⟨1, 777, 31, 8⟩,
  ⟨1, 777, 31, 9⟩,
  ⟨1, 833, 31, 0⟩,
  ⟨1, 833, 31, 6⟩,
  ⟨1, 833, 31, 8⟩,
  ⟨1, 833, 31, 9⟩,
  ⟨1, 841, 31, 0⟩,
  ⟨1, 841, 31, 3⟩,
  ⟨1, 841, 31, 6⟩,
  ⟨1, 841, 31, 8⟩,
  ⟨1, 841, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block123
end

/- EN.Certificate.ReplayGluingRows.Block130.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block130


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 586, 27, 3⟩,
  ⟨1, 586, 27, 6⟩,
  ⟨1, 586, 27, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block130
end

/- EN.Certificate.ReplayGluingRows.Block131.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block131


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 586, 31, 1⟩,
  ⟨1, 586, 31, 3⟩,
  ⟨1, 586, 31, 6⟩,
  ⟨1, 586, 31, 9⟩,
  ⟨1, 834, 31, 1⟩,
  ⟨1, 834, 31, 6⟩,
  ⟨1, 834, 31, 8⟩,
  ⟨1, 834, 31, 9⟩,
  ⟨1, 842, 31, 1⟩,
  ⟨1, 842, 31, 3⟩,
  ⟨1, 842, 31, 6⟩,
  ⟨1, 842, 31, 8⟩,
  ⟨1, 842, 31, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block131
end

/- EN.Certificate.ReplayGluingRows.Block139.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block139


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 523, 27, 0⟩,
  ⟨1, 523, 27, 3⟩,
  ⟨1, 523, 27, 9⟩,
  ⟨1, 579, 27, 0⟩,
  ⟨1, 579, 27, 6⟩,
  ⟨1, 579, 27, 9⟩,
  ⟨1, 587, 27, 0⟩,
  ⟨1, 587, 27, 3⟩,
  ⟨1, 587, 27, 6⟩,
  ⟨1, 587, 27, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block139
end
