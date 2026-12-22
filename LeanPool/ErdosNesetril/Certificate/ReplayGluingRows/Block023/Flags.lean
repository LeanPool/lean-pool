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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 23. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block023.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block023


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 7, 0⟩,
  ⟨0, 3, 7, 1⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 15, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 15, 1⟩,
  ⟨1, 7, 15, 2⟩,
  ⟨1, 19, 7, 0⟩,
  ⟨1, 19, 15, 0⟩,
  ⟨1, 19, 7, 1⟩,
  ⟨1, 19, 15, 1⟩,
  ⟨1, 19, 15, 4⟩,
  ⟨1, 23, 15, 0⟩,
  ⟨1, 23, 15, 1⟩,
  ⟨1, 23, 15, 2⟩,
  ⟨1, 23, 15, 4⟩,
  ⟨1, 35, 7, 0⟩,
  ⟨1, 35, 15, 0⟩,
  ⟨1, 35, 7, 1⟩,
  ⟨1, 35, 15, 1⟩,
  ⟨1, 35, 15, 5⟩,
  ⟨1, 39, 15, 0⟩,
  ⟨1, 39, 15, 1⟩,
  ⟨1, 39, 15, 2⟩,
  ⟨1, 39, 15, 5⟩,
  ⟨1, 51, 15, 0⟩,
  ⟨1, 51, 15, 1⟩,
  ⟨1, 51, 15, 4⟩,
  ⟨1, 51, 15, 5⟩,
  ⟨1, 55, 15, 0⟩,
  ⟨1, 55, 15, 1⟩,
  ⟨1, 55, 15, 2⟩,
  ⟨1, 55, 15, 4⟩,
  ⟨1, 55, 15, 5⟩,
  ⟨2, 527, 31, 2⟩,
  ⟨2, 527, 31, 9⟩,
  ⟨2, 547, 7, 0⟩,
  ⟨2, 547, 15, 0⟩,
  ⟨2, 547, 31, 0⟩,
  ⟨2, 547, 7, 1⟩,
  ⟨2, 547, 15, 1⟩,
  ⟨2, 547, 31, 1⟩,
  ⟨2, 547, 15, 5⟩,
  ⟨2, 547, 31, 5⟩,
  ⟨2, 547, 31, 9⟩,
  ⟨2, 551, 15, 0⟩,
  ⟨2, 551, 31, 0⟩,
  ⟨2, 551, 15, 1⟩,
  ⟨2, 551, 31, 1⟩,
  ⟨2, 551, 15, 2⟩,
  ⟨2, 551, 31, 2⟩,
  ⟨2, 551, 15, 5⟩,
  ⟨2, 551, 31, 5⟩,
  ⟨2, 551, 31, 9⟩,
  ⟨2, 555, 31, 0⟩,
  ⟨2, 555, 31, 1⟩,
  ⟨2, 555, 31, 3⟩,
  ⟨2, 555, 31, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block023
end

/- EN.Certificate.ReplayGluingRows.Block024.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block024


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 7, 0⟩,
  ⟨0, 3, 7, 1⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 15, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 15, 1⟩,
  ⟨1, 7, 15, 2⟩,
  ⟨1, 19, 7, 0⟩,
  ⟨1, 19, 15, 0⟩,
  ⟨1, 19, 7, 1⟩,
  ⟨1, 19, 15, 1⟩,
  ⟨1, 19, 15, 4⟩,
  ⟨1, 23, 15, 0⟩,
  ⟨1, 23, 15, 1⟩,
  ⟨1, 23, 15, 2⟩,
  ⟨1, 23, 15, 4⟩,
  ⟨1, 35, 7, 0⟩,
  ⟨1, 35, 15, 0⟩,
  ⟨1, 35, 7, 1⟩,
  ⟨1, 35, 15, 1⟩,
  ⟨1, 35, 15, 5⟩,
  ⟨1, 39, 15, 0⟩,
  ⟨1, 39, 15, 1⟩,
  ⟨1, 39, 15, 2⟩,
  ⟨1, 39, 15, 5⟩,
  ⟨1, 51, 15, 0⟩,
  ⟨1, 51, 15, 1⟩,
  ⟨1, 51, 15, 4⟩,
  ⟨1, 51, 15, 5⟩,
  ⟨1, 55, 15, 0⟩,
  ⟨1, 55, 15, 1⟩,
  ⟨1, 55, 15, 2⟩,
  ⟨1, 55, 15, 4⟩,
  ⟨1, 55, 15, 5⟩,
  ⟨2, 555, 31, 9⟩,
  ⟨2, 611, 31, 0⟩,
  ⟨2, 611, 31, 1⟩,
  ⟨2, 611, 31, 5⟩,
  ⟨2, 611, 31, 9⟩,
  ⟨2, 643, 7, 0⟩,
  ⟨2, 643, 15, 0⟩,
  ⟨2, 643, 31, 0⟩,
  ⟨2, 643, 7, 1⟩,
  ⟨2, 643, 15, 1⟩,
  ⟨2, 643, 31, 1⟩,
  ⟨2, 643, 15, 7⟩,
  ⟨2, 643, 31, 7⟩,
  ⟨2, 643, 31, 9⟩,
  ⟨2, 647, 15, 0⟩,
  ⟨2, 647, 31, 0⟩,
  ⟨2, 647, 15, 1⟩,
  ⟨2, 647, 31, 1⟩,
  ⟨2, 647, 15, 2⟩,
  ⟨2, 647, 31, 2⟩,
  ⟨2, 647, 15, 7⟩,
  ⟨2, 647, 31, 7⟩,
  ⟨2, 647, 31, 9⟩,
  ⟨2, 651, 31, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block024
end

/- EN.Certificate.ReplayGluingRows.Block025.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block025


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 7, 0⟩,
  ⟨0, 3, 7, 1⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 15, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 15, 1⟩,
  ⟨1, 7, 15, 2⟩,
  ⟨1, 19, 7, 0⟩,
  ⟨1, 19, 15, 0⟩,
  ⟨1, 19, 7, 1⟩,
  ⟨1, 19, 15, 1⟩,
  ⟨1, 19, 15, 4⟩,
  ⟨1, 23, 15, 0⟩,
  ⟨1, 23, 15, 1⟩,
  ⟨1, 23, 15, 2⟩,
  ⟨1, 23, 15, 4⟩,
  ⟨1, 35, 7, 0⟩,
  ⟨1, 35, 15, 0⟩,
  ⟨1, 35, 7, 1⟩,
  ⟨1, 35, 15, 1⟩,
  ⟨1, 35, 15, 5⟩,
  ⟨1, 39, 15, 0⟩,
  ⟨1, 39, 15, 1⟩,
  ⟨1, 39, 15, 2⟩,
  ⟨1, 39, 15, 5⟩,
  ⟨1, 51, 15, 0⟩,
  ⟨1, 51, 15, 1⟩,
  ⟨1, 51, 15, 4⟩,
  ⟨1, 51, 15, 5⟩,
  ⟨1, 55, 15, 0⟩,
  ⟨1, 55, 15, 1⟩,
  ⟨1, 55, 15, 2⟩,
  ⟨1, 55, 15, 4⟩,
  ⟨1, 55, 15, 5⟩,
  ⟨2, 651, 31, 1⟩,
  ⟨2, 651, 31, 3⟩,
  ⟨2, 651, 31, 7⟩,
  ⟨2, 651, 31, 9⟩,
  ⟨2, 675, 15, 0⟩,
  ⟨2, 675, 31, 0⟩,
  ⟨2, 675, 15, 1⟩,
  ⟨2, 675, 31, 1⟩,
  ⟨2, 675, 15, 5⟩,
  ⟨2, 675, 31, 5⟩,
  ⟨2, 675, 15, 7⟩,
  ⟨2, 675, 31, 7⟩,
  ⟨2, 675, 31, 9⟩,
  ⟨2, 683, 31, 0⟩,
  ⟨2, 683, 31, 1⟩,
  ⟨2, 683, 31, 3⟩,
  ⟨2, 683, 31, 5⟩,
  ⟨2, 683, 31, 7⟩,
  ⟨2, 683, 31, 9⟩,
  ⟨2, 707, 31, 0⟩,
  ⟨2, 707, 31, 1⟩,
  ⟨2, 707, 31, 6⟩,
  ⟨2, 707, 31, 7⟩,
  ⟨2, 707, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block025
end

/- EN.Certificate.ReplayGluingRows.Block026.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block026


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 7, 0⟩,
  ⟨0, 3, 7, 1⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 15, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 15, 1⟩,
  ⟨1, 7, 15, 2⟩,
  ⟨1, 19, 7, 0⟩,
  ⟨1, 19, 15, 0⟩,
  ⟨1, 19, 7, 1⟩,
  ⟨1, 19, 15, 1⟩,
  ⟨1, 19, 15, 4⟩,
  ⟨1, 23, 15, 0⟩,
  ⟨1, 23, 15, 1⟩,
  ⟨1, 23, 15, 2⟩,
  ⟨1, 23, 15, 4⟩,
  ⟨1, 35, 7, 0⟩,
  ⟨1, 35, 15, 0⟩,
  ⟨1, 35, 7, 1⟩,
  ⟨1, 35, 15, 1⟩,
  ⟨1, 35, 15, 5⟩,
  ⟨1, 39, 15, 0⟩,
  ⟨1, 39, 15, 1⟩,
  ⟨1, 39, 15, 2⟩,
  ⟨1, 39, 15, 5⟩,
  ⟨1, 51, 15, 0⟩,
  ⟨1, 51, 15, 1⟩,
  ⟨1, 51, 15, 4⟩,
  ⟨1, 51, 15, 5⟩,
  ⟨1, 55, 15, 0⟩,
  ⟨1, 55, 15, 1⟩,
  ⟨1, 55, 15, 2⟩,
  ⟨1, 55, 15, 4⟩,
  ⟨1, 55, 15, 5⟩,
  ⟨2, 711, 31, 0⟩,
  ⟨2, 711, 31, 1⟩,
  ⟨2, 711, 31, 2⟩,
  ⟨2, 711, 31, 6⟩,
  ⟨2, 711, 31, 7⟩,
  ⟨2, 711, 31, 9⟩,
  ⟨2, 715, 31, 0⟩,
  ⟨2, 715, 31, 1⟩,
  ⟨2, 715, 31, 3⟩,
  ⟨2, 715, 31, 6⟩,
  ⟨2, 715, 31, 7⟩,
  ⟨2, 715, 31, 9⟩,
  ⟨2, 739, 31, 0⟩,
  ⟨2, 739, 31, 1⟩,
  ⟨2, 739, 31, 5⟩,
  ⟨2, 739, 31, 6⟩,
  ⟨2, 739, 31, 7⟩,
  ⟨2, 739, 31, 9⟩,
  ⟨2, 899, 31, 0⟩,
  ⟨2, 899, 31, 1⟩,
  ⟨2, 899, 31, 7⟩,
  ⟨2, 899, 31, 9⟩,
  ⟨2, 931, 31, 0⟩,
  ⟨2, 931, 31, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block026
end

/- EN.Certificate.ReplayGluingRows.Block027.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block027


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 7, 0⟩,
  ⟨0, 3, 7, 1⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 15, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 15, 1⟩,
  ⟨1, 7, 15, 2⟩,
  ⟨1, 19, 7, 0⟩,
  ⟨1, 19, 15, 0⟩,
  ⟨1, 19, 7, 1⟩,
  ⟨1, 19, 15, 1⟩,
  ⟨1, 19, 15, 4⟩,
  ⟨1, 23, 15, 0⟩,
  ⟨1, 23, 15, 1⟩,
  ⟨1, 23, 15, 2⟩,
  ⟨1, 23, 15, 4⟩,
  ⟨1, 35, 7, 0⟩,
  ⟨1, 35, 15, 0⟩,
  ⟨1, 35, 7, 1⟩,
  ⟨1, 35, 15, 1⟩,
  ⟨1, 35, 15, 5⟩,
  ⟨1, 39, 15, 0⟩,
  ⟨1, 39, 15, 1⟩,
  ⟨1, 39, 15, 2⟩,
  ⟨1, 39, 15, 5⟩,
  ⟨1, 51, 15, 0⟩,
  ⟨1, 51, 15, 1⟩,
  ⟨1, 51, 15, 4⟩,
  ⟨1, 51, 15, 5⟩,
  ⟨1, 55, 15, 0⟩,
  ⟨1, 55, 15, 1⟩,
  ⟨1, 55, 15, 2⟩,
  ⟨1, 55, 15, 4⟩,
  ⟨1, 55, 15, 5⟩,
  ⟨2, 931, 31, 5⟩,
  ⟨2, 931, 31, 7⟩,
  ⟨2, 931, 31, 8⟩,
  ⟨2, 931, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block027
end

/- EN.Certificate.ReplayGluingRows.Block028.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block028


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 31, 7, 0⟩,
  ⟨2, 31, 15, 0⟩,
  ⟨2, 31, 31, 0⟩,
  ⟨2, 31, 7, 1⟩,
  ⟨2, 31, 15, 1⟩,
  ⟨2, 31, 31, 1⟩,
  ⟨2, 31, 15, 2⟩,
  ⟨2, 31, 31, 2⟩,
  ⟨2, 31, 7, 4⟩,
  ⟨2, 31, 15, 4⟩,
  ⟨2, 31, 31, 4⟩,
  ⟨2, 59, 7, 0⟩,
  ⟨2, 59, 15, 0⟩,
  ⟨2, 59, 23, 0⟩,
  ⟨2, 59, 31, 0⟩,
  ⟨2, 59, 7, 1⟩,
  ⟨2, 59, 15, 1⟩,
  ⟨2, 59, 23, 1⟩,
  ⟨2, 59, 31, 1⟩,
  ⟨2, 59, 23, 3⟩,
  ⟨2, 59, 31, 3⟩,
  ⟨2, 59, 7, 4⟩,
  ⟨2, 59, 15, 4⟩,
  ⟨2, 59, 23, 4⟩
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

end EN.Certificate.ReplayGluingRows.Block028
end

/- EN.Certificate.ReplayGluingRows.Block029.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block029


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 59, 31, 4⟩,
  ⟨2, 59, 15, 5⟩,
  ⟨2, 59, 31, 5⟩,
  ⟨2, 115, 7, 0⟩,
  ⟨2, 115, 15, 0⟩,
  ⟨2, 115, 31, 0⟩,
  ⟨2, 115, 7, 1⟩,
  ⟨2, 115, 15, 1⟩,
  ⟨2, 115, 31, 1⟩,
  ⟨2, 115, 7, 4⟩,
  ⟨2, 115, 15, 4⟩,
  ⟨2, 115, 31, 4⟩,
  ⟨2, 115, 15, 5⟩,
  ⟨2, 115, 31, 5⟩,
  ⟨2, 155, 7, 0⟩,
  ⟨2, 155, 15, 0⟩,
  ⟨2, 155, 23, 0⟩,
  ⟨2, 155, 31, 0⟩,
  ⟨2, 155, 7, 1⟩,
  ⟨2, 155, 15, 1⟩,
  ⟨2, 155, 23, 1⟩,
  ⟨2, 155, 31, 1⟩,
  ⟨2, 155, 23, 3⟩,
  ⟨2, 155, 31, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block029
end

/- EN.Certificate.ReplayGluingRows.Block030.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block030


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 155, 7, 4⟩,
  ⟨2, 155, 15, 4⟩,
  ⟨2, 155, 23, 4⟩,
  ⟨2, 155, 31, 4⟩,
  ⟨2, 155, 15, 7⟩,
  ⟨2, 155, 31, 7⟩,
  ⟨2, 211, 7, 0⟩,
  ⟨2, 211, 15, 0⟩,
  ⟨2, 211, 23, 0⟩,
  ⟨2, 211, 31, 0⟩,
  ⟨2, 211, 7, 1⟩,
  ⟨2, 211, 15, 1⟩,
  ⟨2, 211, 23, 1⟩,
  ⟨2, 211, 31, 1⟩,
  ⟨2, 211, 7, 4⟩,
  ⟨2, 211, 15, 4⟩,
  ⟨2, 211, 23, 4⟩,
  ⟨2, 211, 31, 4⟩,
  ⟨2, 211, 23, 6⟩,
  ⟨2, 211, 31, 6⟩,
  ⟨2, 211, 15, 7⟩,
  ⟨2, 211, 31, 7⟩,
  ⟨2, 403, 7, 0⟩,
  ⟨2, 403, 15, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block030
end

/- EN.Certificate.ReplayGluingRows.Block031.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block031


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 403, 31, 0⟩,
  ⟨2, 403, 7, 1⟩,
  ⟨2, 403, 15, 1⟩,
  ⟨2, 403, 31, 1⟩,
  ⟨2, 403, 7, 4⟩,
  ⟨2, 403, 15, 4⟩,
  ⟨2, 403, 31, 4⟩,
  ⟨2, 403, 15, 7⟩,
  ⟨2, 403, 31, 7⟩,
  ⟨2, 535, 7, 0⟩,
  ⟨2, 535, 15, 0⟩,
  ⟨2, 535, 31, 0⟩,
  ⟨2, 535, 7, 1⟩,
  ⟨2, 535, 15, 1⟩,
  ⟨2, 535, 31, 1⟩,
  ⟨2, 535, 15, 2⟩,
  ⟨2, 535, 31, 2⟩,
  ⟨2, 535, 7, 4⟩,
  ⟨2, 535, 15, 4⟩,
  ⟨2, 535, 31, 4⟩,
  ⟨2, 535, 31, 9⟩,
  ⟨2, 563, 7, 0⟩,
  ⟨2, 563, 15, 0⟩,
  ⟨2, 563, 31, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block031
end

/- EN.Certificate.ReplayGluingRows.Block032.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block032


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 563, 7, 1⟩,
  ⟨2, 563, 15, 1⟩,
  ⟨2, 563, 31, 1⟩,
  ⟨2, 563, 7, 4⟩,
  ⟨2, 563, 15, 4⟩,
  ⟨2, 563, 31, 4⟩,
  ⟨2, 563, 15, 5⟩,
  ⟨2, 563, 31, 5⟩,
  ⟨2, 563, 31, 9⟩,
  ⟨2, 571, 31, 0⟩,
  ⟨2, 571, 31, 1⟩,
  ⟨2, 571, 31, 3⟩,
  ⟨2, 571, 31, 4⟩,
  ⟨2, 571, 31, 5⟩,
  ⟨2, 571, 31, 9⟩,
  ⟨2, 659, 7, 0⟩,
  ⟨2, 659, 15, 0⟩,
  ⟨2, 659, 31, 0⟩,
  ⟨2, 659, 7, 1⟩,
  ⟨2, 659, 15, 1⟩,
  ⟨2, 659, 31, 1⟩,
  ⟨2, 659, 7, 4⟩,
  ⟨2, 659, 15, 4⟩,
  ⟨2, 659, 31, 4⟩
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

end EN.Certificate.ReplayGluingRows.Block032
end

/- EN.Certificate.ReplayGluingRows.Block033.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block033


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨0, 7, 7, 2⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 7, 3⟩,
  ⟨1, 15, 15, 3⟩,
  ⟨1, 27, 7, 0⟩,
  ⟨1, 27, 15, 0⟩,
  ⟨1, 27, 7, 1⟩,
  ⟨1, 27, 15, 1⟩,
  ⟨1, 27, 7, 3⟩,
  ⟨1, 27, 15, 3⟩,
  ⟨1, 27, 15, 4⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 15, 3⟩,
  ⟨1, 31, 15, 4⟩,
  ⟨1, 43, 7, 0⟩,
  ⟨1, 43, 15, 0⟩,
  ⟨1, 43, 7, 1⟩,
  ⟨1, 43, 15, 1⟩,
  ⟨1, 43, 7, 3⟩,
  ⟨1, 43, 15, 3⟩,
  ⟨1, 43, 15, 5⟩,
  ⟨1, 47, 15, 0⟩,
  ⟨1, 47, 15, 1⟩,
  ⟨1, 47, 15, 2⟩,
  ⟨1, 47, 15, 3⟩,
  ⟨1, 47, 15, 5⟩,
  ⟨1, 59, 15, 0⟩,
  ⟨1, 59, 15, 1⟩,
  ⟨1, 59, 15, 3⟩,
  ⟨1, 59, 15, 4⟩,
  ⟨1, 59, 15, 5⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 15, 3⟩,
  ⟨1, 63, 15, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨2, 659, 15, 7⟩,
  ⟨2, 659, 31, 7⟩,
  ⟨2, 659, 31, 9⟩,
  ⟨2, 667, 31, 0⟩,
  ⟨2, 667, 31, 1⟩,
  ⟨2, 667, 31, 3⟩,
  ⟨2, 667, 31, 4⟩,
  ⟨2, 667, 31, 7⟩,
  ⟨2, 667, 31, 9⟩,
  ⟨2, 723, 31, 0⟩,
  ⟨2, 723, 31, 1⟩,
  ⟨2, 723, 31, 4⟩,
  ⟨2, 723, 31, 6⟩,
  ⟨2, 723, 31, 7⟩,
  ⟨2, 723, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block033
end

/- EN.Certificate.ReplayGluingRows.Block037.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block037


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 52, 15, 2⟩,
  ⟨1, 52, 15, 4⟩,
  ⟨1, 52, 15, 5⟩,
  ⟨2, 172, 15, 2⟩,
  ⟨2, 172, 31, 2⟩,
  ⟨2, 172, 31, 3⟩,
  ⟨2, 172, 15, 5⟩,
  ⟨2, 172, 31, 5⟩,
  ⟨2, 172, 15, 7⟩,
  ⟨2, 172, 31, 7⟩,
  ⟨2, 204, 31, 2⟩,
  ⟨2, 204, 31, 3⟩,
  ⟨2, 204, 31, 6⟩,
  ⟨2, 204, 31, 7⟩,
  ⟨2, 228, 15, 2⟩,
  ⟨2, 228, 31, 2⟩,
  ⟨2, 228, 15, 5⟩,
  ⟨2, 228, 31, 5⟩,
  ⟨2, 228, 31, 6⟩,
  ⟨2, 228, 15, 7⟩,
  ⟨2, 228, 31, 7⟩,
  ⟨2, 232, 31, 3⟩,
  ⟨2, 232, 31, 5⟩,
  ⟨2, 232, 31, 6⟩,
  ⟨2, 232, 31, 7⟩,
  ⟨2, 236, 31, 2⟩,
  ⟨2, 236, 31, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block037
end
