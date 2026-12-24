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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 59. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block059.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block059


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 37, 15, 0⟩,
  ⟨1, 37, 15, 2⟩,
  ⟨1, 37, 15, 5⟩,
  ⟨1, 49, 15, 0⟩,
  ⟨1, 49, 15, 4⟩,
  ⟨1, 49, 15, 5⟩,
  ⟨1, 53, 15, 0⟩,
  ⟨1, 53, 15, 2⟩,
  ⟨1, 53, 15, 4⟩,
  ⟨1, 53, 15, 5⟩,
  ⟨2, 937, 31, 0⟩,
  ⟨2, 937, 31, 3⟩,
  ⟨2, 937, 31, 5⟩,
  ⟨2, 937, 31, 7⟩,
  ⟨2, 937, 31, 8⟩,
  ⟨2, 937, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block059
end

/- EN.Certificate.ReplayGluingRows.Block063.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block063


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 11, 2⟩,
  ⟨1, 22, 11, 4⟩,
  ⟨2, 46, 11, 2⟩,
  ⟨2, 46, 27, 2⟩,
  ⟨2, 46, 27, 3⟩,
  ⟨2, 46, 11, 5⟩,
  ⟨2, 46, 27, 5⟩,
  ⟨2, 102, 11, 2⟩,
  ⟨2, 102, 27, 2⟩,
  ⟨2, 102, 11, 5⟩,
  ⟨2, 102, 27, 5⟩,
  ⟨2, 102, 27, 6⟩,
  ⟨2, 110, 27, 2⟩,
  ⟨2, 110, 27, 5⟩,
  ⟨2, 202, 19, 3⟩,
  ⟨2, 202, 19, 6⟩,
  ⟨2, 550, 11, 2⟩,
  ⟨2, 550, 27, 2⟩,
  ⟨2, 550, 11, 5⟩,
  ⟨2, 550, 27, 5⟩,
  ⟨2, 550, 27, 9⟩,
  ⟨2, 554, 27, 3⟩,
  ⟨2, 554, 27, 5⟩,
  ⟨2, 554, 27, 9⟩,
  ⟨2, 558, 27, 2⟩,
  ⟨2, 558, 27, 3⟩,
  ⟨2, 558, 27, 5⟩,
  ⟨2, 558, 27, 9⟩,
  ⟨2, 614, 27, 2⟩,
  ⟨2, 614, 27, 5⟩,
  ⟨2, 614, 27, 6⟩,
  ⟨2, 614, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block063
end

/- EN.Certificate.ReplayGluingRows.Block070.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block070


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 46, 15, 1⟩,
  ⟨2, 46, 31, 1⟩,
  ⟨2, 46, 15, 2⟩,
  ⟨2, 46, 31, 2⟩,
  ⟨2, 46, 31, 3⟩,
  ⟨2, 46, 15, 5⟩,
  ⟨2, 46, 31, 5⟩,
  ⟨2, 102, 15, 1⟩,
  ⟨2, 102, 31, 1⟩,
  ⟨2, 102, 15, 2⟩,
  ⟨2, 102, 31, 2⟩,
  ⟨2, 102, 15, 5⟩,
  ⟨2, 102, 31, 5⟩,
  ⟨2, 102, 31, 6⟩,
  ⟨2, 110, 31, 1⟩,
  ⟨2, 110, 31, 2⟩,
  ⟨2, 110, 31, 5⟩,
  ⟨2, 170, 15, 1⟩,
  ⟨2, 170, 31, 1⟩,
  ⟨2, 170, 31, 3⟩,
  ⟨2, 170, 15, 5⟩,
  ⟨2, 170, 31, 5⟩,
  ⟨2, 170, 15, 7⟩,
  ⟨2, 170, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block070
end

/- EN.Certificate.ReplayGluingRows.Block071.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block071


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 174, 15, 1⟩,
  ⟨2, 174, 31, 1⟩,
  ⟨2, 174, 15, 2⟩,
  ⟨2, 174, 31, 2⟩,
  ⟨2, 174, 31, 3⟩,
  ⟨2, 174, 15, 5⟩,
  ⟨2, 174, 31, 5⟩,
  ⟨2, 174, 15, 7⟩,
  ⟨2, 174, 31, 7⟩,
  ⟨2, 202, 23, 1⟩,
  ⟨2, 202, 31, 1⟩,
  ⟨2, 202, 23, 3⟩,
  ⟨2, 202, 31, 3⟩,
  ⟨2, 202, 23, 6⟩,
  ⟨2, 202, 31, 6⟩,
  ⟨2, 202, 31, 7⟩,
  ⟨2, 206, 31, 1⟩,
  ⟨2, 206, 31, 2⟩,
  ⟨2, 206, 31, 3⟩,
  ⟨2, 206, 31, 6⟩,
  ⟨2, 206, 31, 7⟩,
  ⟨2, 226, 15, 1⟩,
  ⟨2, 226, 31, 1⟩,
  ⟨2, 226, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block071
end

/- EN.Certificate.ReplayGluingRows.Block072.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block072


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 226, 31, 5⟩,
  ⟨2, 226, 31, 6⟩,
  ⟨2, 226, 15, 7⟩,
  ⟨2, 226, 31, 7⟩,
  ⟨2, 230, 15, 1⟩,
  ⟨2, 230, 31, 1⟩,
  ⟨2, 230, 15, 2⟩,
  ⟨2, 230, 31, 2⟩,
  ⟨2, 230, 15, 5⟩,
  ⟨2, 230, 31, 5⟩,
  ⟨2, 230, 31, 6⟩,
  ⟨2, 230, 15, 7⟩,
  ⟨2, 230, 31, 7⟩,
  ⟨2, 234, 31, 1⟩,
  ⟨2, 234, 31, 3⟩,
  ⟨2, 234, 31, 5⟩,
  ⟨2, 234, 31, 6⟩,
  ⟨2, 234, 31, 7⟩,
  ⟨2, 238, 31, 1⟩,
  ⟨2, 238, 31, 2⟩,
  ⟨2, 238, 31, 3⟩,
  ⟨2, 238, 31, 5⟩,
  ⟨2, 238, 31, 6⟩,
  ⟨2, 238, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block072
end

/- EN.Certificate.ReplayGluingRows.Block073.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block073


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 418, 15, 1⟩,
  ⟨2, 418, 31, 1⟩,
  ⟨2, 418, 15, 5⟩,
  ⟨2, 418, 31, 5⟩,
  ⟨2, 418, 15, 7⟩,
  ⟨2, 418, 31, 7⟩,
  ⟨2, 418, 31, 8⟩,
  ⟨2, 422, 15, 1⟩,
  ⟨2, 422, 31, 1⟩,
  ⟨2, 422, 15, 2⟩,
  ⟨2, 422, 31, 2⟩,
  ⟨2, 422, 15, 5⟩,
  ⟨2, 422, 31, 5⟩,
  ⟨2, 422, 15, 7⟩,
  ⟨2, 422, 31, 7⟩,
  ⟨2, 422, 31, 8⟩,
  ⟨2, 426, 31, 1⟩,
  ⟨2, 426, 31, 3⟩,
  ⟨2, 426, 31, 5⟩,
  ⟨2, 426, 31, 7⟩,
  ⟨2, 426, 31, 8⟩,
  ⟨2, 482, 31, 1⟩,
  ⟨2, 482, 31, 5⟩,
  ⟨2, 482, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block073
end

/- EN.Certificate.ReplayGluingRows.Block074.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block074


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 486, 31, 1⟩,
  ⟨2, 486, 31, 2⟩,
  ⟨2, 486, 31, 5⟩,
  ⟨2, 486, 31, 6⟩,
  ⟨2, 486, 31, 7⟩,
  ⟨2, 486, 31, 8⟩,
  ⟨2, 550, 15, 1⟩,
  ⟨2, 550, 31, 1⟩,
  ⟨2, 550, 15, 2⟩,
  ⟨2, 550, 31, 2⟩,
  ⟨2, 550, 15, 5⟩,
  ⟨2, 550, 31, 5⟩,
  ⟨2, 550, 31, 9⟩,
  ⟨2, 554, 31, 1⟩,
  ⟨2, 554, 31, 3⟩,
  ⟨2, 554, 31, 5⟩,
  ⟨2, 554, 31, 9⟩,
  ⟨2, 558, 31, 1⟩,
  ⟨2, 558, 31, 2⟩,
  ⟨2, 558, 31, 3⟩,
  ⟨2, 558, 31, 5⟩,
  ⟨2, 558, 31, 9⟩,
  ⟨2, 614, 31, 1⟩,
  ⟨2, 614, 31, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block074
end

/- EN.Certificate.ReplayGluingRows.Block075.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block075


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 614, 31, 5⟩,
  ⟨2, 614, 31, 6⟩,
  ⟨2, 614, 31, 9⟩,
  ⟨2, 674, 15, 1⟩,
  ⟨2, 674, 31, 1⟩,
  ⟨2, 674, 15, 5⟩,
  ⟨2, 674, 31, 5⟩,
  ⟨2, 674, 15, 7⟩,
  ⟨2, 674, 31, 7⟩,
  ⟨2, 674, 31, 9⟩,
  ⟨2, 678, 15, 1⟩,
  ⟨2, 678, 31, 1⟩,
  ⟨2, 678, 15, 2⟩,
  ⟨2, 678, 31, 2⟩,
  ⟨2, 678, 15, 5⟩,
  ⟨2, 678, 31, 5⟩,
  ⟨2, 678, 15, 7⟩,
  ⟨2, 678, 31, 7⟩,
  ⟨2, 678, 31, 9⟩,
  ⟨2, 682, 31, 1⟩,
  ⟨2, 682, 31, 3⟩,
  ⟨2, 682, 31, 5⟩,
  ⟨2, 682, 31, 7⟩,
  ⟨2, 682, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block075
end

/- EN.Certificate.ReplayGluingRows.Block076.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block076


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 706, 31, 1⟩,
  ⟨2, 706, 31, 6⟩,
  ⟨2, 706, 31, 7⟩,
  ⟨2, 706, 31, 9⟩,
  ⟨2, 710, 31, 1⟩,
  ⟨2, 710, 31, 2⟩,
  ⟨2, 710, 31, 6⟩,
  ⟨2, 710, 31, 7⟩,
  ⟨2, 710, 31, 9⟩,
  ⟨2, 714, 31, 1⟩,
  ⟨2, 714, 31, 3⟩,
  ⟨2, 714, 31, 6⟩,
  ⟨2, 714, 31, 7⟩,
  ⟨2, 714, 31, 9⟩,
  ⟨2, 738, 31, 1⟩,
  ⟨2, 738, 31, 5⟩,
  ⟨2, 738, 31, 6⟩,
  ⟨2, 738, 31, 7⟩,
  ⟨2, 738, 31, 9⟩,
  ⟨2, 746, 31, 1⟩,
  ⟨2, 746, 31, 3⟩,
  ⟨2, 746, 31, 5⟩,
  ⟨2, 746, 31, 6⟩,
  ⟨2, 746, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block076
end

/- EN.Certificate.ReplayGluingRows.Block077.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block077


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 22, 15, 1⟩,
  ⟨1, 22, 15, 2⟩,
  ⟨1, 22, 15, 4⟩,
  ⟨1, 50, 15, 1⟩,
  ⟨1, 50, 15, 4⟩,
  ⟨1, 50, 15, 5⟩,
  ⟨1, 54, 15, 1⟩,
  ⟨1, 54, 15, 2⟩,
  ⟨1, 54, 15, 4⟩,
  ⟨1, 54, 15, 5⟩,
  ⟨2, 746, 31, 9⟩,
  ⟨2, 930, 31, 1⟩,
  ⟨2, 930, 31, 5⟩,
  ⟨2, 930, 31, 7⟩,
  ⟨2, 930, 31, 8⟩,
  ⟨2, 930, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block077
end

/- EN.Certificate.ReplayGluingRows.Block081.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block081


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 28, 11, 2⟩,
  ⟨1, 28, 11, 4⟩,
  ⟨2, 60, 11, 2⟩,
  ⟨2, 60, 27, 2⟩,
  ⟨2, 60, 27, 3⟩,
  ⟨2, 60, 11, 5⟩,
  ⟨2, 60, 27, 5⟩,
  ⟨2, 116, 11, 2⟩,
  ⟨2, 116, 27, 2⟩,
  ⟨2, 116, 11, 5⟩,
  ⟨2, 116, 27, 5⟩,
  ⟨2, 116, 27, 6⟩,
  ⟨2, 124, 27, 2⟩,
  ⟨2, 124, 27, 5⟩,
  ⟨2, 216, 19, 3⟩,
  ⟨2, 216, 19, 6⟩,
  ⟨2, 564, 11, 2⟩,
  ⟨2, 564, 27, 2⟩,
  ⟨2, 564, 11, 5⟩,
  ⟨2, 564, 27, 5⟩,
  ⟨2, 564, 27, 9⟩,
  ⟨2, 568, 27, 3⟩,
  ⟨2, 568, 27, 5⟩,
  ⟨2, 568, 27, 9⟩,
  ⟨2, 572, 27, 2⟩,
  ⟨2, 572, 27, 3⟩,
  ⟨2, 572, 27, 5⟩,
  ⟨2, 572, 27, 9⟩,
  ⟨2, 628, 27, 2⟩,
  ⟨2, 628, 27, 5⟩,
  ⟨2, 628, 27, 6⟩,
  ⟨2, 628, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block081
end

/- EN.Certificate.ReplayGluingRows.Block088.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block088


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 28, 15, 2⟩,
  ⟨1, 28, 15, 3⟩,
  ⟨1, 28, 15, 4⟩,
  ⟨1, 44, 15, 2⟩,
  ⟨1, 44, 15, 3⟩,
  ⟨1, 44, 15, 5⟩,
  ⟨1, 60, 15, 2⟩,
  ⟨1, 60, 15, 3⟩,
  ⟨1, 60, 15, 4⟩,
  ⟨1, 60, 15, 5⟩,
  ⟨2, 60, 15, 2⟩,
  ⟨2, 60, 31, 2⟩,
  ⟨2, 60, 31, 3⟩,
  ⟨2, 60, 15, 4⟩,
  ⟨2, 60, 31, 4⟩,
  ⟨2, 60, 15, 5⟩,
  ⟨2, 60, 31, 5⟩,
  ⟨2, 116, 15, 2⟩,
  ⟨2, 116, 31, 2⟩,
  ⟨2, 116, 15, 4⟩,
  ⟨2, 116, 31, 4⟩,
  ⟨2, 116, 15, 5⟩,
  ⟨2, 116, 31, 5⟩,
  ⟨2, 116, 31, 6⟩,
  ⟨2, 124, 31, 2⟩,
  ⟨2, 124, 31, 4⟩,
  ⟨2, 124, 31, 5⟩,
  ⟨2, 156, 15, 2⟩,
  ⟨2, 156, 31, 2⟩,
  ⟨2, 156, 31, 3⟩,
  ⟨2, 156, 15, 4⟩,
  ⟨2, 156, 31, 4⟩,
  ⟨2, 156, 15, 7⟩,
  ⟨2, 156, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block088
end
