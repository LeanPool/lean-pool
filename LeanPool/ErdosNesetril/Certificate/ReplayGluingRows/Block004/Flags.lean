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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 4. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block004.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block004


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 7, 3, 0⟩,
  ⟨2, 7, 7, 0⟩,
  ⟨2, 7, 15, 0⟩,
  ⟨2, 7, 7, 1⟩,
  ⟨2, 7, 15, 1⟩,
  ⟨2, 13, 3, 0⟩,
  ⟨2, 13, 7, 0⟩,
  ⟨2, 13, 11, 0⟩,
  ⟨2, 13, 15, 0⟩,
  ⟨2, 13, 11, 2⟩,
  ⟨2, 13, 15, 2⟩,
  ⟨2, 13, 7, 3⟩,
  ⟨2, 13, 15, 3⟩,
  ⟨2, 15, 7, 0⟩,
  ⟨2, 15, 15, 0⟩,
  ⟨2, 15, 7, 1⟩,
  ⟨2, 15, 15, 1⟩,
  ⟨2, 15, 15, 2⟩,
  ⟨2, 15, 7, 3⟩,
  ⟨2, 15, 15, 3⟩,
  ⟨2, 25, 3, 0⟩,
  ⟨2, 25, 7, 0⟩,
  ⟨2, 25, 15, 0⟩,
  ⟨2, 25, 7, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block004
end

/- EN.Certificate.ReplayGluingRows.Block005.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block005


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 25, 15, 3⟩,
  ⟨2, 27, 7, 0⟩,
  ⟨2, 27, 15, 0⟩,
  ⟨2, 27, 7, 1⟩,
  ⟨2, 27, 15, 1⟩,
  ⟨2, 27, 7, 3⟩,
  ⟨2, 27, 15, 3⟩,
  ⟨2, 27, 15, 4⟩,
  ⟨2, 35, 3, 0⟩,
  ⟨2, 35, 7, 0⟩,
  ⟨2, 35, 15, 0⟩,
  ⟨2, 35, 7, 1⟩,
  ⟨2, 35, 15, 1⟩,
  ⟨2, 35, 15, 5⟩,
  ⟨2, 39, 15, 0⟩,
  ⟨2, 39, 15, 1⟩,
  ⟨2, 39, 15, 5⟩,
  ⟨2, 41, 3, 0⟩,
  ⟨2, 41, 7, 0⟩,
  ⟨2, 41, 15, 0⟩,
  ⟨2, 41, 7, 3⟩,
  ⟨2, 41, 15, 3⟩,
  ⟨2, 41, 15, 5⟩,
  ⟨2, 43, 7, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block005
end

/- EN.Certificate.ReplayGluingRows.Block006.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block006


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨2, #[
  ⟨0, 1, 3, 0⟩,
  ⟨1, 3, 3, 0⟩,
  ⟨1, 3, 7, 0⟩,
  ⟨1, 3, 7, 1⟩,
  ⟨1, 5, 3, 0⟩,
  ⟨1, 5, 7, 0⟩,
  ⟨1, 5, 7, 2⟩,
  ⟨1, 7, 7, 0⟩,
  ⟨1, 7, 7, 1⟩,
  ⟨1, 7, 7, 2⟩,
  ⟨2, 43, 15, 0⟩,
  ⟨2, 43, 7, 1⟩,
  ⟨2, 43, 15, 1⟩,
  ⟨2, 43, 7, 3⟩,
  ⟨2, 43, 15, 3⟩,
  ⟨2, 43, 15, 5⟩,
  ⟨2, 45, 15, 0⟩,
  ⟨2, 45, 15, 2⟩,
  ⟨2, 45, 15, 3⟩,
  ⟨2, 45, 15, 5⟩,
  ⟨2, 57, 15, 0⟩,
  ⟨2, 57, 15, 3⟩,
  ⟨2, 57, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block006
end

/- EN.Certificate.ReplayGluingRows.Block009.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block009


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨2, #[
  ⟨1, 6, 7, 1⟩,
  ⟨1, 6, 7, 2⟩,
  ⟨2, 14, 7, 1⟩,
  ⟨2, 14, 15, 1⟩,
  ⟨2, 14, 15, 2⟩,
  ⟨2, 14, 7, 3⟩,
  ⟨2, 14, 15, 3⟩,
  ⟨2, 26, 7, 1⟩,
  ⟨2, 26, 15, 1⟩,
  ⟨2, 26, 7, 3⟩,
  ⟨2, 26, 15, 3⟩,
  ⟨2, 26, 15, 4⟩,
  ⟨2, 30, 15, 1⟩,
  ⟨2, 30, 15, 3⟩,
  ⟨2, 42, 7, 1⟩,
  ⟨2, 42, 15, 1⟩,
  ⟨2, 42, 7, 3⟩,
  ⟨2, 42, 15, 3⟩,
  ⟨2, 42, 15, 5⟩,
  ⟨2, 44, 15, 2⟩,
  ⟨2, 44, 15, 3⟩,
  ⟨2, 44, 15, 5⟩,
  ⟨2, 46, 15, 1⟩,
  ⟨2, 46, 15, 2⟩,
  ⟨2, 46, 15, 3⟩,
  ⟨2, 46, 15, 5⟩,
  ⟨2, 58, 15, 1⟩,
  ⟨2, 58, 15, 3⟩,
  ⟨2, 58, 15, 4⟩,
  ⟨2, 58, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block009
end

/- EN.Certificate.ReplayGluingRows.Block011.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block011


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 7, 9, 2⟩,
  ⟨2, 15, 9, 2⟩,
  ⟨2, 15, 25, 2⟩,
  ⟨2, 43, 17, 3⟩,
  ⟨2, 139, 17, 3⟩,
  ⟨2, 519, 9, 2⟩,
  ⟨2, 519, 25, 2⟩,
  ⟨2, 519, 25, 9⟩,
  ⟨2, 527, 25, 2⟩,
  ⟨2, 527, 25, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block011
end

/- EN.Certificate.ReplayGluingRows.Block016.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block016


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
  ⟨2, 15, 7, 0⟩,
  ⟨2, 15, 15, 0⟩,
  ⟨2, 15, 31, 0⟩,
  ⟨2, 15, 7, 1⟩,
  ⟨2, 15, 15, 1⟩,
  ⟨2, 15, 31, 1⟩,
  ⟨2, 15, 15, 2⟩,
  ⟨2, 15, 31, 2⟩,
  ⟨2, 43, 7, 0⟩,
  ⟨2, 43, 15, 0⟩,
  ⟨2, 43, 23, 0⟩,
  ⟨2, 43, 31, 0⟩,
  ⟨2, 43, 7, 1⟩,
  ⟨2, 43, 15, 1⟩,
  ⟨2, 43, 23, 1⟩,
  ⟨2, 43, 31, 1⟩,
  ⟨2, 43, 23, 3⟩,
  ⟨2, 43, 31, 3⟩,
  ⟨2, 43, 15, 5⟩,
  ⟨2, 43, 31, 5⟩,
  ⟨2, 47, 15, 0⟩,
  ⟨2, 47, 31, 0⟩,
  ⟨2, 47, 15, 1⟩,
  ⟨2, 47, 31, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block016
end

/- EN.Certificate.ReplayGluingRows.Block017.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block017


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
  ⟨2, 47, 15, 2⟩,
  ⟨2, 47, 31, 2⟩,
  ⟨2, 47, 31, 3⟩,
  ⟨2, 47, 15, 5⟩,
  ⟨2, 47, 31, 5⟩,
  ⟨2, 99, 7, 0⟩,
  ⟨2, 99, 15, 0⟩,
  ⟨2, 99, 31, 0⟩,
  ⟨2, 99, 7, 1⟩,
  ⟨2, 99, 15, 1⟩,
  ⟨2, 99, 31, 1⟩,
  ⟨2, 99, 15, 5⟩,
  ⟨2, 99, 31, 5⟩,
  ⟨2, 103, 15, 0⟩,
  ⟨2, 103, 31, 0⟩,
  ⟨2, 103, 15, 1⟩,
  ⟨2, 103, 31, 1⟩,
  ⟨2, 103, 15, 2⟩,
  ⟨2, 103, 31, 2⟩,
  ⟨2, 103, 15, 5⟩,
  ⟨2, 103, 31, 5⟩,
  ⟨2, 103, 31, 6⟩,
  ⟨2, 139, 7, 0⟩,
  ⟨2, 139, 15, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block017
end

/- EN.Certificate.ReplayGluingRows.Block018.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block018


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
  ⟨2, 139, 23, 0⟩,
  ⟨2, 139, 31, 0⟩,
  ⟨2, 139, 7, 1⟩,
  ⟨2, 139, 15, 1⟩,
  ⟨2, 139, 23, 1⟩,
  ⟨2, 139, 31, 1⟩,
  ⟨2, 139, 23, 3⟩,
  ⟨2, 139, 31, 3⟩,
  ⟨2, 139, 15, 7⟩,
  ⟨2, 139, 31, 7⟩,
  ⟨2, 143, 15, 0⟩,
  ⟨2, 143, 31, 0⟩,
  ⟨2, 143, 15, 1⟩,
  ⟨2, 143, 31, 1⟩,
  ⟨2, 143, 15, 2⟩,
  ⟨2, 143, 31, 2⟩,
  ⟨2, 143, 31, 3⟩,
  ⟨2, 143, 15, 7⟩,
  ⟨2, 143, 31, 7⟩,
  ⟨2, 171, 15, 0⟩,
  ⟨2, 171, 31, 0⟩,
  ⟨2, 171, 15, 1⟩,
  ⟨2, 171, 31, 1⟩,
  ⟨2, 171, 31, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block018
end

/- EN.Certificate.ReplayGluingRows.Block019.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block019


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
  ⟨2, 171, 15, 5⟩,
  ⟨2, 171, 31, 5⟩,
  ⟨2, 171, 15, 7⟩,
  ⟨2, 171, 31, 7⟩,
  ⟨2, 195, 7, 0⟩,
  ⟨2, 195, 15, 0⟩,
  ⟨2, 195, 23, 0⟩,
  ⟨2, 195, 31, 0⟩,
  ⟨2, 195, 7, 1⟩,
  ⟨2, 195, 15, 1⟩,
  ⟨2, 195, 23, 1⟩,
  ⟨2, 195, 31, 1⟩,
  ⟨2, 195, 23, 6⟩,
  ⟨2, 195, 31, 6⟩,
  ⟨2, 195, 15, 7⟩,
  ⟨2, 195, 31, 7⟩,
  ⟨2, 199, 15, 0⟩,
  ⟨2, 199, 31, 0⟩,
  ⟨2, 199, 15, 1⟩,
  ⟨2, 199, 31, 1⟩,
  ⟨2, 199, 15, 2⟩,
  ⟨2, 199, 31, 2⟩,
  ⟨2, 199, 31, 6⟩,
  ⟨2, 199, 15, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block019
end

/- EN.Certificate.ReplayGluingRows.Block020.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block020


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
  ⟨2, 199, 31, 7⟩,
  ⟨2, 203, 23, 0⟩,
  ⟨2, 203, 31, 0⟩,
  ⟨2, 203, 23, 1⟩,
  ⟨2, 203, 31, 1⟩,
  ⟨2, 203, 23, 3⟩,
  ⟨2, 203, 31, 3⟩,
  ⟨2, 203, 23, 6⟩,
  ⟨2, 203, 31, 6⟩,
  ⟨2, 203, 31, 7⟩,
  ⟨2, 227, 15, 0⟩,
  ⟨2, 227, 31, 0⟩,
  ⟨2, 227, 15, 1⟩,
  ⟨2, 227, 31, 1⟩,
  ⟨2, 227, 15, 5⟩,
  ⟨2, 227, 31, 5⟩,
  ⟨2, 227, 31, 6⟩,
  ⟨2, 227, 15, 7⟩,
  ⟨2, 227, 31, 7⟩,
  ⟨2, 235, 31, 0⟩,
  ⟨2, 235, 31, 1⟩,
  ⟨2, 235, 31, 3⟩,
  ⟨2, 235, 31, 5⟩,
  ⟨2, 235, 31, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block020
end

/- EN.Certificate.ReplayGluingRows.Block021.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block021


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
  ⟨2, 235, 31, 7⟩,
  ⟨2, 387, 7, 0⟩,
  ⟨2, 387, 15, 0⟩,
  ⟨2, 387, 31, 0⟩,
  ⟨2, 387, 7, 1⟩,
  ⟨2, 387, 15, 1⟩,
  ⟨2, 387, 31, 1⟩,
  ⟨2, 387, 15, 7⟩,
  ⟨2, 387, 31, 7⟩,
  ⟨2, 391, 15, 0⟩,
  ⟨2, 391, 31, 0⟩,
  ⟨2, 391, 15, 1⟩,
  ⟨2, 391, 31, 1⟩,
  ⟨2, 391, 15, 2⟩,
  ⟨2, 391, 31, 2⟩,
  ⟨2, 391, 15, 7⟩,
  ⟨2, 391, 31, 7⟩,
  ⟨2, 391, 31, 8⟩,
  ⟨2, 419, 15, 0⟩,
  ⟨2, 419, 31, 0⟩,
  ⟨2, 419, 15, 1⟩,
  ⟨2, 419, 31, 1⟩,
  ⟨2, 419, 15, 5⟩,
  ⟨2, 419, 31, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block021
end

/- EN.Certificate.ReplayGluingRows.Block022.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block022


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
  ⟨2, 419, 15, 7⟩,
  ⟨2, 419, 31, 7⟩,
  ⟨2, 419, 31, 8⟩,
  ⟨2, 427, 31, 0⟩,
  ⟨2, 427, 31, 1⟩,
  ⟨2, 427, 31, 3⟩,
  ⟨2, 427, 31, 5⟩,
  ⟨2, 427, 31, 7⟩,
  ⟨2, 427, 31, 8⟩,
  ⟨2, 483, 31, 0⟩,
  ⟨2, 483, 31, 1⟩,
  ⟨2, 483, 31, 5⟩,
  ⟨2, 483, 31, 7⟩,
  ⟨2, 519, 7, 0⟩,
  ⟨2, 519, 15, 0⟩,
  ⟨2, 519, 31, 0⟩,
  ⟨2, 519, 7, 1⟩,
  ⟨2, 519, 15, 1⟩,
  ⟨2, 519, 31, 1⟩,
  ⟨2, 519, 15, 2⟩,
  ⟨2, 519, 31, 2⟩,
  ⟨2, 519, 31, 9⟩,
  ⟨2, 527, 31, 0⟩,
  ⟨2, 527, 31, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block022
end
