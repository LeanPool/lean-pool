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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 38. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block038.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block038


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 52, 15, 2⟩,
  ⟨1, 52, 15, 4⟩,
  ⟨1, 52, 15, 5⟩,
  ⟨2, 236, 31, 5⟩,
  ⟨2, 236, 31, 6⟩,
  ⟨2, 236, 31, 7⟩,
  ⟨2, 420, 15, 2⟩,
  ⟨2, 420, 31, 2⟩,
  ⟨2, 420, 15, 5⟩,
  ⟨2, 420, 31, 5⟩,
  ⟨2, 420, 15, 7⟩,
  ⟨2, 420, 31, 7⟩,
  ⟨2, 420, 31, 8⟩,
  ⟨2, 424, 31, 3⟩,
  ⟨2, 424, 31, 5⟩,
  ⟨2, 424, 31, 7⟩,
  ⟨2, 424, 31, 8⟩,
  ⟨2, 428, 31, 2⟩,
  ⟨2, 428, 31, 3⟩,
  ⟨2, 428, 31, 5⟩,
  ⟨2, 428, 31, 7⟩,
  ⟨2, 428, 31, 8⟩,
  ⟨2, 484, 31, 2⟩,
  ⟨2, 484, 31, 5⟩,
  ⟨2, 484, 31, 6⟩,
  ⟨2, 484, 31, 7⟩,
  ⟨2, 484, 31, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block038
end

/- EN.Certificate.ReplayGluingRows.Block039.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block039


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 52, 15, 2⟩,
  ⟨1, 52, 15, 4⟩,
  ⟨1, 52, 15, 5⟩,
  ⟨2, 492, 31, 2⟩,
  ⟨2, 492, 31, 5⟩,
  ⟨2, 492, 31, 7⟩,
  ⟨2, 676, 15, 2⟩,
  ⟨2, 676, 31, 2⟩,
  ⟨2, 676, 15, 5⟩,
  ⟨2, 676, 31, 5⟩,
  ⟨2, 676, 15, 7⟩,
  ⟨2, 676, 31, 7⟩,
  ⟨2, 676, 31, 9⟩,
  ⟨2, 680, 31, 3⟩,
  ⟨2, 680, 31, 5⟩,
  ⟨2, 680, 31, 7⟩,
  ⟨2, 680, 31, 9⟩,
  ⟨2, 684, 31, 2⟩,
  ⟨2, 684, 31, 3⟩,
  ⟨2, 684, 31, 5⟩,
  ⟨2, 684, 31, 7⟩,
  ⟨2, 684, 31, 9⟩,
  ⟨2, 708, 31, 2⟩,
  ⟨2, 708, 31, 6⟩,
  ⟨2, 708, 31, 7⟩,
  ⟨2, 708, 31, 9⟩,
  ⟨2, 712, 31, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block039
end

/- EN.Certificate.ReplayGluingRows.Block040.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block040


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 52, 15, 2⟩,
  ⟨1, 52, 15, 4⟩,
  ⟨1, 52, 15, 5⟩,
  ⟨2, 712, 31, 6⟩,
  ⟨2, 712, 31, 7⟩,
  ⟨2, 712, 31, 9⟩,
  ⟨2, 716, 31, 2⟩,
  ⟨2, 716, 31, 3⟩,
  ⟨2, 716, 31, 6⟩,
  ⟨2, 716, 31, 7⟩,
  ⟨2, 716, 31, 9⟩,
  ⟨2, 740, 31, 2⟩,
  ⟨2, 740, 31, 5⟩,
  ⟨2, 740, 31, 6⟩,
  ⟨2, 740, 31, 7⟩,
  ⟨2, 740, 31, 9⟩,
  ⟨2, 744, 31, 3⟩,
  ⟨2, 744, 31, 5⟩,
  ⟨2, 744, 31, 6⟩,
  ⟨2, 744, 31, 7⟩,
  ⟨2, 744, 31, 9⟩,
  ⟨2, 932, 31, 2⟩,
  ⟨2, 932, 31, 5⟩,
  ⟨2, 932, 31, 7⟩,
  ⟨2, 932, 31, 8⟩,
  ⟨2, 932, 31, 9⟩,
  ⟨2, 936, 31, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block040
end

/- EN.Certificate.ReplayGluingRows.Block041.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block041


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 52, 15, 2⟩,
  ⟨1, 52, 15, 4⟩,
  ⟨1, 52, 15, 5⟩,
  ⟨2, 936, 31, 5⟩,
  ⟨2, 936, 31, 7⟩,
  ⟨2, 936, 31, 8⟩,
  ⟨2, 936, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block041
end

/- EN.Certificate.ReplayGluingRows.Block051.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block051


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 37, 13, 2⟩,
  ⟨1, 37, 13, 5⟩,
  ⟨2, 141, 13, 2⟩,
  ⟨2, 141, 29, 2⟩,
  ⟨2, 141, 29, 3⟩,
  ⟨2, 141, 13, 7⟩,
  ⟨2, 141, 29, 7⟩,
  ⟨2, 197, 13, 2⟩,
  ⟨2, 197, 13, 7⟩,
  ⟨2, 389, 13, 2⟩,
  ⟨2, 389, 29, 2⟩,
  ⟨2, 389, 13, 7⟩,
  ⟨2, 389, 29, 7⟩,
  ⟨2, 389, 29, 8⟩,
  ⟨2, 397, 29, 2⟩,
  ⟨2, 397, 29, 7⟩,
  ⟨2, 645, 13, 2⟩,
  ⟨2, 645, 29, 2⟩,
  ⟨2, 645, 13, 7⟩,
  ⟨2, 645, 29, 7⟩,
  ⟨2, 645, 29, 9⟩,
  ⟨2, 649, 29, 3⟩,
  ⟨2, 649, 29, 7⟩,
  ⟨2, 649, 29, 9⟩,
  ⟨2, 653, 29, 2⟩,
  ⟨2, 653, 29, 3⟩,
  ⟨2, 653, 29, 7⟩,
  ⟨2, 653, 29, 9⟩,
  ⟨2, 901, 29, 2⟩,
  ⟨2, 901, 29, 7⟩,
  ⟨2, 901, 29, 8⟩,
  ⟨2, 901, 29, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block051
end

/- EN.Certificate.ReplayGluingRows.Block052.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block052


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
  ⟨2, 141, 15, 0⟩,
  ⟨2, 141, 31, 0⟩,
  ⟨2, 141, 15, 2⟩,
  ⟨2, 141, 31, 2⟩,
  ⟨2, 141, 31, 3⟩,
  ⟨2, 141, 15, 7⟩,
  ⟨2, 141, 31, 7⟩,
  ⟨2, 169, 15, 0⟩,
  ⟨2, 169, 31, 0⟩,
  ⟨2, 169, 31, 3⟩,
  ⟨2, 169, 15, 5⟩,
  ⟨2, 169, 31, 5⟩,
  ⟨2, 169, 15, 7⟩,
  ⟨2, 169, 31, 7⟩,
  ⟨2, 173, 15, 0⟩,
  ⟨2, 173, 31, 0⟩,
  ⟨2, 173, 15, 2⟩,
  ⟨2, 173, 31, 2⟩,
  ⟨2, 173, 31, 3⟩,
  ⟨2, 173, 15, 5⟩,
  ⟨2, 173, 31, 5⟩,
  ⟨2, 173, 15, 7⟩,
  ⟨2, 173, 31, 7⟩,
  ⟨2, 197, 15, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block052
end

/- EN.Certificate.ReplayGluingRows.Block053.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block053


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
  ⟨2, 197, 31, 0⟩,
  ⟨2, 197, 15, 2⟩,
  ⟨2, 197, 31, 2⟩,
  ⟨2, 197, 31, 6⟩,
  ⟨2, 197, 15, 7⟩,
  ⟨2, 197, 31, 7⟩,
  ⟨2, 205, 31, 0⟩,
  ⟨2, 205, 31, 2⟩,
  ⟨2, 205, 31, 3⟩,
  ⟨2, 205, 31, 6⟩,
  ⟨2, 205, 31, 7⟩,
  ⟨2, 225, 15, 0⟩,
  ⟨2, 225, 31, 0⟩,
  ⟨2, 225, 15, 5⟩,
  ⟨2, 225, 31, 5⟩,
  ⟨2, 225, 31, 6⟩,
  ⟨2, 225, 15, 7⟩,
  ⟨2, 225, 31, 7⟩,
  ⟨2, 229, 15, 0⟩,
  ⟨2, 229, 31, 0⟩,
  ⟨2, 229, 15, 2⟩,
  ⟨2, 229, 31, 2⟩,
  ⟨2, 229, 15, 5⟩,
  ⟨2, 229, 31, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block053
end

/- EN.Certificate.ReplayGluingRows.Block054.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block054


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
  ⟨2, 229, 31, 6⟩,
  ⟨2, 229, 15, 7⟩,
  ⟨2, 229, 31, 7⟩,
  ⟨2, 233, 31, 0⟩,
  ⟨2, 233, 31, 3⟩,
  ⟨2, 233, 31, 5⟩,
  ⟨2, 233, 31, 6⟩,
  ⟨2, 233, 31, 7⟩,
  ⟨2, 389, 15, 0⟩,
  ⟨2, 389, 31, 0⟩,
  ⟨2, 389, 15, 2⟩,
  ⟨2, 389, 31, 2⟩,
  ⟨2, 389, 15, 7⟩,
  ⟨2, 389, 31, 7⟩,
  ⟨2, 389, 31, 8⟩,
  ⟨2, 397, 31, 0⟩,
  ⟨2, 397, 31, 2⟩,
  ⟨2, 397, 31, 7⟩,
  ⟨2, 417, 15, 0⟩,
  ⟨2, 417, 31, 0⟩,
  ⟨2, 417, 15, 5⟩,
  ⟨2, 417, 31, 5⟩,
  ⟨2, 417, 15, 7⟩,
  ⟨2, 417, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block054
end

/- EN.Certificate.ReplayGluingRows.Block055.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block055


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
  ⟨2, 417, 31, 8⟩,
  ⟨2, 421, 15, 0⟩,
  ⟨2, 421, 31, 0⟩,
  ⟨2, 421, 15, 2⟩,
  ⟨2, 421, 31, 2⟩,
  ⟨2, 421, 15, 5⟩,
  ⟨2, 421, 31, 5⟩,
  ⟨2, 421, 15, 7⟩,
  ⟨2, 421, 31, 7⟩,
  ⟨2, 421, 31, 8⟩,
  ⟨2, 425, 31, 0⟩,
  ⟨2, 425, 31, 3⟩,
  ⟨2, 425, 31, 5⟩,
  ⟨2, 425, 31, 7⟩,
  ⟨2, 425, 31, 8⟩,
  ⟨2, 429, 31, 0⟩,
  ⟨2, 429, 31, 2⟩,
  ⟨2, 429, 31, 3⟩,
  ⟨2, 429, 31, 5⟩,
  ⟨2, 429, 31, 7⟩,
  ⟨2, 429, 31, 8⟩,
  ⟨2, 481, 31, 0⟩,
  ⟨2, 481, 31, 5⟩,
  ⟨2, 481, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block055
end

/- EN.Certificate.ReplayGluingRows.Block056.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block056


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
  ⟨2, 485, 31, 0⟩,
  ⟨2, 485, 31, 2⟩,
  ⟨2, 485, 31, 5⟩,
  ⟨2, 485, 31, 6⟩,
  ⟨2, 485, 31, 7⟩,
  ⟨2, 485, 31, 8⟩,
  ⟨2, 645, 15, 0⟩,
  ⟨2, 645, 31, 0⟩,
  ⟨2, 645, 15, 2⟩,
  ⟨2, 645, 31, 2⟩,
  ⟨2, 645, 15, 7⟩,
  ⟨2, 645, 31, 7⟩,
  ⟨2, 645, 31, 9⟩,
  ⟨2, 649, 31, 0⟩,
  ⟨2, 649, 31, 3⟩,
  ⟨2, 649, 31, 7⟩,
  ⟨2, 649, 31, 9⟩,
  ⟨2, 653, 31, 0⟩,
  ⟨2, 653, 31, 2⟩,
  ⟨2, 653, 31, 3⟩,
  ⟨2, 653, 31, 7⟩,
  ⟨2, 653, 31, 9⟩,
  ⟨2, 673, 15, 0⟩,
  ⟨2, 673, 31, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block056
end

/- EN.Certificate.ReplayGluingRows.Block057.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block057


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
  ⟨2, 673, 15, 5⟩,
  ⟨2, 673, 31, 5⟩,
  ⟨2, 673, 15, 7⟩,
  ⟨2, 673, 31, 7⟩,
  ⟨2, 673, 31, 9⟩,
  ⟨2, 677, 15, 0⟩,
  ⟨2, 677, 31, 0⟩,
  ⟨2, 677, 15, 2⟩,
  ⟨2, 677, 31, 2⟩,
  ⟨2, 677, 15, 5⟩,
  ⟨2, 677, 31, 5⟩,
  ⟨2, 677, 15, 7⟩,
  ⟨2, 677, 31, 7⟩,
  ⟨2, 677, 31, 9⟩,
  ⟨2, 681, 31, 0⟩,
  ⟨2, 681, 31, 3⟩,
  ⟨2, 681, 31, 5⟩,
  ⟨2, 681, 31, 7⟩,
  ⟨2, 681, 31, 9⟩,
  ⟨2, 705, 31, 0⟩,
  ⟨2, 705, 31, 6⟩,
  ⟨2, 705, 31, 7⟩,
  ⟨2, 705, 31, 9⟩,
  ⟨2, 709, 31, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block057
end

/- EN.Certificate.ReplayGluingRows.Block058.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block058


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
  ⟨2, 709, 31, 2⟩,
  ⟨2, 709, 31, 6⟩,
  ⟨2, 709, 31, 7⟩,
  ⟨2, 709, 31, 9⟩,
  ⟨2, 713, 31, 0⟩,
  ⟨2, 713, 31, 3⟩,
  ⟨2, 713, 31, 6⟩,
  ⟨2, 713, 31, 7⟩,
  ⟨2, 713, 31, 9⟩,
  ⟨2, 737, 31, 0⟩,
  ⟨2, 737, 31, 5⟩,
  ⟨2, 737, 31, 6⟩,
  ⟨2, 737, 31, 7⟩,
  ⟨2, 737, 31, 9⟩,
  ⟨2, 901, 31, 0⟩,
  ⟨2, 901, 31, 2⟩,
  ⟨2, 901, 31, 7⟩,
  ⟨2, 901, 31, 8⟩,
  ⟨2, 901, 31, 9⟩,
  ⟨2, 929, 31, 0⟩,
  ⟨2, 929, 31, 5⟩,
  ⟨2, 929, 31, 7⟩,
  ⟨2, 929, 31, 8⟩,
  ⟨2, 929, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block058
end
