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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 140. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block140.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block140


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 523, 31, 0⟩,
  ⟨1, 523, 31, 1⟩,
  ⟨1, 523, 31, 3⟩,
  ⟨1, 523, 31, 9⟩,
  ⟨1, 579, 31, 0⟩,
  ⟨1, 579, 31, 1⟩,
  ⟨1, 579, 31, 6⟩,
  ⟨1, 579, 31, 9⟩,
  ⟨1, 587, 31, 0⟩,
  ⟨1, 587, 31, 1⟩,
  ⟨1, 587, 31, 3⟩,
  ⟨1, 587, 31, 6⟩,
  ⟨1, 587, 31, 9⟩,
  ⟨1, 771, 31, 0⟩,
  ⟨1, 771, 31, 1⟩,
  ⟨1, 771, 31, 8⟩,
  ⟨1, 771, 31, 9⟩,
  ⟨1, 779, 31, 0⟩,
  ⟨1, 779, 31, 1⟩,
  ⟨1, 779, 31, 3⟩,
  ⟨1, 779, 31, 8⟩,
  ⟨1, 779, 31, 9⟩,
  ⟨1, 835, 31, 0⟩,
  ⟨1, 835, 31, 1⟩,
  ⟨1, 835, 31, 6⟩,
  ⟨1, 835, 31, 8⟩,
  ⟨1, 835, 31, 9⟩,
  ⟨1, 843, 31, 0⟩,
  ⟨1, 843, 31, 1⟩,
  ⟨1, 843, 31, 3⟩,
  ⟨1, 843, 31, 6⟩,
  ⟨1, 843, 31, 8⟩,
  ⟨1, 843, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block140
end

/- EN.Certificate.ReplayGluingRows.Block145.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block145


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 332, 23, 3⟩,
  ⟨1, 332, 23, 6⟩,
  ⟨1, 332, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block145
end

/- EN.Certificate.ReplayGluingRows.Block148.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block148


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 332, 31, 2⟩,
  ⟨1, 332, 31, 3⟩,
  ⟨1, 332, 31, 6⟩,
  ⟨1, 332, 31, 8⟩,
  ⟨1, 836, 31, 2⟩,
  ⟨1, 836, 31, 6⟩,
  ⟨1, 836, 31, 8⟩,
  ⟨1, 836, 31, 9⟩,
  ⟨1, 844, 31, 2⟩,
  ⟨1, 844, 31, 3⟩,
  ⟨1, 844, 31, 6⟩,
  ⟨1, 844, 31, 8⟩,
  ⟨1, 844, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block148
end

/- EN.Certificate.ReplayGluingRows.Block155.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block155


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 269, 23, 0⟩,
  ⟨1, 269, 23, 3⟩,
  ⟨1, 269, 23, 8⟩,
  ⟨1, 325, 23, 0⟩,
  ⟨1, 325, 23, 6⟩,
  ⟨1, 325, 23, 8⟩,
  ⟨1, 333, 23, 0⟩,
  ⟨1, 333, 23, 3⟩,
  ⟨1, 333, 23, 6⟩,
  ⟨1, 333, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block155
end

/- EN.Certificate.ReplayGluingRows.Block157.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block157


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 269, 31, 0⟩,
  ⟨1, 269, 31, 2⟩,
  ⟨1, 269, 31, 3⟩,
  ⟨1, 269, 31, 8⟩,
  ⟨1, 325, 31, 0⟩,
  ⟨1, 325, 31, 2⟩,
  ⟨1, 325, 31, 6⟩,
  ⟨1, 325, 31, 8⟩,
  ⟨1, 333, 31, 0⟩,
  ⟨1, 333, 31, 2⟩,
  ⟨1, 333, 31, 3⟩,
  ⟨1, 333, 31, 6⟩,
  ⟨1, 333, 31, 8⟩,
  ⟨1, 773, 31, 0⟩,
  ⟨1, 773, 31, 2⟩,
  ⟨1, 773, 31, 8⟩,
  ⟨1, 773, 31, 9⟩,
  ⟨1, 781, 31, 0⟩,
  ⟨1, 781, 31, 2⟩,
  ⟨1, 781, 31, 3⟩,
  ⟨1, 781, 31, 8⟩,
  ⟨1, 781, 31, 9⟩,
  ⟨1, 837, 31, 0⟩,
  ⟨1, 837, 31, 2⟩,
  ⟨1, 837, 31, 6⟩,
  ⟨1, 837, 31, 8⟩,
  ⟨1, 837, 31, 9⟩,
  ⟨1, 845, 31, 0⟩,
  ⟨1, 845, 31, 2⟩,
  ⟨1, 845, 31, 3⟩,
  ⟨1, 845, 31, 6⟩,
  ⟨1, 845, 31, 8⟩,
  ⟨1, 845, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block157
end

/- EN.Certificate.ReplayGluingRows.Block164.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block164


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 78, 23, 1⟩,
  ⟨1, 78, 23, 3⟩,
  ⟨1, 78, 23, 6⟩,
  ⟨1, 326, 23, 1⟩,
  ⟨1, 326, 23, 6⟩,
  ⟨1, 326, 23, 8⟩,
  ⟨1, 334, 23, 1⟩,
  ⟨1, 334, 23, 3⟩,
  ⟨1, 334, 23, 6⟩,
  ⟨1, 334, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block164
end

/- EN.Certificate.ReplayGluingRows.Block166.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block166


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 78, 31, 1⟩,
  ⟨1, 78, 31, 2⟩,
  ⟨1, 78, 31, 3⟩,
  ⟨1, 78, 31, 6⟩,
  ⟨1, 326, 31, 1⟩,
  ⟨1, 326, 31, 2⟩,
  ⟨1, 326, 31, 6⟩,
  ⟨1, 326, 31, 8⟩,
  ⟨1, 334, 31, 1⟩,
  ⟨1, 334, 31, 2⟩,
  ⟨1, 334, 31, 3⟩,
  ⟨1, 334, 31, 6⟩,
  ⟨1, 334, 31, 8⟩,
  ⟨1, 582, 31, 1⟩,
  ⟨1, 582, 31, 2⟩,
  ⟨1, 582, 31, 6⟩,
  ⟨1, 582, 31, 9⟩,
  ⟨1, 590, 31, 1⟩,
  ⟨1, 590, 31, 2⟩,
  ⟨1, 590, 31, 3⟩,
  ⟨1, 590, 31, 6⟩,
  ⟨1, 590, 31, 9⟩,
  ⟨1, 838, 31, 1⟩,
  ⟨1, 838, 31, 2⟩,
  ⟨1, 838, 31, 6⟩,
  ⟨1, 838, 31, 8⟩,
  ⟨1, 838, 31, 9⟩,
  ⟨1, 846, 31, 1⟩,
  ⟨1, 846, 31, 2⟩,
  ⟨1, 846, 31, 3⟩,
  ⟨1, 846, 31, 6⟩,
  ⟨1, 846, 31, 8⟩,
  ⟨1, 846, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block166
end

/- EN.Certificate.ReplayGluingRows.Block173.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block173


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 600, 27, 3⟩,
  ⟨1, 600, 27, 6⟩,
  ⟨1, 600, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block173
end

/- EN.Certificate.ReplayGluingRows.Block174.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block174


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 600, 31, 3⟩,
  ⟨1, 600, 31, 4⟩,
  ⟨1, 600, 31, 6⟩,
  ⟨1, 600, 31, 9⟩,
  ⟨1, 792, 31, 3⟩,
  ⟨1, 792, 31, 4⟩,
  ⟨1, 792, 31, 8⟩,
  ⟨1, 792, 31, 9⟩,
  ⟨1, 856, 31, 3⟩,
  ⟨1, 856, 31, 4⟩,
  ⟨1, 856, 31, 6⟩,
  ⟨1, 856, 31, 8⟩,
  ⟨1, 856, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block174
end

/- EN.Certificate.ReplayGluingRows.Block182.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block182


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 537, 27, 0⟩,
  ⟨1, 537, 27, 3⟩,
  ⟨1, 537, 27, 9⟩,
  ⟨1, 593, 27, 0⟩,
  ⟨1, 593, 27, 6⟩,
  ⟨1, 593, 27, 9⟩,
  ⟨1, 601, 27, 0⟩,
  ⟨1, 601, 27, 3⟩,
  ⟨1, 601, 27, 6⟩,
  ⟨1, 601, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block182
end

/- EN.Certificate.ReplayGluingRows.Block183.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block183


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 537, 31, 0⟩,
  ⟨1, 537, 31, 3⟩,
  ⟨1, 537, 31, 4⟩,
  ⟨1, 537, 31, 9⟩,
  ⟨1, 593, 31, 0⟩,
  ⟨1, 593, 31, 4⟩,
  ⟨1, 593, 31, 6⟩,
  ⟨1, 593, 31, 9⟩,
  ⟨1, 601, 31, 0⟩,
  ⟨1, 601, 31, 3⟩,
  ⟨1, 601, 31, 4⟩,
  ⟨1, 601, 31, 6⟩,
  ⟨1, 601, 31, 9⟩,
  ⟨1, 785, 31, 0⟩,
  ⟨1, 785, 31, 4⟩,
  ⟨1, 785, 31, 8⟩,
  ⟨1, 785, 31, 9⟩,
  ⟨1, 793, 31, 0⟩,
  ⟨1, 793, 31, 3⟩,
  ⟨1, 793, 31, 4⟩,
  ⟨1, 793, 31, 8⟩,
  ⟨1, 793, 31, 9⟩,
  ⟨1, 849, 31, 0⟩,
  ⟨1, 849, 31, 4⟩,
  ⟨1, 849, 31, 6⟩,
  ⟨1, 849, 31, 8⟩,
  ⟨1, 849, 31, 9⟩,
  ⟨1, 857, 31, 0⟩,
  ⟨1, 857, 31, 3⟩,
  ⟨1, 857, 31, 4⟩,
  ⟨1, 857, 31, 6⟩,
  ⟨1, 857, 31, 8⟩,
  ⟨1, 857, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block183
end

/- EN.Certificate.ReplayGluingRows.Block191.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block191


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 538, 29, 1⟩,
  ⟨1, 538, 29, 3⟩,
  ⟨1, 538, 29, 9⟩,
  ⟨1, 786, 29, 1⟩,
  ⟨1, 786, 29, 8⟩,
  ⟨1, 786, 29, 9⟩,
  ⟨1, 794, 29, 1⟩,
  ⟨1, 794, 29, 3⟩,
  ⟨1, 794, 29, 8⟩,
  ⟨1, 794, 29, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block191
end
