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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 89. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block089.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block089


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
  ⟨2, 188, 15, 2⟩,
  ⟨2, 188, 31, 2⟩,
  ⟨2, 188, 31, 3⟩,
  ⟨2, 188, 15, 4⟩,
  ⟨2, 188, 31, 4⟩,
  ⟨2, 188, 15, 5⟩,
  ⟨2, 188, 31, 5⟩,
  ⟨2, 188, 15, 7⟩,
  ⟨2, 188, 31, 7⟩,
  ⟨2, 212, 15, 2⟩,
  ⟨2, 212, 31, 2⟩,
  ⟨2, 212, 15, 4⟩,
  ⟨2, 212, 31, 4⟩,
  ⟨2, 212, 31, 6⟩,
  ⟨2, 212, 15, 7⟩,
  ⟨2, 212, 31, 7⟩,
  ⟨2, 216, 23, 3⟩,
  ⟨2, 216, 31, 3⟩,
  ⟨2, 216, 23, 4⟩,
  ⟨2, 216, 31, 4⟩,
  ⟨2, 216, 23, 6⟩,
  ⟨2, 216, 31, 6⟩,
  ⟨2, 216, 31, 7⟩,
  ⟨2, 220, 31, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block089
end

/- EN.Certificate.ReplayGluingRows.Block090.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block090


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
  ⟨2, 220, 31, 3⟩,
  ⟨2, 220, 31, 4⟩,
  ⟨2, 220, 31, 6⟩,
  ⟨2, 220, 31, 7⟩,
  ⟨2, 244, 15, 2⟩,
  ⟨2, 244, 31, 2⟩,
  ⟨2, 244, 15, 4⟩,
  ⟨2, 244, 31, 4⟩,
  ⟨2, 244, 15, 5⟩,
  ⟨2, 244, 31, 5⟩,
  ⟨2, 244, 31, 6⟩,
  ⟨2, 244, 15, 7⟩,
  ⟨2, 244, 31, 7⟩,
  ⟨2, 248, 31, 3⟩,
  ⟨2, 248, 31, 4⟩,
  ⟨2, 248, 31, 5⟩,
  ⟨2, 248, 31, 6⟩,
  ⟨2, 248, 31, 7⟩,
  ⟨2, 252, 31, 2⟩,
  ⟨2, 252, 31, 3⟩,
  ⟨2, 252, 31, 4⟩,
  ⟨2, 252, 31, 5⟩,
  ⟨2, 252, 31, 6⟩,
  ⟨2, 252, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block090
end

/- EN.Certificate.ReplayGluingRows.Block091.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block091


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
  ⟨2, 404, 15, 2⟩,
  ⟨2, 404, 31, 2⟩,
  ⟨2, 404, 15, 4⟩,
  ⟨2, 404, 31, 4⟩,
  ⟨2, 404, 15, 7⟩,
  ⟨2, 404, 31, 7⟩,
  ⟨2, 404, 31, 8⟩,
  ⟨2, 412, 31, 2⟩,
  ⟨2, 412, 31, 4⟩,
  ⟨2, 412, 31, 7⟩,
  ⟨2, 436, 15, 2⟩,
  ⟨2, 436, 31, 2⟩,
  ⟨2, 436, 15, 4⟩,
  ⟨2, 436, 31, 4⟩,
  ⟨2, 436, 15, 5⟩,
  ⟨2, 436, 31, 5⟩,
  ⟨2, 436, 15, 7⟩,
  ⟨2, 436, 31, 7⟩,
  ⟨2, 436, 31, 8⟩,
  ⟨2, 440, 31, 3⟩,
  ⟨2, 440, 31, 4⟩,
  ⟨2, 440, 31, 5⟩,
  ⟨2, 440, 31, 7⟩,
  ⟨2, 440, 31, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block091
end

/- EN.Certificate.ReplayGluingRows.Block092.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block092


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
  ⟨2, 444, 31, 2⟩,
  ⟨2, 444, 31, 3⟩,
  ⟨2, 444, 31, 4⟩,
  ⟨2, 444, 31, 5⟩,
  ⟨2, 444, 31, 7⟩,
  ⟨2, 444, 31, 8⟩,
  ⟨2, 564, 15, 2⟩,
  ⟨2, 564, 31, 2⟩,
  ⟨2, 564, 15, 4⟩,
  ⟨2, 564, 31, 4⟩,
  ⟨2, 564, 15, 5⟩,
  ⟨2, 564, 31, 5⟩,
  ⟨2, 564, 31, 9⟩,
  ⟨2, 568, 31, 3⟩,
  ⟨2, 568, 31, 4⟩,
  ⟨2, 568, 31, 5⟩,
  ⟨2, 568, 31, 9⟩,
  ⟨2, 572, 31, 2⟩,
  ⟨2, 572, 31, 3⟩,
  ⟨2, 572, 31, 4⟩,
  ⟨2, 572, 31, 5⟩,
  ⟨2, 572, 31, 9⟩,
  ⟨2, 628, 31, 2⟩,
  ⟨2, 628, 31, 4⟩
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

end EN.Certificate.ReplayGluingRows.Block092
end

/- EN.Certificate.ReplayGluingRows.Block093.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block093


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
  ⟨2, 628, 31, 5⟩,
  ⟨2, 628, 31, 6⟩,
  ⟨2, 628, 31, 9⟩,
  ⟨2, 660, 15, 2⟩,
  ⟨2, 660, 31, 2⟩,
  ⟨2, 660, 15, 4⟩,
  ⟨2, 660, 31, 4⟩,
  ⟨2, 660, 15, 7⟩,
  ⟨2, 660, 31, 7⟩,
  ⟨2, 660, 31, 9⟩,
  ⟨2, 664, 31, 3⟩,
  ⟨2, 664, 31, 4⟩,
  ⟨2, 664, 31, 7⟩,
  ⟨2, 664, 31, 9⟩,
  ⟨2, 668, 31, 2⟩,
  ⟨2, 668, 31, 3⟩,
  ⟨2, 668, 31, 4⟩,
  ⟨2, 668, 31, 7⟩,
  ⟨2, 668, 31, 9⟩,
  ⟨2, 692, 15, 2⟩,
  ⟨2, 692, 31, 2⟩,
  ⟨2, 692, 15, 4⟩,
  ⟨2, 692, 31, 4⟩,
  ⟨2, 692, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block093
end

/- EN.Certificate.ReplayGluingRows.Block094.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block094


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
  ⟨2, 692, 31, 5⟩,
  ⟨2, 692, 15, 7⟩,
  ⟨2, 692, 31, 7⟩,
  ⟨2, 692, 31, 9⟩,
  ⟨2, 696, 31, 3⟩,
  ⟨2, 696, 31, 4⟩,
  ⟨2, 696, 31, 5⟩,
  ⟨2, 696, 31, 7⟩,
  ⟨2, 696, 31, 9⟩,
  ⟨2, 724, 31, 2⟩,
  ⟨2, 724, 31, 4⟩,
  ⟨2, 724, 31, 6⟩,
  ⟨2, 724, 31, 7⟩,
  ⟨2, 724, 31, 9⟩,
  ⟨2, 728, 31, 3⟩,
  ⟨2, 728, 31, 4⟩,
  ⟨2, 728, 31, 6⟩,
  ⟨2, 728, 31, 7⟩,
  ⟨2, 728, 31, 9⟩,
  ⟨2, 732, 31, 2⟩,
  ⟨2, 732, 31, 3⟩,
  ⟨2, 732, 31, 4⟩,
  ⟨2, 732, 31, 6⟩,
  ⟨2, 732, 31, 7⟩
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

end EN.Certificate.ReplayGluingRows.Block094
end

/- EN.Certificate.ReplayGluingRows.Block095.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block095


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
  ⟨2, 732, 31, 9⟩,
  ⟨2, 916, 31, 2⟩,
  ⟨2, 916, 31, 4⟩,
  ⟨2, 916, 31, 7⟩,
  ⟨2, 916, 31, 8⟩,
  ⟨2, 916, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block095
end

/- EN.Certificate.ReplayGluingRows.Block098.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block098


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 7, 3, 0⟩,
  ⟨1, 15, 3, 0⟩,
  ⟨1, 15, 19, 0⟩,
  ⟨1, 15, 19, 3⟩,
  ⟨1, 71, 3, 0⟩,
  ⟨1, 71, 19, 0⟩,
  ⟨1, 71, 19, 6⟩,
  ⟨1, 79, 19, 0⟩,
  ⟨1, 79, 19, 3⟩,
  ⟨1, 79, 19, 6⟩,
  ⟨1, 263, 3, 0⟩,
  ⟨1, 519, 3, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block098
end

/- EN.Certificate.ReplayGluingRows.Block099.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block099


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 7, 7, 0⟩,
  ⟨0, 7, 7, 1⟩,
  ⟨1, 15, 7, 0⟩,
  ⟨1, 15, 23, 0⟩,
  ⟨1, 15, 7, 1⟩,
  ⟨1, 15, 23, 1⟩,
  ⟨1, 15, 23, 3⟩,
  ⟨1, 71, 7, 0⟩,
  ⟨1, 71, 23, 0⟩,
  ⟨1, 71, 7, 1⟩,
  ⟨1, 71, 23, 1⟩,
  ⟨1, 71, 23, 6⟩,
  ⟨1, 79, 23, 0⟩,
  ⟨1, 79, 23, 1⟩,
  ⟨1, 79, 23, 3⟩,
  ⟨1, 79, 23, 6⟩,
  ⟨1, 263, 7, 0⟩,
  ⟨1, 263, 23, 0⟩,
  ⟨1, 263, 7, 1⟩,
  ⟨1, 263, 23, 1⟩,
  ⟨1, 263, 23, 8⟩,
  ⟨1, 271, 23, 0⟩,
  ⟨1, 271, 23, 1⟩,
  ⟨1, 271, 23, 3⟩,
  ⟨1, 271, 23, 8⟩,
  ⟨1, 327, 23, 0⟩,
  ⟨1, 327, 23, 1⟩,
  ⟨1, 327, 23, 6⟩,
  ⟨1, 327, 23, 8⟩,
  ⟨1, 335, 23, 0⟩,
  ⟨1, 335, 23, 1⟩,
  ⟨1, 335, 23, 3⟩,
  ⟨1, 335, 23, 6⟩,
  ⟨1, 335, 23, 8⟩,
  ⟨1, 519, 7, 0⟩,
  ⟨1, 519, 7, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block099
end

/- EN.Certificate.ReplayGluingRows.Block100.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block100


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 7, 15, 0⟩,
  ⟨0, 7, 15, 1⟩,
  ⟨0, 7, 15, 2⟩,
  ⟨1, 15, 15, 0⟩,
  ⟨1, 15, 31, 0⟩,
  ⟨1, 15, 15, 1⟩,
  ⟨1, 15, 31, 1⟩,
  ⟨1, 15, 15, 2⟩,
  ⟨1, 15, 31, 2⟩,
  ⟨1, 15, 31, 3⟩,
  ⟨1, 71, 15, 0⟩,
  ⟨1, 71, 31, 0⟩,
  ⟨1, 71, 15, 1⟩,
  ⟨1, 71, 31, 1⟩,
  ⟨1, 71, 15, 2⟩,
  ⟨1, 71, 31, 2⟩,
  ⟨1, 71, 31, 6⟩,
  ⟨1, 79, 31, 0⟩,
  ⟨1, 79, 31, 1⟩,
  ⟨1, 79, 31, 2⟩,
  ⟨1, 79, 31, 3⟩,
  ⟨1, 79, 31, 6⟩,
  ⟨1, 263, 15, 0⟩,
  ⟨1, 263, 31, 0⟩,
  ⟨1, 263, 15, 1⟩,
  ⟨1, 263, 31, 1⟩,
  ⟨1, 263, 15, 2⟩,
  ⟨1, 263, 31, 2⟩,
  ⟨1, 263, 31, 8⟩,
  ⟨1, 271, 31, 0⟩,
  ⟨1, 271, 31, 1⟩,
  ⟨1, 271, 31, 2⟩,
  ⟨1, 271, 31, 3⟩,
  ⟨1, 271, 31, 8⟩,
  ⟨1, 327, 31, 0⟩,
  ⟨1, 327, 31, 1⟩,
  ⟨1, 327, 31, 2⟩,
  ⟨1, 327, 31, 6⟩,
  ⟨1, 327, 31, 8⟩,
  ⟨1, 335, 31, 0⟩,
  ⟨1, 335, 31, 1⟩,
  ⟨1, 335, 31, 2⟩,
  ⟨1, 335, 31, 3⟩,
  ⟨1, 335, 31, 6⟩,
  ⟨1, 335, 31, 8⟩,
  ⟨1, 519, 15, 0⟩,
  ⟨1, 519, 31, 0⟩,
  ⟨1, 519, 15, 1⟩,
  ⟨1, 519, 31, 1⟩,
  ⟨1, 519, 15, 2⟩,
  ⟨1, 519, 31, 2⟩,
  ⟨1, 519, 31, 9⟩,
  ⟨1, 527, 31, 0⟩,
  ⟨1, 527, 31, 1⟩,
  ⟨1, 527, 31, 2⟩,
  ⟨1, 527, 31, 3⟩,
  ⟨1, 527, 31, 9⟩,
  ⟨1, 583, 31, 0⟩,
  ⟨1, 583, 31, 1⟩,
  ⟨1, 583, 31, 2⟩,
  ⟨1, 583, 31, 6⟩,
  ⟨1, 583, 31, 9⟩,
  ⟨1, 591, 31, 0⟩,
  ⟨1, 591, 31, 1⟩,
  ⟨1, 591, 31, 2⟩,
  ⟨1, 591, 31, 3⟩,
  ⟨1, 591, 31, 6⟩,
  ⟨1, 591, 31, 9⟩,
  ⟨1, 775, 31, 0⟩,
  ⟨1, 775, 31, 1⟩,
  ⟨1, 775, 31, 2⟩,
  ⟨1, 775, 31, 8⟩,
  ⟨1, 775, 31, 9⟩,
  ⟨1, 783, 31, 0⟩,
  ⟨1, 783, 31, 1⟩,
  ⟨1, 783, 31, 2⟩,
  ⟨1, 783, 31, 3⟩,
  ⟨1, 783, 31, 8⟩,
  ⟨1, 783, 31, 9⟩,
  ⟨1, 839, 31, 0⟩,
  ⟨1, 839, 31, 1⟩,
  ⟨1, 839, 31, 2⟩,
  ⟨1, 839, 31, 6⟩,
  ⟨1, 839, 31, 8⟩,
  ⟨1, 839, 31, 9⟩,
  ⟨1, 847, 31, 0⟩,
  ⟨1, 847, 31, 1⟩,
  ⟨1, 847, 31, 2⟩,
  ⟨1, 847, 31, 3⟩,
  ⟨1, 847, 31, 6⟩,
  ⟨1, 847, 31, 8⟩,
  ⟨1, 847, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block100
end

/- EN.Certificate.ReplayGluingRows.Block102.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block102


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 13, 3, 0⟩,
  ⟨1, 29, 3, 0⟩,
  ⟨1, 29, 19, 0⟩,
  ⟨1, 29, 19, 3⟩,
  ⟨1, 85, 3, 0⟩,
  ⟨1, 85, 19, 0⟩,
  ⟨1, 85, 19, 6⟩,
  ⟨1, 93, 19, 0⟩,
  ⟨1, 93, 19, 3⟩,
  ⟨1, 93, 19, 6⟩,
  ⟨1, 277, 3, 0⟩,
  ⟨1, 533, 3, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block102
end

/- EN.Certificate.ReplayGluingRows.Block104.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block104


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨0, 13, 6, 3⟩,
  ⟨1, 29, 6, 4⟩,
  ⟨1, 85, 6, 4⟩,
  ⟨1, 85, 22, 4⟩,
  ⟨1, 85, 22, 6⟩,
  ⟨1, 277, 6, 4⟩,
  ⟨1, 277, 22, 4⟩,
  ⟨1, 277, 22, 8⟩,
  ⟨1, 341, 22, 4⟩,
  ⟨1, 341, 22, 6⟩,
  ⟨1, 341, 22, 8⟩,
  ⟨1, 533, 6, 4⟩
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

end EN.Certificate.ReplayGluingRows.Block104
end
