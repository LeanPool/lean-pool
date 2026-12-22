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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 192. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block192.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block192


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 538, 31, 1⟩,
  ⟨1, 538, 31, 3⟩,
  ⟨1, 538, 31, 4⟩,
  ⟨1, 538, 31, 9⟩,
  ⟨1, 594, 31, 1⟩,
  ⟨1, 594, 31, 4⟩,
  ⟨1, 594, 31, 6⟩,
  ⟨1, 594, 31, 9⟩,
  ⟨1, 602, 31, 1⟩,
  ⟨1, 602, 31, 3⟩,
  ⟨1, 602, 31, 4⟩,
  ⟨1, 602, 31, 6⟩,
  ⟨1, 602, 31, 9⟩,
  ⟨1, 786, 31, 1⟩,
  ⟨1, 786, 31, 4⟩,
  ⟨1, 786, 31, 8⟩,
  ⟨1, 786, 31, 9⟩,
  ⟨1, 794, 31, 1⟩,
  ⟨1, 794, 31, 3⟩,
  ⟨1, 794, 31, 4⟩,
  ⟨1, 794, 31, 8⟩,
  ⟨1, 794, 31, 9⟩,
  ⟨1, 850, 31, 1⟩,
  ⟨1, 850, 31, 4⟩,
  ⟨1, 850, 31, 6⟩,
  ⟨1, 850, 31, 8⟩,
  ⟨1, 850, 31, 9⟩,
  ⟨1, 858, 31, 1⟩,
  ⟨1, 858, 31, 3⟩,
  ⟨1, 858, 31, 4⟩,
  ⟨1, 858, 31, 6⟩,
  ⟨1, 858, 31, 8⟩,
  ⟨1, 858, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block192
end

/- EN.Certificate.ReplayGluingRows.Block194.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block194


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 539, 31, 0⟩,
  ⟨1, 539, 31, 1⟩,
  ⟨1, 539, 31, 3⟩,
  ⟨1, 539, 31, 4⟩,
  ⟨1, 539, 31, 9⟩,
  ⟨1, 595, 31, 0⟩,
  ⟨1, 595, 31, 1⟩,
  ⟨1, 595, 31, 4⟩,
  ⟨1, 595, 31, 6⟩,
  ⟨1, 595, 31, 9⟩,
  ⟨1, 603, 31, 0⟩,
  ⟨1, 603, 31, 1⟩,
  ⟨1, 603, 31, 3⟩,
  ⟨1, 603, 31, 4⟩,
  ⟨1, 603, 31, 6⟩,
  ⟨1, 603, 31, 9⟩,
  ⟨1, 787, 31, 0⟩,
  ⟨1, 787, 31, 1⟩,
  ⟨1, 787, 31, 4⟩,
  ⟨1, 787, 31, 8⟩,
  ⟨1, 787, 31, 9⟩,
  ⟨1, 795, 31, 0⟩,
  ⟨1, 795, 31, 1⟩,
  ⟨1, 795, 31, 3⟩,
  ⟨1, 795, 31, 4⟩,
  ⟨1, 795, 31, 8⟩,
  ⟨1, 795, 31, 9⟩,
  ⟨1, 851, 31, 0⟩,
  ⟨1, 851, 31, 1⟩,
  ⟨1, 851, 31, 4⟩,
  ⟨1, 851, 31, 6⟩,
  ⟨1, 851, 31, 8⟩,
  ⟨1, 851, 31, 9⟩,
  ⟨1, 859, 31, 0⟩,
  ⟨1, 859, 31, 1⟩,
  ⟨1, 859, 31, 3⟩,
  ⟨1, 859, 31, 4⟩,
  ⟨1, 859, 31, 6⟩,
  ⟨1, 859, 31, 8⟩,
  ⟨1, 859, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block194
end

/- EN.Certificate.ReplayGluingRows.Block198.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block198


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 92, 23, 3⟩,
  ⟨1, 92, 23, 4⟩,
  ⟨1, 92, 23, 6⟩,
  ⟨1, 284, 23, 3⟩,
  ⟨1, 284, 23, 4⟩,
  ⟨1, 284, 23, 8⟩,
  ⟨1, 348, 23, 3⟩,
  ⟨1, 348, 23, 4⟩,
  ⟨1, 348, 23, 6⟩,
  ⟨1, 348, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block198
end

/- EN.Certificate.ReplayGluingRows.Block199.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block199


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 92, 31, 2⟩,
  ⟨1, 92, 31, 3⟩,
  ⟨1, 92, 31, 4⟩,
  ⟨1, 92, 31, 6⟩,
  ⟨1, 284, 31, 2⟩,
  ⟨1, 284, 31, 3⟩,
  ⟨1, 284, 31, 4⟩,
  ⟨1, 284, 31, 8⟩,
  ⟨1, 348, 31, 2⟩,
  ⟨1, 348, 31, 3⟩,
  ⟨1, 348, 31, 4⟩,
  ⟨1, 348, 31, 6⟩,
  ⟨1, 348, 31, 8⟩,
  ⟨1, 596, 31, 2⟩,
  ⟨1, 596, 31, 4⟩,
  ⟨1, 596, 31, 6⟩,
  ⟨1, 596, 31, 9⟩,
  ⟨1, 604, 31, 2⟩,
  ⟨1, 604, 31, 3⟩,
  ⟨1, 604, 31, 4⟩,
  ⟨1, 604, 31, 6⟩,
  ⟨1, 604, 31, 9⟩,
  ⟨1, 788, 31, 2⟩,
  ⟨1, 788, 31, 4⟩,
  ⟨1, 788, 31, 8⟩,
  ⟨1, 788, 31, 9⟩,
  ⟨1, 796, 31, 2⟩,
  ⟨1, 796, 31, 3⟩,
  ⟨1, 796, 31, 4⟩,
  ⟨1, 796, 31, 8⟩,
  ⟨1, 796, 31, 9⟩,
  ⟨1, 852, 31, 2⟩,
  ⟨1, 852, 31, 4⟩,
  ⟨1, 852, 31, 6⟩,
  ⟨1, 852, 31, 8⟩,
  ⟨1, 852, 31, 9⟩,
  ⟨1, 860, 31, 2⟩,
  ⟨1, 860, 31, 3⟩,
  ⟨1, 860, 31, 4⟩,
  ⟨1, 860, 31, 6⟩,
  ⟨1, 860, 31, 8⟩,
  ⟨1, 860, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block199
end

/- EN.Certificate.ReplayGluingRows.Block204.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block204


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 360, 23, 3⟩,
  ⟨1, 360, 23, 6⟩,
  ⟨1, 360, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block204
end

/- EN.Certificate.ReplayGluingRows.Block207.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block207


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 360, 31, 3⟩,
  ⟨1, 360, 31, 5⟩,
  ⟨1, 360, 31, 6⟩,
  ⟨1, 360, 31, 8⟩,
  ⟨1, 808, 31, 3⟩,
  ⟨1, 808, 31, 5⟩,
  ⟨1, 808, 31, 8⟩,
  ⟨1, 808, 31, 9⟩,
  ⟨1, 872, 31, 3⟩,
  ⟨1, 872, 31, 5⟩,
  ⟨1, 872, 31, 6⟩,
  ⟨1, 872, 31, 8⟩,
  ⟨1, 872, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block207
end

/- EN.Certificate.ReplayGluingRows.Block214.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block214


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 297, 23, 0⟩,
  ⟨1, 297, 23, 3⟩,
  ⟨1, 297, 23, 8⟩,
  ⟨1, 353, 23, 0⟩,
  ⟨1, 353, 23, 6⟩,
  ⟨1, 353, 23, 8⟩,
  ⟨1, 361, 23, 0⟩,
  ⟨1, 361, 23, 3⟩,
  ⟨1, 361, 23, 6⟩,
  ⟨1, 361, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block214
end

/- EN.Certificate.ReplayGluingRows.Block216.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block216


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 297, 31, 0⟩,
  ⟨1, 297, 31, 3⟩,
  ⟨1, 297, 31, 5⟩,
  ⟨1, 297, 31, 8⟩,
  ⟨1, 353, 31, 0⟩,
  ⟨1, 353, 31, 5⟩,
  ⟨1, 353, 31, 6⟩,
  ⟨1, 353, 31, 8⟩,
  ⟨1, 361, 31, 0⟩,
  ⟨1, 361, 31, 3⟩,
  ⟨1, 361, 31, 5⟩,
  ⟨1, 361, 31, 6⟩,
  ⟨1, 361, 31, 8⟩,
  ⟨1, 801, 31, 0⟩,
  ⟨1, 801, 31, 5⟩,
  ⟨1, 801, 31, 8⟩,
  ⟨1, 801, 31, 9⟩,
  ⟨1, 809, 31, 0⟩,
  ⟨1, 809, 31, 3⟩,
  ⟨1, 809, 31, 5⟩,
  ⟨1, 809, 31, 8⟩,
  ⟨1, 809, 31, 9⟩,
  ⟨1, 865, 31, 0⟩,
  ⟨1, 865, 31, 5⟩,
  ⟨1, 865, 31, 6⟩,
  ⟨1, 865, 31, 8⟩,
  ⟨1, 865, 31, 9⟩,
  ⟨1, 873, 31, 0⟩,
  ⟨1, 873, 31, 3⟩,
  ⟨1, 873, 31, 5⟩,
  ⟨1, 873, 31, 6⟩,
  ⟨1, 873, 31, 8⟩,
  ⟨1, 873, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block216
end

/- EN.Certificate.ReplayGluingRows.Block220.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block220


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 106, 23, 1⟩,
  ⟨1, 106, 23, 3⟩,
  ⟨1, 106, 23, 6⟩,
  ⟨1, 354, 23, 1⟩,
  ⟨1, 354, 23, 6⟩,
  ⟨1, 354, 23, 8⟩,
  ⟨1, 362, 23, 1⟩,
  ⟨1, 362, 23, 3⟩,
  ⟨1, 362, 23, 6⟩,
  ⟨1, 362, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block220
end

/- EN.Certificate.ReplayGluingRows.Block221.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block221


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 106, 31, 1⟩,
  ⟨1, 106, 31, 3⟩,
  ⟨1, 106, 31, 5⟩,
  ⟨1, 106, 31, 6⟩,
  ⟨1, 354, 31, 1⟩,
  ⟨1, 354, 31, 5⟩,
  ⟨1, 354, 31, 6⟩,
  ⟨1, 354, 31, 8⟩,
  ⟨1, 362, 31, 1⟩,
  ⟨1, 362, 31, 3⟩,
  ⟨1, 362, 31, 5⟩,
  ⟨1, 362, 31, 6⟩,
  ⟨1, 362, 31, 8⟩,
  ⟨1, 554, 31, 1⟩,
  ⟨1, 554, 31, 3⟩,
  ⟨1, 554, 31, 5⟩,
  ⟨1, 554, 31, 9⟩,
  ⟨1, 618, 31, 1⟩,
  ⟨1, 618, 31, 3⟩,
  ⟨1, 618, 31, 5⟩,
  ⟨1, 618, 31, 6⟩,
  ⟨1, 618, 31, 9⟩,
  ⟨1, 802, 31, 1⟩,
  ⟨1, 802, 31, 5⟩,
  ⟨1, 802, 31, 8⟩,
  ⟨1, 802, 31, 9⟩,
  ⟨1, 810, 31, 1⟩,
  ⟨1, 810, 31, 3⟩,
  ⟨1, 810, 31, 5⟩,
  ⟨1, 810, 31, 8⟩,
  ⟨1, 810, 31, 9⟩,
  ⟨1, 866, 31, 1⟩,
  ⟨1, 866, 31, 5⟩,
  ⟨1, 866, 31, 6⟩,
  ⟨1, 866, 31, 8⟩,
  ⟨1, 866, 31, 9⟩,
  ⟨1, 874, 31, 1⟩,
  ⟨1, 874, 31, 3⟩,
  ⟨1, 874, 31, 5⟩,
  ⟨1, 874, 31, 6⟩,
  ⟨1, 874, 31, 8⟩,
  ⟨1, 874, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block221
end

/- EN.Certificate.ReplayGluingRows.Block229.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block229


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 300, 29, 2⟩,
  ⟨1, 300, 29, 3⟩,
  ⟨1, 300, 29, 8⟩,
  ⟨1, 804, 29, 2⟩,
  ⟨1, 804, 29, 8⟩,
  ⟨1, 804, 29, 9⟩,
  ⟨1, 812, 29, 2⟩,
  ⟨1, 812, 29, 3⟩,
  ⟨1, 812, 29, 8⟩,
  ⟨1, 812, 29, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block229
end

/- EN.Certificate.ReplayGluingRows.Block230.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block230


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 300, 31, 2⟩,
  ⟨1, 300, 31, 3⟩,
  ⟨1, 300, 31, 5⟩,
  ⟨1, 300, 31, 8⟩,
  ⟨1, 356, 31, 2⟩,
  ⟨1, 356, 31, 5⟩,
  ⟨1, 356, 31, 6⟩,
  ⟨1, 356, 31, 8⟩,
  ⟨1, 364, 31, 2⟩,
  ⟨1, 364, 31, 3⟩,
  ⟨1, 364, 31, 5⟩,
  ⟨1, 364, 31, 6⟩,
  ⟨1, 364, 31, 8⟩,
  ⟨1, 804, 31, 2⟩,
  ⟨1, 804, 31, 5⟩,
  ⟨1, 804, 31, 8⟩,
  ⟨1, 804, 31, 9⟩,
  ⟨1, 812, 31, 2⟩,
  ⟨1, 812, 31, 3⟩,
  ⟨1, 812, 31, 5⟩,
  ⟨1, 812, 31, 8⟩,
  ⟨1, 812, 31, 9⟩,
  ⟨1, 868, 31, 2⟩,
  ⟨1, 868, 31, 5⟩,
  ⟨1, 868, 31, 6⟩,
  ⟨1, 868, 31, 8⟩,
  ⟨1, 868, 31, 9⟩,
  ⟨1, 876, 31, 2⟩,
  ⟨1, 876, 31, 3⟩,
  ⟨1, 876, 31, 5⟩,
  ⟨1, 876, 31, 6⟩,
  ⟨1, 876, 31, 8⟩,
  ⟨1, 876, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block230
end
