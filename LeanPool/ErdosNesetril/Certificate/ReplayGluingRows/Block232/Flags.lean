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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 232. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block232.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block232


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 301, 31, 0⟩,
  ⟨1, 301, 31, 2⟩,
  ⟨1, 301, 31, 3⟩,
  ⟨1, 301, 31, 5⟩,
  ⟨1, 301, 31, 8⟩,
  ⟨1, 357, 31, 0⟩,
  ⟨1, 357, 31, 2⟩,
  ⟨1, 357, 31, 5⟩,
  ⟨1, 357, 31, 6⟩,
  ⟨1, 357, 31, 8⟩,
  ⟨1, 365, 31, 0⟩,
  ⟨1, 365, 31, 2⟩,
  ⟨1, 365, 31, 3⟩,
  ⟨1, 365, 31, 5⟩,
  ⟨1, 365, 31, 6⟩,
  ⟨1, 365, 31, 8⟩,
  ⟨1, 805, 31, 0⟩,
  ⟨1, 805, 31, 2⟩,
  ⟨1, 805, 31, 5⟩,
  ⟨1, 805, 31, 8⟩,
  ⟨1, 805, 31, 9⟩,
  ⟨1, 813, 31, 0⟩,
  ⟨1, 813, 31, 2⟩,
  ⟨1, 813, 31, 3⟩,
  ⟨1, 813, 31, 5⟩,
  ⟨1, 813, 31, 8⟩,
  ⟨1, 813, 31, 9⟩,
  ⟨1, 869, 31, 0⟩,
  ⟨1, 869, 31, 2⟩,
  ⟨1, 869, 31, 5⟩,
  ⟨1, 869, 31, 6⟩,
  ⟨1, 869, 31, 8⟩,
  ⟨1, 869, 31, 9⟩,
  ⟨1, 877, 31, 0⟩,
  ⟨1, 877, 31, 2⟩,
  ⟨1, 877, 31, 3⟩,
  ⟨1, 877, 31, 5⟩,
  ⟨1, 877, 31, 6⟩,
  ⟨1, 877, 31, 8⟩,
  ⟨1, 877, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block232
end

/- EN.Certificate.ReplayGluingRows.Block239.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block239


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 120, 23, 3⟩,
  ⟨1, 120, 23, 4⟩,
  ⟨1, 120, 23, 6⟩,
  ⟨1, 312, 23, 3⟩,
  ⟨1, 312, 23, 4⟩,
  ⟨1, 312, 23, 8⟩,
  ⟨1, 376, 23, 3⟩,
  ⟨1, 376, 23, 4⟩,
  ⟨1, 376, 23, 6⟩,
  ⟨1, 376, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block239
end

/- EN.Certificate.ReplayGluingRows.Block241.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block241


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 120, 31, 3⟩,
  ⟨1, 120, 31, 4⟩,
  ⟨1, 120, 31, 5⟩,
  ⟨1, 120, 31, 6⟩,
  ⟨1, 312, 31, 3⟩,
  ⟨1, 312, 31, 4⟩,
  ⟨1, 312, 31, 5⟩,
  ⟨1, 312, 31, 8⟩,
  ⟨1, 376, 31, 3⟩,
  ⟨1, 376, 31, 4⟩,
  ⟨1, 376, 31, 5⟩,
  ⟨1, 376, 31, 6⟩,
  ⟨1, 376, 31, 8⟩,
  ⟨1, 568, 31, 3⟩,
  ⟨1, 568, 31, 4⟩,
  ⟨1, 568, 31, 5⟩,
  ⟨1, 568, 31, 9⟩,
  ⟨1, 632, 31, 3⟩,
  ⟨1, 632, 31, 4⟩,
  ⟨1, 632, 31, 5⟩,
  ⟨1, 632, 31, 6⟩,
  ⟨1, 632, 31, 9⟩,
  ⟨1, 824, 31, 3⟩,
  ⟨1, 824, 31, 4⟩,
  ⟨1, 824, 31, 5⟩,
  ⟨1, 824, 31, 8⟩,
  ⟨1, 824, 31, 9⟩,
  ⟨1, 888, 31, 3⟩,
  ⟨1, 888, 31, 4⟩,
  ⟨1, 888, 31, 5⟩,
  ⟨1, 888, 31, 6⟩,
  ⟨1, 888, 31, 8⟩,
  ⟨1, 888, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block241
end

/- EN.Certificate.ReplayGluingRows.Block246.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block246


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 456, 23, 3⟩,
  ⟨1, 456, 23, 6⟩,
  ⟨1, 456, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block246
end

/- EN.Certificate.ReplayGluingRows.Block249.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block249


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 456, 31, 3⟩,
  ⟨1, 456, 31, 6⟩,
  ⟨1, 456, 31, 7⟩,
  ⟨1, 456, 31, 8⟩,
  ⟨1, 712, 31, 3⟩,
  ⟨1, 712, 31, 6⟩,
  ⟨1, 712, 31, 7⟩,
  ⟨1, 712, 31, 9⟩,
  ⟨1, 968, 31, 3⟩,
  ⟨1, 968, 31, 6⟩,
  ⟨1, 968, 31, 7⟩,
  ⟨1, 968, 31, 8⟩,
  ⟨1, 968, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block249
end

/- EN.Certificate.ReplayGluingRows.Block253.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block253


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 393, 23, 0⟩,
  ⟨1, 393, 23, 3⟩,
  ⟨1, 393, 23, 8⟩,
  ⟨1, 449, 23, 0⟩,
  ⟨1, 449, 23, 6⟩,
  ⟨1, 449, 23, 8⟩,
  ⟨1, 457, 23, 0⟩,
  ⟨1, 457, 23, 3⟩,
  ⟨1, 457, 23, 6⟩,
  ⟨1, 457, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block253
end

/- EN.Certificate.ReplayGluingRows.Block254.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block254


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 393, 31, 0⟩,
  ⟨1, 393, 31, 3⟩,
  ⟨1, 393, 31, 7⟩,
  ⟨1, 393, 31, 8⟩,
  ⟨1, 449, 31, 0⟩,
  ⟨1, 449, 31, 6⟩,
  ⟨1, 449, 31, 7⟩,
  ⟨1, 449, 31, 8⟩,
  ⟨1, 457, 31, 0⟩,
  ⟨1, 457, 31, 3⟩,
  ⟨1, 457, 31, 6⟩,
  ⟨1, 457, 31, 7⟩,
  ⟨1, 457, 31, 8⟩,
  ⟨1, 649, 31, 0⟩,
  ⟨1, 649, 31, 3⟩,
  ⟨1, 649, 31, 7⟩,
  ⟨1, 649, 31, 9⟩,
  ⟨1, 705, 31, 0⟩,
  ⟨1, 705, 31, 6⟩,
  ⟨1, 705, 31, 7⟩,
  ⟨1, 705, 31, 9⟩,
  ⟨1, 713, 31, 0⟩,
  ⟨1, 713, 31, 3⟩,
  ⟨1, 713, 31, 6⟩,
  ⟨1, 713, 31, 7⟩,
  ⟨1, 713, 31, 9⟩,
  ⟨1, 905, 31, 0⟩,
  ⟨1, 905, 31, 3⟩,
  ⟨1, 905, 31, 7⟩,
  ⟨1, 905, 31, 8⟩,
  ⟨1, 905, 31, 9⟩,
  ⟨1, 961, 31, 0⟩,
  ⟨1, 961, 31, 6⟩,
  ⟨1, 961, 31, 7⟩,
  ⟨1, 961, 31, 8⟩,
  ⟨1, 961, 31, 9⟩,
  ⟨1, 969, 31, 0⟩,
  ⟨1, 969, 31, 3⟩,
  ⟨1, 969, 31, 6⟩,
  ⟨1, 969, 31, 7⟩,
  ⟨1, 969, 31, 8⟩,
  ⟨1, 969, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block254
end

/- EN.Certificate.ReplayGluingRows.Block261.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block261


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 202, 23, 1⟩,
  ⟨1, 202, 23, 3⟩,
  ⟨1, 202, 23, 6⟩,
  ⟨1, 450, 23, 1⟩,
  ⟨1, 450, 23, 6⟩,
  ⟨1, 450, 23, 8⟩,
  ⟨1, 458, 23, 1⟩,
  ⟨1, 458, 23, 3⟩,
  ⟨1, 458, 23, 6⟩,
  ⟨1, 458, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block261
end

/- EN.Certificate.ReplayGluingRows.Block263.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block263


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 202, 31, 1⟩,
  ⟨1, 202, 31, 3⟩,
  ⟨1, 202, 31, 6⟩,
  ⟨1, 202, 31, 7⟩,
  ⟨1, 450, 31, 1⟩,
  ⟨1, 450, 31, 6⟩,
  ⟨1, 450, 31, 7⟩,
  ⟨1, 450, 31, 8⟩,
  ⟨1, 458, 31, 1⟩,
  ⟨1, 458, 31, 3⟩,
  ⟨1, 458, 31, 6⟩,
  ⟨1, 458, 31, 7⟩,
  ⟨1, 458, 31, 8⟩,
  ⟨1, 706, 31, 1⟩,
  ⟨1, 706, 31, 6⟩,
  ⟨1, 706, 31, 7⟩,
  ⟨1, 706, 31, 9⟩,
  ⟨1, 714, 31, 1⟩,
  ⟨1, 714, 31, 3⟩,
  ⟨1, 714, 31, 6⟩,
  ⟨1, 714, 31, 7⟩,
  ⟨1, 714, 31, 9⟩,
  ⟨1, 962, 31, 1⟩,
  ⟨1, 962, 31, 6⟩,
  ⟨1, 962, 31, 7⟩,
  ⟨1, 962, 31, 8⟩,
  ⟨1, 962, 31, 9⟩,
  ⟨1, 970, 31, 1⟩,
  ⟨1, 970, 31, 3⟩,
  ⟨1, 970, 31, 6⟩,
  ⟨1, 970, 31, 7⟩,
  ⟨1, 970, 31, 8⟩,
  ⟨1, 970, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block263
end

/- EN.Certificate.ReplayGluingRows.Block270.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block270


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 204, 27, 2⟩,
  ⟨1, 204, 27, 3⟩,
  ⟨1, 204, 27, 6⟩,
  ⟨1, 708, 27, 2⟩,
  ⟨1, 708, 27, 6⟩,
  ⟨1, 708, 27, 9⟩,
  ⟨1, 716, 27, 2⟩,
  ⟨1, 716, 27, 3⟩,
  ⟨1, 716, 27, 6⟩,
  ⟨1, 716, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block270
end

/- EN.Certificate.ReplayGluingRows.Block272.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block272


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 204, 31, 2⟩,
  ⟨1, 204, 31, 3⟩,
  ⟨1, 204, 31, 6⟩,
  ⟨1, 204, 31, 7⟩,
  ⟨1, 452, 31, 2⟩,
  ⟨1, 452, 31, 6⟩,
  ⟨1, 452, 31, 7⟩,
  ⟨1, 452, 31, 8⟩,
  ⟨1, 460, 31, 2⟩,
  ⟨1, 460, 31, 3⟩,
  ⟨1, 460, 31, 6⟩,
  ⟨1, 460, 31, 7⟩,
  ⟨1, 460, 31, 8⟩,
  ⟨1, 708, 31, 2⟩,
  ⟨1, 708, 31, 6⟩,
  ⟨1, 708, 31, 7⟩,
  ⟨1, 708, 31, 9⟩,
  ⟨1, 716, 31, 2⟩,
  ⟨1, 716, 31, 3⟩,
  ⟨1, 716, 31, 6⟩,
  ⟨1, 716, 31, 7⟩,
  ⟨1, 716, 31, 9⟩,
  ⟨1, 964, 31, 2⟩,
  ⟨1, 964, 31, 6⟩,
  ⟨1, 964, 31, 7⟩,
  ⟨1, 964, 31, 8⟩,
  ⟨1, 964, 31, 9⟩,
  ⟨1, 972, 31, 2⟩,
  ⟨1, 972, 31, 3⟩,
  ⟨1, 972, 31, 6⟩,
  ⟨1, 972, 31, 7⟩,
  ⟨1, 972, 31, 8⟩,
  ⟨1, 972, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block272
end

/- EN.Certificate.ReplayGluingRows.Block274.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block274


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 206, 31, 1⟩,
  ⟨1, 206, 31, 2⟩,
  ⟨1, 206, 31, 3⟩,
  ⟨1, 206, 31, 6⟩,
  ⟨1, 206, 31, 7⟩,
  ⟨1, 454, 31, 1⟩,
  ⟨1, 454, 31, 2⟩,
  ⟨1, 454, 31, 6⟩,
  ⟨1, 454, 31, 7⟩,
  ⟨1, 454, 31, 8⟩,
  ⟨1, 462, 31, 1⟩,
  ⟨1, 462, 31, 2⟩,
  ⟨1, 462, 31, 3⟩,
  ⟨1, 462, 31, 6⟩,
  ⟨1, 462, 31, 7⟩,
  ⟨1, 462, 31, 8⟩,
  ⟨1, 710, 31, 1⟩,
  ⟨1, 710, 31, 2⟩,
  ⟨1, 710, 31, 6⟩,
  ⟨1, 710, 31, 7⟩,
  ⟨1, 710, 31, 9⟩,
  ⟨1, 718, 31, 1⟩,
  ⟨1, 718, 31, 2⟩,
  ⟨1, 718, 31, 3⟩,
  ⟨1, 718, 31, 6⟩,
  ⟨1, 718, 31, 7⟩,
  ⟨1, 718, 31, 9⟩,
  ⟨1, 966, 31, 1⟩,
  ⟨1, 966, 31, 2⟩,
  ⟨1, 966, 31, 6⟩,
  ⟨1, 966, 31, 7⟩,
  ⟨1, 966, 31, 8⟩,
  ⟨1, 966, 31, 9⟩,
  ⟨1, 974, 31, 1⟩,
  ⟨1, 974, 31, 2⟩,
  ⟨1, 974, 31, 3⟩,
  ⟨1, 974, 31, 6⟩,
  ⟨1, 974, 31, 7⟩,
  ⟨1, 974, 31, 8⟩,
  ⟨1, 974, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block274
end
