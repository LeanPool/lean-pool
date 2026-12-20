/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications
public import LeanPool.ErdosNesetril.Certificate.ReplayListGluing

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 14. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block014.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block014


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨0, 3, 3, 0⟩,
  ⟨1, 7, 3, 0⟩,
  ⟨1, 7, 11, 0⟩,
  ⟨1, 7, 11, 2⟩,
  ⟨1, 19, 3, 0⟩,
  ⟨1, 19, 11, 0⟩,
  ⟨1, 19, 11, 4⟩,
  ⟨1, 23, 11, 0⟩,
  ⟨1, 23, 11, 2⟩,
  ⟨1, 23, 11, 4⟩,
  ⟨1, 35, 3, 0⟩,
  ⟨2, 99, 27, 5⟩,
  ⟨2, 103, 11, 0⟩,
  ⟨2, 103, 27, 0⟩,
  ⟨2, 103, 11, 2⟩,
  ⟨2, 103, 27, 2⟩,
  ⟨2, 103, 11, 5⟩,
  ⟨2, 103, 27, 5⟩,
  ⟨2, 103, 27, 6⟩,
  ⟨2, 139, 3, 0⟩,
  ⟨2, 139, 19, 0⟩,
  ⟨2, 139, 19, 3⟩,
  ⟨2, 195, 3, 0⟩,
  ⟨2, 195, 19, 0⟩,
  ⟨2, 195, 19, 6⟩,
  ⟨2, 203, 19, 0⟩,
  ⟨2, 203, 19, 3⟩,
  ⟨2, 203, 19, 6⟩,
  ⟨2, 387, 3, 0⟩,
  ⟨2, 519, 3, 0⟩,
  ⟨2, 519, 11, 0⟩,
  ⟨2, 519, 27, 0⟩,
  ⟨2, 519, 11, 2⟩,
  ⟨2, 519, 27, 2⟩,
  ⟨2, 519, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block014
end

/- EN.Certificate.ReplayGluingRows.Block096.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block096


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 15, 17, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block096
end

/- EN.Certificate.ReplayGluingRows.Block097.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block097


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 71, 18, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block097
end

/- EN.Certificate.ReplayGluingRows.Block101.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block101


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 29, 17, 3⟩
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

end EN.Certificate.ReplayGluingRows.Block101
end

/- EN.Certificate.ReplayGluingRows.Block103.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block103


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 277, 20, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block103
end

/- EN.Certificate.ReplayGluingRows.Block137.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block137


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 523, 25, 3⟩,
  ⟨1, 523, 25, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block137
end

/- EN.Certificate.ReplayGluingRows.Block138.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block138


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 579, 26, 6⟩,
  ⟨1, 579, 26, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block138
end

/- EN.Certificate.ReplayGluingRows.Block153.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block153


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 269, 21, 3⟩,
  ⟨1, 269, 21, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block153
end

/- EN.Certificate.ReplayGluingRows.Block154.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block154


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 325, 22, 6⟩,
  ⟨1, 325, 22, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block154
end

/- EN.Certificate.ReplayGluingRows.Block160.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block160


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 78, 19, 3⟩,
  ⟨1, 78, 19, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block160
end

/- EN.Certificate.ReplayGluingRows.Block163.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block163


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 326, 22, 6⟩,
  ⟨1, 326, 22, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block163
end

/- EN.Certificate.ReplayGluingRows.Block180.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block180


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 537, 25, 3⟩,
  ⟨1, 537, 25, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block180
end
