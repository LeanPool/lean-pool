/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedFlags

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 1. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block001.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block001


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨1, #[
  ⟨1, 1, 3, 0⟩,
  ⟨2, 3, 3, 0⟩,
  ⟨2, 3, 7, 0⟩,
  ⟨2, 5, 3, 0⟩,
  ⟨2, 5, 7, 0⟩,
  ⟨2, 5, 7, 2⟩,
  ⟨2, 7, 7, 0⟩,
  ⟨2, 7, 7, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block001
end

/- EN.Certificate.ReplayGluingRows.Block012.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block012


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨3, #[
  ⟨1, 19, 10, 4⟩,
  ⟨2, 43, 10, 5⟩,
  ⟨2, 99, 10, 5⟩,
  ⟨2, 99, 26, 5⟩,
  ⟨2, 195, 18, 6⟩,
  ⟨2, 547, 10, 5⟩,
  ⟨2, 547, 26, 5⟩,
  ⟨2, 547, 26, 9⟩,
  ⟨2, 611, 26, 5⟩,
  ⟨2, 611, 26, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block012
end

/- EN.Certificate.ReplayGluingRows.Block013.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block013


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
  ⟨2, 15, 3, 0⟩,
  ⟨2, 15, 11, 0⟩,
  ⟨2, 15, 27, 0⟩,
  ⟨2, 15, 11, 2⟩,
  ⟨2, 15, 27, 2⟩,
  ⟨2, 43, 3, 0⟩,
  ⟨2, 43, 11, 0⟩,
  ⟨2, 43, 19, 0⟩,
  ⟨2, 43, 27, 0⟩,
  ⟨2, 43, 19, 3⟩,
  ⟨2, 43, 27, 3⟩,
  ⟨2, 43, 11, 5⟩,
  ⟨2, 43, 27, 5⟩,
  ⟨2, 47, 11, 0⟩,
  ⟨2, 47, 27, 0⟩,
  ⟨2, 47, 11, 2⟩,
  ⟨2, 47, 27, 2⟩,
  ⟨2, 47, 27, 3⟩,
  ⟨2, 47, 11, 5⟩,
  ⟨2, 47, 27, 5⟩,
  ⟨2, 99, 3, 0⟩,
  ⟨2, 99, 11, 0⟩,
  ⟨2, 99, 27, 0⟩,
  ⟨2, 99, 11, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block013
end

/- EN.Certificate.ReplayGluingRows.Block015.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block015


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
  ⟨2, 527, 27, 0⟩,
  ⟨2, 527, 27, 2⟩,
  ⟨2, 527, 27, 9⟩,
  ⟨2, 547, 3, 0⟩,
  ⟨2, 547, 11, 0⟩,
  ⟨2, 547, 27, 0⟩,
  ⟨2, 547, 11, 5⟩,
  ⟨2, 547, 27, 5⟩,
  ⟨2, 547, 27, 9⟩,
  ⟨2, 551, 11, 0⟩,
  ⟨2, 551, 27, 0⟩,
  ⟨2, 551, 11, 2⟩,
  ⟨2, 551, 27, 2⟩,
  ⟨2, 551, 11, 5⟩,
  ⟨2, 551, 27, 5⟩,
  ⟨2, 551, 27, 9⟩,
  ⟨2, 555, 27, 0⟩,
  ⟨2, 555, 27, 3⟩,
  ⟨2, 555, 27, 5⟩,
  ⟨2, 555, 27, 9⟩,
  ⟨2, 611, 27, 0⟩,
  ⟨2, 611, 27, 5⟩,
  ⟨2, 611, 27, 9⟩,
  ⟨2, 643, 3, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block015
end
