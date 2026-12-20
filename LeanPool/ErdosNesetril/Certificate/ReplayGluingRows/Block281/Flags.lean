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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 281. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block281.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block281


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 216, 23, 3⟩,
  ⟨1, 216, 23, 4⟩,
  ⟨1, 216, 23, 6⟩,
  ⟨1, 408, 23, 3⟩,
  ⟨1, 408, 23, 4⟩,
  ⟨1, 408, 23, 8⟩,
  ⟨1, 472, 23, 3⟩,
  ⟨1, 472, 23, 4⟩,
  ⟨1, 472, 23, 6⟩,
  ⟨1, 472, 23, 8⟩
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

end EN.Certificate.ReplayGluingRows.Block281
end

/- EN.Certificate.ReplayGluingRows.Block283.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block283


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 216, 31, 3⟩,
  ⟨1, 216, 31, 4⟩,
  ⟨1, 216, 31, 6⟩,
  ⟨1, 216, 31, 7⟩,
  ⟨1, 408, 31, 3⟩,
  ⟨1, 408, 31, 4⟩,
  ⟨1, 408, 31, 7⟩,
  ⟨1, 408, 31, 8⟩,
  ⟨1, 472, 31, 3⟩,
  ⟨1, 472, 31, 4⟩,
  ⟨1, 472, 31, 6⟩,
  ⟨1, 472, 31, 7⟩,
  ⟨1, 472, 31, 8⟩,
  ⟨1, 664, 31, 3⟩,
  ⟨1, 664, 31, 4⟩,
  ⟨1, 664, 31, 7⟩,
  ⟨1, 664, 31, 9⟩,
  ⟨1, 728, 31, 3⟩,
  ⟨1, 728, 31, 4⟩,
  ⟨1, 728, 31, 6⟩,
  ⟨1, 728, 31, 7⟩,
  ⟨1, 728, 31, 9⟩,
  ⟨1, 920, 31, 3⟩,
  ⟨1, 920, 31, 4⟩,
  ⟨1, 920, 31, 7⟩,
  ⟨1, 920, 31, 8⟩,
  ⟨1, 920, 31, 9⟩,
  ⟨1, 984, 31, 3⟩,
  ⟨1, 984, 31, 4⟩,
  ⟨1, 984, 31, 6⟩,
  ⟨1, 984, 31, 7⟩,
  ⟨1, 984, 31, 8⟩,
  ⟨1, 984, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block283
end

/- EN.Certificate.ReplayGluingRows.Block290.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block290


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 232, 27, 3⟩,
  ⟨1, 232, 27, 5⟩,
  ⟨1, 232, 27, 6⟩,
  ⟨1, 680, 27, 3⟩,
  ⟨1, 680, 27, 5⟩,
  ⟨1, 680, 27, 9⟩,
  ⟨1, 744, 27, 3⟩,
  ⟨1, 744, 27, 5⟩,
  ⟨1, 744, 27, 6⟩,
  ⟨1, 744, 27, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block290
end

/- EN.Certificate.ReplayGluingRows.Block292.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block292


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 232, 31, 3⟩,
  ⟨1, 232, 31, 5⟩,
  ⟨1, 232, 31, 6⟩,
  ⟨1, 232, 31, 7⟩,
  ⟨1, 424, 31, 3⟩,
  ⟨1, 424, 31, 5⟩,
  ⟨1, 424, 31, 7⟩,
  ⟨1, 424, 31, 8⟩,
  ⟨1, 488, 31, 3⟩,
  ⟨1, 488, 31, 5⟩,
  ⟨1, 488, 31, 6⟩,
  ⟨1, 488, 31, 7⟩,
  ⟨1, 488, 31, 8⟩,
  ⟨1, 680, 31, 3⟩,
  ⟨1, 680, 31, 5⟩,
  ⟨1, 680, 31, 7⟩,
  ⟨1, 680, 31, 9⟩,
  ⟨1, 744, 31, 3⟩,
  ⟨1, 744, 31, 5⟩,
  ⟨1, 744, 31, 6⟩,
  ⟨1, 744, 31, 7⟩,
  ⟨1, 744, 31, 9⟩,
  ⟨1, 936, 31, 3⟩,
  ⟨1, 936, 31, 5⟩,
  ⟨1, 936, 31, 7⟩,
  ⟨1, 936, 31, 8⟩,
  ⟨1, 936, 31, 9⟩,
  ⟨1, 1000, 31, 3⟩,
  ⟨1, 1000, 31, 5⟩,
  ⟨1, 1000, 31, 6⟩,
  ⟨1, 1000, 31, 7⟩,
  ⟨1, 1000, 31, 8⟩,
  ⟨1, 1000, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block292
end

/- EN.Certificate.ReplayGluingRows.Block294.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block294


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨4, #[
  ⟨1, 248, 31, 3⟩,
  ⟨1, 248, 31, 4⟩,
  ⟨1, 248, 31, 5⟩,
  ⟨1, 248, 31, 6⟩,
  ⟨1, 248, 31, 7⟩,
  ⟨1, 440, 31, 3⟩,
  ⟨1, 440, 31, 4⟩,
  ⟨1, 440, 31, 5⟩,
  ⟨1, 440, 31, 7⟩,
  ⟨1, 440, 31, 8⟩,
  ⟨1, 504, 31, 3⟩,
  ⟨1, 504, 31, 4⟩,
  ⟨1, 504, 31, 5⟩,
  ⟨1, 504, 31, 6⟩,
  ⟨1, 504, 31, 7⟩,
  ⟨1, 504, 31, 8⟩,
  ⟨1, 696, 31, 3⟩,
  ⟨1, 696, 31, 4⟩,
  ⟨1, 696, 31, 5⟩,
  ⟨1, 696, 31, 7⟩,
  ⟨1, 696, 31, 9⟩,
  ⟨1, 760, 31, 3⟩,
  ⟨1, 760, 31, 4⟩,
  ⟨1, 760, 31, 5⟩,
  ⟨1, 760, 31, 6⟩,
  ⟨1, 760, 31, 7⟩,
  ⟨1, 760, 31, 9⟩,
  ⟨1, 952, 31, 3⟩,
  ⟨1, 952, 31, 4⟩,
  ⟨1, 952, 31, 5⟩,
  ⟨1, 952, 31, 7⟩,
  ⟨1, 952, 31, 8⟩,
  ⟨1, 952, 31, 9⟩,
  ⟨1, 1016, 31, 3⟩,
  ⟨1, 1016, 31, 4⟩,
  ⟨1, 1016, 31, 5⟩,
  ⟨1, 1016, 31, 6⟩,
  ⟨1, 1016, 31, 7⟩,
  ⟨1, 1016, 31, 8⟩,
  ⟨1, 1016, 31, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block294
end

/- EN.Certificate.ReplayGluingRows.Block297.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block297


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 15, 3, 0⟩,
  ⟨1, 31, 3, 0⟩,
  ⟨1, 31, 35, 0⟩,
  ⟨1, 31, 35, 4⟩,
  ⟨1, 271, 3, 0⟩,
  ⟨1, 271, 35, 0⟩,
  ⟨1, 271, 35, 8⟩,
  ⟨1, 287, 35, 0⟩,
  ⟨1, 287, 35, 4⟩,
  ⟨1, 287, 35, 8⟩,
  ⟨1, 2063, 3, 0⟩,
  ⟨1, 8207, 3, 0⟩,
  ⟨1, 16399, 3, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block297
end

/- EN.Certificate.ReplayGluingRows.Block298.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block298


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 15, 7, 0⟩,
  ⟨0, 15, 7, 1⟩,
  ⟨1, 31, 7, 0⟩,
  ⟨1, 31, 39, 0⟩,
  ⟨1, 31, 7, 1⟩,
  ⟨1, 31, 39, 1⟩,
  ⟨1, 31, 39, 4⟩,
  ⟨1, 271, 7, 0⟩,
  ⟨1, 271, 39, 0⟩,
  ⟨1, 271, 7, 1⟩,
  ⟨1, 271, 39, 1⟩,
  ⟨1, 271, 39, 8⟩,
  ⟨1, 287, 39, 0⟩,
  ⟨1, 287, 39, 1⟩,
  ⟨1, 287, 39, 4⟩,
  ⟨1, 287, 39, 8⟩,
  ⟨1, 2063, 7, 0⟩,
  ⟨1, 2063, 39, 0⟩,
  ⟨1, 2063, 7, 1⟩,
  ⟨1, 2063, 39, 1⟩,
  ⟨1, 2063, 39, 11⟩,
  ⟨1, 2079, 39, 0⟩,
  ⟨1, 2079, 39, 1⟩,
  ⟨1, 2079, 39, 4⟩,
  ⟨1, 2079, 39, 11⟩,
  ⟨1, 2319, 39, 0⟩,
  ⟨1, 2319, 39, 1⟩,
  ⟨1, 2319, 39, 8⟩,
  ⟨1, 2319, 39, 11⟩,
  ⟨1, 2335, 39, 0⟩,
  ⟨1, 2335, 39, 1⟩,
  ⟨1, 2335, 39, 4⟩,
  ⟨1, 2335, 39, 8⟩,
  ⟨1, 2335, 39, 11⟩,
  ⟨1, 8207, 7, 0⟩,
  ⟨1, 8207, 7, 1⟩,
  ⟨1, 16399, 7, 0⟩,
  ⟨1, 16399, 7, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block298
end

/- EN.Certificate.ReplayGluingRows.Block299.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block299


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 15, 15, 0⟩,
  ⟨0, 15, 15, 1⟩,
  ⟨0, 15, 15, 2⟩,
  ⟨1, 31, 15, 0⟩,
  ⟨1, 31, 47, 0⟩,
  ⟨1, 31, 15, 1⟩,
  ⟨1, 31, 47, 1⟩,
  ⟨1, 31, 15, 2⟩,
  ⟨1, 31, 47, 2⟩,
  ⟨1, 31, 47, 4⟩,
  ⟨1, 271, 15, 0⟩,
  ⟨1, 271, 47, 0⟩,
  ⟨1, 271, 15, 1⟩,
  ⟨1, 271, 47, 1⟩,
  ⟨1, 271, 15, 2⟩,
  ⟨1, 271, 47, 2⟩,
  ⟨1, 271, 47, 8⟩,
  ⟨1, 287, 47, 0⟩,
  ⟨1, 287, 47, 1⟩,
  ⟨1, 287, 47, 2⟩,
  ⟨1, 287, 47, 4⟩,
  ⟨1, 287, 47, 8⟩,
  ⟨1, 2063, 15, 0⟩,
  ⟨1, 2063, 47, 0⟩,
  ⟨1, 2063, 15, 1⟩,
  ⟨1, 2063, 47, 1⟩,
  ⟨1, 2063, 15, 2⟩,
  ⟨1, 2063, 47, 2⟩,
  ⟨1, 2063, 47, 11⟩,
  ⟨1, 2079, 47, 0⟩,
  ⟨1, 2079, 47, 1⟩,
  ⟨1, 2079, 47, 2⟩,
  ⟨1, 2079, 47, 4⟩,
  ⟨1, 2079, 47, 11⟩,
  ⟨1, 2319, 47, 0⟩,
  ⟨1, 2319, 47, 1⟩,
  ⟨1, 2319, 47, 2⟩,
  ⟨1, 2319, 47, 8⟩,
  ⟨1, 2319, 47, 11⟩,
  ⟨1, 2335, 47, 0⟩,
  ⟨1, 2335, 47, 1⟩,
  ⟨1, 2335, 47, 2⟩,
  ⟨1, 2335, 47, 4⟩,
  ⟨1, 2335, 47, 8⟩,
  ⟨1, 2335, 47, 11⟩,
  ⟨1, 8207, 15, 0⟩,
  ⟨1, 8207, 47, 0⟩,
  ⟨1, 8207, 15, 1⟩,
  ⟨1, 8207, 47, 1⟩,
  ⟨1, 8207, 15, 2⟩,
  ⟨1, 8207, 47, 2⟩,
  ⟨1, 8207, 47, 13⟩,
  ⟨1, 8223, 47, 0⟩,
  ⟨1, 8223, 47, 1⟩,
  ⟨1, 8223, 47, 2⟩,
  ⟨1, 8223, 47, 4⟩,
  ⟨1, 8223, 47, 13⟩,
  ⟨1, 8463, 47, 0⟩,
  ⟨1, 8463, 47, 1⟩,
  ⟨1, 8463, 47, 2⟩,
  ⟨1, 8463, 47, 8⟩,
  ⟨1, 8463, 47, 13⟩,
  ⟨1, 8479, 47, 0⟩,
  ⟨1, 8479, 47, 1⟩,
  ⟨1, 8479, 47, 2⟩,
  ⟨1, 8479, 47, 4⟩,
  ⟨1, 8479, 47, 8⟩,
  ⟨1, 8479, 47, 13⟩,
  ⟨1, 10255, 47, 0⟩,
  ⟨1, 10255, 47, 1⟩,
  ⟨1, 10255, 47, 2⟩,
  ⟨1, 10255, 47, 11⟩,
  ⟨1, 10255, 47, 13⟩,
  ⟨1, 10271, 47, 0⟩,
  ⟨1, 10271, 47, 1⟩,
  ⟨1, 10271, 47, 2⟩,
  ⟨1, 10271, 47, 4⟩,
  ⟨1, 10271, 47, 11⟩,
  ⟨1, 10271, 47, 13⟩,
  ⟨1, 10511, 47, 0⟩,
  ⟨1, 10511, 47, 1⟩,
  ⟨1, 10511, 47, 2⟩,
  ⟨1, 10511, 47, 8⟩,
  ⟨1, 10511, 47, 11⟩,
  ⟨1, 10511, 47, 13⟩,
  ⟨1, 10527, 47, 0⟩,
  ⟨1, 10527, 47, 1⟩,
  ⟨1, 10527, 47, 2⟩,
  ⟨1, 10527, 47, 4⟩,
  ⟨1, 10527, 47, 8⟩,
  ⟨1, 10527, 47, 11⟩,
  ⟨1, 10527, 47, 13⟩,
  ⟨1, 16399, 15, 0⟩,
  ⟨1, 16399, 15, 1⟩,
  ⟨1, 16399, 15, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block299
end

/- EN.Certificate.ReplayGluingRows.Block303.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block303


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 3, 0⟩,
  ⟨1, 61, 3, 0⟩,
  ⟨1, 61, 35, 0⟩,
  ⟨1, 61, 35, 4⟩,
  ⟨1, 301, 3, 0⟩,
  ⟨1, 301, 35, 0⟩,
  ⟨1, 301, 35, 8⟩,
  ⟨1, 317, 35, 0⟩,
  ⟨1, 317, 35, 4⟩,
  ⟨1, 317, 35, 8⟩,
  ⟨1, 2093, 3, 0⟩,
  ⟨1, 8237, 3, 0⟩,
  ⟨1, 16429, 3, 0⟩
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

end EN.Certificate.ReplayGluingRows.Block303
end

/- EN.Certificate.ReplayGluingRows.Block305.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block305


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 6, 4⟩,
  ⟨1, 61, 6, 5⟩,
  ⟨1, 301, 6, 5⟩,
  ⟨1, 301, 38, 5⟩,
  ⟨1, 301, 38, 8⟩,
  ⟨1, 2093, 6, 5⟩,
  ⟨1, 2093, 38, 5⟩,
  ⟨1, 2093, 38, 11⟩,
  ⟨1, 2349, 38, 5⟩,
  ⟨1, 2349, 38, 8⟩,
  ⟨1, 2349, 38, 11⟩,
  ⟨1, 8237, 6, 5⟩,
  ⟨1, 16429, 6, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block305
end

/- EN.Certificate.ReplayGluingRows.Block306.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block306


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 7, 0⟩,
  ⟨0, 29, 7, 4⟩,
  ⟨1, 61, 7, 0⟩,
  ⟨1, 61, 39, 0⟩,
  ⟨1, 61, 39, 4⟩,
  ⟨1, 61, 7, 5⟩,
  ⟨1, 61, 39, 5⟩,
  ⟨1, 301, 7, 0⟩,
  ⟨1, 301, 39, 0⟩,
  ⟨1, 301, 7, 5⟩,
  ⟨1, 301, 39, 5⟩,
  ⟨1, 301, 39, 8⟩,
  ⟨1, 317, 39, 0⟩,
  ⟨1, 317, 39, 4⟩,
  ⟨1, 317, 39, 5⟩,
  ⟨1, 317, 39, 8⟩,
  ⟨1, 2093, 7, 0⟩,
  ⟨1, 2093, 39, 0⟩,
  ⟨1, 2093, 7, 5⟩,
  ⟨1, 2093, 39, 5⟩,
  ⟨1, 2093, 39, 11⟩,
  ⟨1, 2109, 39, 0⟩,
  ⟨1, 2109, 39, 4⟩,
  ⟨1, 2109, 39, 5⟩,
  ⟨1, 2109, 39, 11⟩,
  ⟨1, 2349, 39, 0⟩,
  ⟨1, 2349, 39, 5⟩,
  ⟨1, 2349, 39, 8⟩,
  ⟨1, 2349, 39, 11⟩,
  ⟨1, 2365, 39, 0⟩,
  ⟨1, 2365, 39, 4⟩,
  ⟨1, 2365, 39, 5⟩,
  ⟨1, 2365, 39, 8⟩,
  ⟨1, 2365, 39, 11⟩,
  ⟨1, 8237, 7, 0⟩,
  ⟨1, 8237, 7, 5⟩,
  ⟨1, 16429, 7, 0⟩,
  ⟨1, 16429, 7, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block306
end

/- EN.Certificate.ReplayGluingRows.Block308.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block308


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 9, 2⟩,
  ⟨1, 61, 9, 2⟩,
  ⟨1, 61, 41, 2⟩,
  ⟨1, 61, 41, 4⟩,
  ⟨1, 301, 9, 2⟩,
  ⟨1, 2093, 9, 2⟩,
  ⟨1, 8237, 9, 2⟩,
  ⟨1, 8237, 41, 2⟩,
  ⟨1, 8237, 41, 13⟩,
  ⟨1, 8253, 41, 2⟩,
  ⟨1, 8253, 41, 4⟩,
  ⟨1, 8253, 41, 13⟩,
  ⟨1, 16429, 9, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block308
end
