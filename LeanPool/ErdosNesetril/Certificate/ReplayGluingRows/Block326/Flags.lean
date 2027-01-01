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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 326. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block326.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block326


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 59, 7, 0⟩,
  ⟨0, 59, 7, 1⟩,
  ⟨0, 59, 7, 4⟩,
  ⟨1, 123, 7, 0⟩,
  ⟨1, 123, 39, 0⟩,
  ⟨1, 123, 7, 1⟩,
  ⟨1, 123, 39, 1⟩,
  ⟨1, 123, 39, 4⟩,
  ⟨1, 123, 7, 5⟩,
  ⟨1, 123, 39, 5⟩,
  ⟨1, 363, 7, 0⟩,
  ⟨1, 363, 39, 0⟩,
  ⟨1, 363, 7, 1⟩,
  ⟨1, 363, 39, 1⟩,
  ⟨1, 363, 7, 5⟩,
  ⟨1, 363, 39, 5⟩,
  ⟨1, 363, 39, 8⟩,
  ⟨1, 379, 39, 0⟩,
  ⟨1, 379, 39, 1⟩,
  ⟨1, 379, 39, 4⟩,
  ⟨1, 379, 39, 5⟩,
  ⟨1, 379, 39, 8⟩,
  ⟨1, 2155, 7, 0⟩,
  ⟨1, 2155, 39, 0⟩,
  ⟨1, 2155, 7, 1⟩,
  ⟨1, 2155, 39, 1⟩,
  ⟨1, 2155, 7, 5⟩,
  ⟨1, 2155, 39, 5⟩,
  ⟨1, 2155, 39, 11⟩,
  ⟨1, 2171, 39, 0⟩,
  ⟨1, 2171, 39, 1⟩,
  ⟨1, 2171, 39, 4⟩,
  ⟨1, 2171, 39, 5⟩,
  ⟨1, 2171, 39, 11⟩,
  ⟨1, 2411, 39, 0⟩,
  ⟨1, 2411, 39, 1⟩,
  ⟨1, 2411, 39, 5⟩,
  ⟨1, 2411, 39, 8⟩,
  ⟨1, 2411, 39, 11⟩,
  ⟨1, 2427, 39, 0⟩,
  ⟨1, 2427, 39, 1⟩,
  ⟨1, 2427, 39, 4⟩,
  ⟨1, 2427, 39, 5⟩,
  ⟨1, 2427, 39, 8⟩,
  ⟨1, 2427, 39, 11⟩,
  ⟨1, 8299, 7, 0⟩,
  ⟨1, 8299, 7, 1⟩,
  ⟨1, 8299, 7, 5⟩,
  ⟨1, 16491, 7, 0⟩,
  ⟨1, 16491, 7, 1⟩,
  ⟨1, 16491, 7, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block326
end

/- EN.Certificate.ReplayGluingRows.Block327.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block327


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 59, 15, 0⟩,
  ⟨0, 59, 15, 1⟩,
  ⟨0, 59, 15, 4⟩,
  ⟨0, 59, 15, 5⟩,
  ⟨1, 123, 15, 0⟩,
  ⟨1, 123, 47, 0⟩,
  ⟨1, 123, 15, 1⟩,
  ⟨1, 123, 47, 1⟩,
  ⟨1, 123, 47, 4⟩,
  ⟨1, 123, 15, 5⟩,
  ⟨1, 123, 47, 5⟩,
  ⟨1, 123, 15, 6⟩,
  ⟨1, 123, 47, 6⟩,
  ⟨1, 363, 15, 0⟩,
  ⟨1, 363, 47, 0⟩,
  ⟨1, 363, 15, 1⟩,
  ⟨1, 363, 47, 1⟩,
  ⟨1, 363, 15, 5⟩,
  ⟨1, 363, 47, 5⟩,
  ⟨1, 363, 15, 6⟩,
  ⟨1, 363, 47, 6⟩,
  ⟨1, 363, 47, 8⟩,
  ⟨1, 379, 47, 0⟩,
  ⟨1, 379, 47, 1⟩,
  ⟨1, 379, 47, 4⟩,
  ⟨1, 379, 47, 5⟩,
  ⟨1, 379, 47, 6⟩,
  ⟨1, 379, 47, 8⟩,
  ⟨1, 2155, 15, 0⟩,
  ⟨1, 2155, 47, 0⟩,
  ⟨1, 2155, 15, 1⟩,
  ⟨1, 2155, 47, 1⟩,
  ⟨1, 2155, 15, 5⟩,
  ⟨1, 2155, 47, 5⟩,
  ⟨1, 2155, 15, 6⟩,
  ⟨1, 2155, 47, 6⟩,
  ⟨1, 2155, 47, 11⟩,
  ⟨1, 2171, 47, 0⟩,
  ⟨1, 2171, 47, 1⟩,
  ⟨1, 2171, 47, 4⟩,
  ⟨1, 2171, 47, 5⟩,
  ⟨1, 2171, 47, 6⟩,
  ⟨1, 2171, 47, 11⟩,
  ⟨1, 2411, 47, 0⟩,
  ⟨1, 2411, 47, 1⟩,
  ⟨1, 2411, 47, 5⟩,
  ⟨1, 2411, 47, 6⟩,
  ⟨1, 2411, 47, 8⟩,
  ⟨1, 2411, 47, 11⟩,
  ⟨1, 2427, 47, 0⟩,
  ⟨1, 2427, 47, 1⟩,
  ⟨1, 2427, 47, 4⟩,
  ⟨1, 2427, 47, 5⟩,
  ⟨1, 2427, 47, 6⟩,
  ⟨1, 2427, 47, 8⟩,
  ⟨1, 2427, 47, 11⟩,
  ⟨1, 8299, 15, 0⟩,
  ⟨1, 8299, 47, 0⟩,
  ⟨1, 8299, 15, 1⟩,
  ⟨1, 8299, 47, 1⟩,
  ⟨1, 8299, 15, 5⟩,
  ⟨1, 8299, 47, 5⟩,
  ⟨1, 8299, 15, 6⟩,
  ⟨1, 8299, 47, 6⟩,
  ⟨1, 8299, 47, 13⟩,
  ⟨1, 8315, 47, 0⟩,
  ⟨1, 8315, 47, 1⟩,
  ⟨1, 8315, 47, 4⟩,
  ⟨1, 8315, 47, 5⟩,
  ⟨1, 8315, 47, 6⟩,
  ⟨1, 8315, 47, 13⟩,
  ⟨1, 8555, 47, 0⟩,
  ⟨1, 8555, 47, 1⟩,
  ⟨1, 8555, 47, 5⟩,
  ⟨1, 8555, 47, 6⟩,
  ⟨1, 8555, 47, 8⟩,
  ⟨1, 8555, 47, 13⟩,
  ⟨1, 8571, 47, 0⟩,
  ⟨1, 8571, 47, 1⟩,
  ⟨1, 8571, 47, 4⟩,
  ⟨1, 8571, 47, 5⟩,
  ⟨1, 8571, 47, 6⟩,
  ⟨1, 8571, 47, 8⟩,
  ⟨1, 8571, 47, 13⟩,
  ⟨1, 10347, 47, 0⟩,
  ⟨1, 10347, 47, 1⟩,
  ⟨1, 10347, 47, 5⟩,
  ⟨1, 10347, 47, 6⟩,
  ⟨1, 10347, 47, 11⟩,
  ⟨1, 10347, 47, 13⟩,
  ⟨1, 10363, 47, 0⟩,
  ⟨1, 10363, 47, 1⟩,
  ⟨1, 10363, 47, 4⟩,
  ⟨1, 10363, 47, 5⟩,
  ⟨1, 10363, 47, 6⟩,
  ⟨1, 10363, 47, 11⟩,
  ⟨1, 10363, 47, 13⟩,
  ⟨1, 10603, 47, 0⟩,
  ⟨1, 10603, 47, 1⟩,
  ⟨1, 10603, 47, 5⟩,
  ⟨1, 10603, 47, 6⟩,
  ⟨1, 10603, 47, 8⟩,
  ⟨1, 10603, 47, 11⟩,
  ⟨1, 10603, 47, 13⟩,
  ⟨1, 10619, 47, 0⟩,
  ⟨1, 10619, 47, 1⟩,
  ⟨1, 10619, 47, 4⟩,
  ⟨1, 10619, 47, 5⟩,
  ⟨1, 10619, 47, 6⟩,
  ⟨1, 10619, 47, 8⟩,
  ⟨1, 10619, 47, 11⟩,
  ⟨1, 10619, 47, 13⟩,
  ⟨1, 16491, 15, 0⟩,
  ⟨1, 16491, 15, 1⟩,
  ⟨1, 16491, 15, 5⟩,
  ⟨1, 16491, 15, 6⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block327
end

/- EN.Certificate.ReplayGluingRows.Block329.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block329


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 62, 15, 1⟩,
  ⟨0, 62, 15, 2⟩,
  ⟨0, 62, 15, 4⟩,
  ⟨0, 62, 15, 5⟩,
  ⟨1, 126, 15, 1⟩,
  ⟨1, 126, 47, 1⟩,
  ⟨1, 126, 15, 2⟩,
  ⟨1, 126, 47, 2⟩,
  ⟨1, 126, 47, 4⟩,
  ⟨1, 126, 15, 5⟩,
  ⟨1, 126, 47, 5⟩,
  ⟨1, 126, 15, 6⟩,
  ⟨1, 126, 47, 6⟩,
  ⟨1, 366, 15, 1⟩,
  ⟨1, 366, 47, 1⟩,
  ⟨1, 366, 15, 2⟩,
  ⟨1, 366, 47, 2⟩,
  ⟨1, 366, 15, 5⟩,
  ⟨1, 366, 47, 5⟩,
  ⟨1, 366, 15, 6⟩,
  ⟨1, 366, 47, 6⟩,
  ⟨1, 366, 47, 8⟩,
  ⟨1, 382, 47, 1⟩,
  ⟨1, 382, 47, 2⟩,
  ⟨1, 382, 47, 4⟩,
  ⟨1, 382, 47, 5⟩,
  ⟨1, 382, 47, 6⟩,
  ⟨1, 382, 47, 8⟩,
  ⟨1, 2158, 15, 1⟩,
  ⟨1, 2158, 47, 1⟩,
  ⟨1, 2158, 15, 2⟩,
  ⟨1, 2158, 47, 2⟩,
  ⟨1, 2158, 15, 5⟩,
  ⟨1, 2158, 47, 5⟩,
  ⟨1, 2158, 15, 6⟩,
  ⟨1, 2158, 47, 6⟩,
  ⟨1, 2158, 47, 11⟩,
  ⟨1, 2174, 47, 1⟩,
  ⟨1, 2174, 47, 2⟩,
  ⟨1, 2174, 47, 4⟩,
  ⟨1, 2174, 47, 5⟩,
  ⟨1, 2174, 47, 6⟩,
  ⟨1, 2174, 47, 11⟩,
  ⟨1, 2414, 47, 1⟩,
  ⟨1, 2414, 47, 2⟩,
  ⟨1, 2414, 47, 5⟩,
  ⟨1, 2414, 47, 6⟩,
  ⟨1, 2414, 47, 8⟩,
  ⟨1, 2414, 47, 11⟩,
  ⟨1, 2430, 47, 1⟩,
  ⟨1, 2430, 47, 2⟩,
  ⟨1, 2430, 47, 4⟩,
  ⟨1, 2430, 47, 5⟩,
  ⟨1, 2430, 47, 6⟩,
  ⟨1, 2430, 47, 8⟩,
  ⟨1, 2430, 47, 11⟩,
  ⟨1, 8302, 15, 1⟩,
  ⟨1, 8302, 47, 1⟩,
  ⟨1, 8302, 15, 2⟩,
  ⟨1, 8302, 47, 2⟩,
  ⟨1, 8302, 15, 5⟩,
  ⟨1, 8302, 47, 5⟩,
  ⟨1, 8302, 15, 6⟩,
  ⟨1, 8302, 47, 6⟩,
  ⟨1, 8302, 47, 13⟩,
  ⟨1, 8318, 47, 1⟩,
  ⟨1, 8318, 47, 2⟩,
  ⟨1, 8318, 47, 4⟩,
  ⟨1, 8318, 47, 5⟩,
  ⟨1, 8318, 47, 6⟩,
  ⟨1, 8318, 47, 13⟩,
  ⟨1, 8558, 47, 1⟩,
  ⟨1, 8558, 47, 2⟩,
  ⟨1, 8558, 47, 5⟩,
  ⟨1, 8558, 47, 6⟩,
  ⟨1, 8558, 47, 8⟩,
  ⟨1, 8558, 47, 13⟩,
  ⟨1, 8574, 47, 1⟩,
  ⟨1, 8574, 47, 2⟩,
  ⟨1, 8574, 47, 4⟩,
  ⟨1, 8574, 47, 5⟩,
  ⟨1, 8574, 47, 6⟩,
  ⟨1, 8574, 47, 8⟩,
  ⟨1, 8574, 47, 13⟩,
  ⟨1, 10350, 47, 1⟩,
  ⟨1, 10350, 47, 2⟩,
  ⟨1, 10350, 47, 5⟩,
  ⟨1, 10350, 47, 6⟩,
  ⟨1, 10350, 47, 11⟩,
  ⟨1, 10350, 47, 13⟩,
  ⟨1, 10366, 47, 1⟩,
  ⟨1, 10366, 47, 2⟩,
  ⟨1, 10366, 47, 4⟩,
  ⟨1, 10366, 47, 5⟩,
  ⟨1, 10366, 47, 6⟩,
  ⟨1, 10366, 47, 11⟩,
  ⟨1, 10366, 47, 13⟩,
  ⟨1, 10606, 47, 1⟩,
  ⟨1, 10606, 47, 2⟩,
  ⟨1, 10606, 47, 5⟩,
  ⟨1, 10606, 47, 6⟩,
  ⟨1, 10606, 47, 8⟩,
  ⟨1, 10606, 47, 11⟩,
  ⟨1, 10606, 47, 13⟩,
  ⟨1, 10622, 47, 1⟩,
  ⟨1, 10622, 47, 2⟩,
  ⟨1, 10622, 47, 4⟩,
  ⟨1, 10622, 47, 5⟩,
  ⟨1, 10622, 47, 6⟩,
  ⟨1, 10622, 47, 8⟩,
  ⟨1, 10622, 47, 11⟩,
  ⟨1, 10622, 47, 13⟩,
  ⟨1, 16494, 15, 1⟩,
  ⟨1, 16494, 15, 2⟩,
  ⟨1, 16494, 15, 5⟩,
  ⟨1, 16494, 15, 6⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block329
end

/- EN.Certificate.ReplayGluingRows.Block335.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block335


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 185, 14, 4⟩,
  ⟨0, 185, 14, 5⟩,
  ⟨0, 185, 14, 7⟩,
  ⟨1, 633, 14, 5⟩,
  ⟨1, 633, 14, 6⟩,
  ⟨1, 633, 14, 9⟩,
  ⟨1, 873, 14, 5⟩,
  ⟨1, 873, 46, 5⟩,
  ⟨1, 873, 14, 6⟩,
  ⟨1, 873, 46, 6⟩,
  ⟨1, 873, 46, 8⟩,
  ⟨1, 873, 14, 9⟩,
  ⟨1, 873, 46, 9⟩,
  ⟨1, 2665, 14, 5⟩,
  ⟨1, 2665, 46, 5⟩,
  ⟨1, 2665, 14, 6⟩,
  ⟨1, 2665, 46, 6⟩,
  ⟨1, 2665, 14, 9⟩,
  ⟨1, 2665, 46, 9⟩,
  ⟨1, 2665, 46, 11⟩,
  ⟨1, 2921, 46, 5⟩,
  ⟨1, 2921, 46, 6⟩,
  ⟨1, 2921, 46, 8⟩,
  ⟨1, 2921, 46, 9⟩,
  ⟨1, 2921, 46, 11⟩,
  ⟨1, 8809, 14, 5⟩,
  ⟨1, 8809, 46, 5⟩,
  ⟨1, 8809, 14, 6⟩,
  ⟨1, 8809, 46, 6⟩,
  ⟨1, 8809, 14, 9⟩,
  ⟨1, 8809, 46, 9⟩,
  ⟨1, 8809, 46, 13⟩,
  ⟨1, 9065, 46, 5⟩,
  ⟨1, 9065, 46, 6⟩,
  ⟨1, 9065, 46, 8⟩,
  ⟨1, 9065, 46, 9⟩,
  ⟨1, 9065, 46, 13⟩,
  ⟨1, 10857, 46, 5⟩,
  ⟨1, 10857, 46, 6⟩,
  ⟨1, 10857, 46, 9⟩,
  ⟨1, 10857, 46, 11⟩,
  ⟨1, 10857, 46, 13⟩,
  ⟨1, 11113, 46, 5⟩,
  ⟨1, 11113, 46, 6⟩,
  ⟨1, 11113, 46, 8⟩,
  ⟨1, 11113, 46, 9⟩,
  ⟨1, 11113, 46, 11⟩,
  ⟨1, 11113, 46, 13⟩,
  ⟨1, 17001, 14, 5⟩,
  ⟨1, 17001, 14, 6⟩,
  ⟨1, 17001, 14, 9⟩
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

end EN.Certificate.ReplayGluingRows.Block335
end

/- EN.Certificate.ReplayGluingRows.Block336.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block336


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 185, 15, 0⟩,
  ⟨0, 185, 15, 4⟩,
  ⟨0, 185, 15, 5⟩,
  ⟨0, 185, 15, 7⟩,
  ⟨1, 633, 15, 0⟩,
  ⟨1, 633, 47, 0⟩,
  ⟨1, 633, 47, 4⟩,
  ⟨1, 633, 15, 5⟩,
  ⟨1, 633, 47, 5⟩,
  ⟨1, 633, 15, 6⟩,
  ⟨1, 633, 47, 6⟩,
  ⟨1, 633, 15, 9⟩,
  ⟨1, 633, 47, 9⟩,
  ⟨1, 873, 15, 0⟩,
  ⟨1, 873, 47, 0⟩,
  ⟨1, 873, 15, 5⟩,
  ⟨1, 873, 47, 5⟩,
  ⟨1, 873, 15, 6⟩,
  ⟨1, 873, 47, 6⟩,
  ⟨1, 873, 47, 8⟩,
  ⟨1, 873, 15, 9⟩,
  ⟨1, 873, 47, 9⟩,
  ⟨1, 889, 47, 0⟩,
  ⟨1, 889, 47, 4⟩,
  ⟨1, 889, 47, 5⟩,
  ⟨1, 889, 47, 6⟩,
  ⟨1, 889, 47, 8⟩,
  ⟨1, 889, 47, 9⟩,
  ⟨1, 2665, 15, 0⟩,
  ⟨1, 2665, 47, 0⟩,
  ⟨1, 2665, 15, 5⟩,
  ⟨1, 2665, 47, 5⟩,
  ⟨1, 2665, 15, 6⟩,
  ⟨1, 2665, 47, 6⟩,
  ⟨1, 2665, 15, 9⟩,
  ⟨1, 2665, 47, 9⟩,
  ⟨1, 2665, 47, 11⟩,
  ⟨1, 2681, 47, 0⟩,
  ⟨1, 2681, 47, 4⟩,
  ⟨1, 2681, 47, 5⟩,
  ⟨1, 2681, 47, 6⟩,
  ⟨1, 2681, 47, 9⟩,
  ⟨1, 2681, 47, 11⟩,
  ⟨1, 2921, 47, 0⟩,
  ⟨1, 2921, 47, 5⟩,
  ⟨1, 2921, 47, 6⟩,
  ⟨1, 2921, 47, 8⟩,
  ⟨1, 2921, 47, 9⟩,
  ⟨1, 2921, 47, 11⟩,
  ⟨1, 2937, 47, 0⟩,
  ⟨1, 2937, 47, 4⟩,
  ⟨1, 2937, 47, 5⟩,
  ⟨1, 2937, 47, 6⟩,
  ⟨1, 2937, 47, 8⟩,
  ⟨1, 2937, 47, 9⟩,
  ⟨1, 2937, 47, 11⟩,
  ⟨1, 8809, 15, 0⟩,
  ⟨1, 8809, 47, 0⟩,
  ⟨1, 8809, 15, 5⟩,
  ⟨1, 8809, 47, 5⟩,
  ⟨1, 8809, 15, 6⟩,
  ⟨1, 8809, 47, 6⟩,
  ⟨1, 8809, 15, 9⟩,
  ⟨1, 8809, 47, 9⟩,
  ⟨1, 8809, 47, 13⟩,
  ⟨1, 8825, 47, 0⟩,
  ⟨1, 8825, 47, 4⟩,
  ⟨1, 8825, 47, 5⟩,
  ⟨1, 8825, 47, 6⟩,
  ⟨1, 8825, 47, 9⟩,
  ⟨1, 8825, 47, 13⟩,
  ⟨1, 9065, 47, 0⟩,
  ⟨1, 9065, 47, 5⟩,
  ⟨1, 9065, 47, 6⟩,
  ⟨1, 9065, 47, 8⟩,
  ⟨1, 9065, 47, 9⟩,
  ⟨1, 9065, 47, 13⟩,
  ⟨1, 9081, 47, 0⟩,
  ⟨1, 9081, 47, 4⟩,
  ⟨1, 9081, 47, 5⟩,
  ⟨1, 9081, 47, 6⟩,
  ⟨1, 9081, 47, 8⟩,
  ⟨1, 9081, 47, 9⟩,
  ⟨1, 9081, 47, 13⟩,
  ⟨1, 10857, 47, 0⟩,
  ⟨1, 10857, 47, 5⟩,
  ⟨1, 10857, 47, 6⟩,
  ⟨1, 10857, 47, 9⟩,
  ⟨1, 10857, 47, 11⟩,
  ⟨1, 10857, 47, 13⟩,
  ⟨1, 10873, 47, 0⟩,
  ⟨1, 10873, 47, 4⟩,
  ⟨1, 10873, 47, 5⟩,
  ⟨1, 10873, 47, 6⟩,
  ⟨1, 10873, 47, 9⟩,
  ⟨1, 10873, 47, 11⟩,
  ⟨1, 10873, 47, 13⟩,
  ⟨1, 11113, 47, 0⟩,
  ⟨1, 11113, 47, 5⟩,
  ⟨1, 11113, 47, 6⟩,
  ⟨1, 11113, 47, 8⟩,
  ⟨1, 11113, 47, 9⟩,
  ⟨1, 11113, 47, 11⟩,
  ⟨1, 11113, 47, 13⟩,
  ⟨1, 11129, 47, 0⟩,
  ⟨1, 11129, 47, 4⟩,
  ⟨1, 11129, 47, 5⟩,
  ⟨1, 11129, 47, 6⟩,
  ⟨1, 11129, 47, 8⟩,
  ⟨1, 11129, 47, 9⟩,
  ⟨1, 11129, 47, 11⟩,
  ⟨1, 11129, 47, 13⟩,
  ⟨1, 17001, 15, 0⟩,
  ⟨1, 17001, 15, 5⟩,
  ⟨1, 17001, 15, 6⟩,
  ⟨1, 17001, 15, 9⟩
], #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  decide +kernel

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block336
end
