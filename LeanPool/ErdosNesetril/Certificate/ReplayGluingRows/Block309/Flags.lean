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

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 309. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block309.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block309


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 11, 0⟩,
  ⟨0, 29, 11, 2⟩,
  ⟨1, 61, 11, 0⟩,
  ⟨1, 61, 43, 0⟩,
  ⟨1, 61, 11, 2⟩,
  ⟨1, 61, 43, 2⟩,
  ⟨1, 61, 43, 4⟩,
  ⟨1, 301, 11, 0⟩,
  ⟨1, 301, 43, 0⟩,
  ⟨1, 301, 11, 2⟩,
  ⟨1, 301, 43, 2⟩,
  ⟨1, 301, 43, 8⟩,
  ⟨1, 317, 43, 0⟩,
  ⟨1, 317, 43, 2⟩,
  ⟨1, 317, 43, 4⟩,
  ⟨1, 317, 43, 8⟩,
  ⟨1, 2093, 11, 0⟩,
  ⟨1, 2093, 11, 2⟩,
  ⟨1, 8237, 11, 0⟩,
  ⟨1, 8237, 43, 0⟩,
  ⟨1, 8237, 11, 2⟩,
  ⟨1, 8237, 43, 2⟩,
  ⟨1, 8237, 43, 13⟩,
  ⟨1, 8253, 43, 0⟩,
  ⟨1, 8253, 43, 2⟩,
  ⟨1, 8253, 43, 4⟩,
  ⟨1, 8253, 43, 13⟩,
  ⟨1, 8493, 43, 0⟩,
  ⟨1, 8493, 43, 2⟩,
  ⟨1, 8493, 43, 8⟩,
  ⟨1, 8493, 43, 13⟩,
  ⟨1, 8509, 43, 0⟩,
  ⟨1, 8509, 43, 2⟩,
  ⟨1, 8509, 43, 4⟩,
  ⟨1, 8509, 43, 8⟩,
  ⟨1, 8509, 43, 13⟩,
  ⟨1, 16429, 11, 0⟩,
  ⟨1, 16429, 11, 2⟩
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

end EN.Certificate.ReplayGluingRows.Block309
end

/- EN.Certificate.ReplayGluingRows.Block310.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block310


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 15, 0⟩,
  ⟨0, 29, 15, 2⟩,
  ⟨0, 29, 15, 4⟩,
  ⟨1, 61, 15, 0⟩,
  ⟨1, 61, 47, 0⟩,
  ⟨1, 61, 15, 2⟩,
  ⟨1, 61, 47, 2⟩,
  ⟨1, 61, 47, 4⟩,
  ⟨1, 61, 15, 5⟩,
  ⟨1, 61, 47, 5⟩,
  ⟨1, 301, 15, 0⟩,
  ⟨1, 301, 47, 0⟩,
  ⟨1, 301, 15, 2⟩,
  ⟨1, 301, 47, 2⟩,
  ⟨1, 301, 15, 5⟩,
  ⟨1, 301, 47, 5⟩,
  ⟨1, 301, 47, 8⟩,
  ⟨1, 317, 47, 0⟩,
  ⟨1, 317, 47, 2⟩,
  ⟨1, 317, 47, 4⟩,
  ⟨1, 317, 47, 5⟩,
  ⟨1, 317, 47, 8⟩,
  ⟨1, 2093, 15, 0⟩,
  ⟨1, 2093, 47, 0⟩,
  ⟨1, 2093, 15, 2⟩,
  ⟨1, 2093, 47, 2⟩,
  ⟨1, 2093, 15, 5⟩,
  ⟨1, 2093, 47, 5⟩,
  ⟨1, 2093, 47, 11⟩,
  ⟨1, 2109, 47, 0⟩,
  ⟨1, 2109, 47, 2⟩,
  ⟨1, 2109, 47, 4⟩,
  ⟨1, 2109, 47, 5⟩,
  ⟨1, 2109, 47, 11⟩,
  ⟨1, 2349, 47, 0⟩,
  ⟨1, 2349, 47, 2⟩,
  ⟨1, 2349, 47, 5⟩,
  ⟨1, 2349, 47, 8⟩,
  ⟨1, 2349, 47, 11⟩,
  ⟨1, 2365, 47, 0⟩,
  ⟨1, 2365, 47, 2⟩,
  ⟨1, 2365, 47, 4⟩,
  ⟨1, 2365, 47, 5⟩,
  ⟨1, 2365, 47, 8⟩,
  ⟨1, 2365, 47, 11⟩,
  ⟨1, 8237, 15, 0⟩,
  ⟨1, 8237, 47, 0⟩,
  ⟨1, 8237, 15, 2⟩,
  ⟨1, 8237, 47, 2⟩,
  ⟨1, 8237, 15, 5⟩,
  ⟨1, 8237, 47, 5⟩,
  ⟨1, 8237, 47, 13⟩,
  ⟨1, 8253, 47, 0⟩,
  ⟨1, 8253, 47, 2⟩,
  ⟨1, 8253, 47, 4⟩,
  ⟨1, 8253, 47, 5⟩,
  ⟨1, 8253, 47, 13⟩,
  ⟨1, 8493, 47, 0⟩,
  ⟨1, 8493, 47, 2⟩,
  ⟨1, 8493, 47, 5⟩,
  ⟨1, 8493, 47, 8⟩,
  ⟨1, 8493, 47, 13⟩,
  ⟨1, 8509, 47, 0⟩,
  ⟨1, 8509, 47, 2⟩,
  ⟨1, 8509, 47, 4⟩,
  ⟨1, 8509, 47, 5⟩,
  ⟨1, 8509, 47, 8⟩,
  ⟨1, 8509, 47, 13⟩,
  ⟨1, 10285, 47, 0⟩,
  ⟨1, 10285, 47, 2⟩,
  ⟨1, 10285, 47, 5⟩,
  ⟨1, 10285, 47, 11⟩,
  ⟨1, 10285, 47, 13⟩,
  ⟨1, 10301, 47, 0⟩,
  ⟨1, 10301, 47, 2⟩,
  ⟨1, 10301, 47, 4⟩,
  ⟨1, 10301, 47, 5⟩,
  ⟨1, 10301, 47, 11⟩,
  ⟨1, 10301, 47, 13⟩,
  ⟨1, 10541, 47, 0⟩,
  ⟨1, 10541, 47, 2⟩,
  ⟨1, 10541, 47, 5⟩,
  ⟨1, 10541, 47, 8⟩,
  ⟨1, 10541, 47, 11⟩,
  ⟨1, 10541, 47, 13⟩,
  ⟨1, 10557, 47, 0⟩,
  ⟨1, 10557, 47, 2⟩,
  ⟨1, 10557, 47, 4⟩,
  ⟨1, 10557, 47, 5⟩,
  ⟨1, 10557, 47, 8⟩,
  ⟨1, 10557, 47, 11⟩,
  ⟨1, 10557, 47, 13⟩,
  ⟨1, 16429, 15, 0⟩,
  ⟨1, 16429, 15, 2⟩,
  ⟨1, 16429, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block310
end

/- EN.Certificate.ReplayGluingRows.Block311.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block311


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 25, 2⟩,
  ⟨0, 29, 25, 3⟩,
  ⟨1, 61, 25, 2⟩,
  ⟨1, 61, 57, 2⟩,
  ⟨1, 61, 25, 3⟩,
  ⟨1, 61, 57, 3⟩,
  ⟨1, 61, 57, 4⟩,
  ⟨1, 301, 25, 2⟩,
  ⟨1, 301, 25, 3⟩,
  ⟨1, 2093, 25, 2⟩,
  ⟨1, 2093, 25, 3⟩,
  ⟨1, 8237, 25, 2⟩,
  ⟨1, 8237, 57, 2⟩,
  ⟨1, 8237, 25, 3⟩,
  ⟨1, 8237, 57, 3⟩,
  ⟨1, 8237, 57, 13⟩,
  ⟨1, 8253, 57, 2⟩,
  ⟨1, 8253, 57, 3⟩,
  ⟨1, 8253, 57, 4⟩,
  ⟨1, 8253, 57, 13⟩,
  ⟨1, 16429, 25, 2⟩,
  ⟨1, 16429, 57, 2⟩,
  ⟨1, 16429, 25, 3⟩,
  ⟨1, 16429, 57, 3⟩,
  ⟨1, 16429, 57, 14⟩,
  ⟨1, 16445, 57, 2⟩,
  ⟨1, 16445, 57, 3⟩,
  ⟨1, 16445, 57, 4⟩,
  ⟨1, 16445, 57, 14⟩,
  ⟨1, 24621, 57, 2⟩,
  ⟨1, 24621, 57, 3⟩,
  ⟨1, 24621, 57, 13⟩,
  ⟨1, 24621, 57, 14⟩,
  ⟨1, 24637, 57, 2⟩,
  ⟨1, 24637, 57, 3⟩,
  ⟨1, 24637, 57, 4⟩,
  ⟨1, 24637, 57, 13⟩,
  ⟨1, 24637, 57, 14⟩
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

end EN.Certificate.ReplayGluingRows.Block311
end

/- EN.Certificate.ReplayGluingRows.Block312.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block312


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 29, 27, 0⟩,
  ⟨0, 29, 27, 2⟩,
  ⟨0, 29, 27, 3⟩,
  ⟨1, 61, 27, 0⟩,
  ⟨1, 61, 59, 0⟩,
  ⟨1, 61, 27, 2⟩,
  ⟨1, 61, 59, 2⟩,
  ⟨1, 61, 27, 3⟩,
  ⟨1, 61, 59, 3⟩,
  ⟨1, 61, 59, 4⟩,
  ⟨1, 301, 27, 0⟩,
  ⟨1, 301, 59, 0⟩,
  ⟨1, 301, 27, 2⟩,
  ⟨1, 301, 59, 2⟩,
  ⟨1, 301, 27, 3⟩,
  ⟨1, 301, 59, 3⟩,
  ⟨1, 301, 59, 8⟩,
  ⟨1, 317, 59, 0⟩,
  ⟨1, 317, 59, 2⟩,
  ⟨1, 317, 59, 3⟩,
  ⟨1, 317, 59, 4⟩,
  ⟨1, 317, 59, 8⟩,
  ⟨1, 2093, 27, 0⟩,
  ⟨1, 2093, 27, 2⟩,
  ⟨1, 2093, 27, 3⟩,
  ⟨1, 8237, 27, 0⟩,
  ⟨1, 8237, 59, 0⟩,
  ⟨1, 8237, 27, 2⟩,
  ⟨1, 8237, 59, 2⟩,
  ⟨1, 8237, 27, 3⟩,
  ⟨1, 8237, 59, 3⟩,
  ⟨1, 8237, 59, 13⟩,
  ⟨1, 8253, 59, 0⟩,
  ⟨1, 8253, 59, 2⟩,
  ⟨1, 8253, 59, 3⟩,
  ⟨1, 8253, 59, 4⟩,
  ⟨1, 8253, 59, 13⟩,
  ⟨1, 8493, 59, 0⟩,
  ⟨1, 8493, 59, 2⟩,
  ⟨1, 8493, 59, 3⟩,
  ⟨1, 8493, 59, 8⟩,
  ⟨1, 8493, 59, 13⟩,
  ⟨1, 8509, 59, 0⟩,
  ⟨1, 8509, 59, 2⟩,
  ⟨1, 8509, 59, 3⟩,
  ⟨1, 8509, 59, 4⟩,
  ⟨1, 8509, 59, 8⟩,
  ⟨1, 8509, 59, 13⟩,
  ⟨1, 16429, 27, 0⟩,
  ⟨1, 16429, 59, 0⟩,
  ⟨1, 16429, 27, 2⟩,
  ⟨1, 16429, 59, 2⟩,
  ⟨1, 16429, 27, 3⟩,
  ⟨1, 16429, 59, 3⟩,
  ⟨1, 16429, 59, 14⟩,
  ⟨1, 16445, 59, 0⟩,
  ⟨1, 16445, 59, 2⟩,
  ⟨1, 16445, 59, 3⟩,
  ⟨1, 16445, 59, 4⟩,
  ⟨1, 16445, 59, 14⟩,
  ⟨1, 16685, 59, 0⟩,
  ⟨1, 16685, 59, 2⟩,
  ⟨1, 16685, 59, 3⟩,
  ⟨1, 16685, 59, 8⟩,
  ⟨1, 16685, 59, 14⟩,
  ⟨1, 16701, 59, 0⟩,
  ⟨1, 16701, 59, 2⟩,
  ⟨1, 16701, 59, 3⟩,
  ⟨1, 16701, 59, 4⟩,
  ⟨1, 16701, 59, 8⟩,
  ⟨1, 16701, 59, 14⟩,
  ⟨1, 24621, 59, 0⟩,
  ⟨1, 24621, 59, 2⟩,
  ⟨1, 24621, 59, 3⟩,
  ⟨1, 24621, 59, 13⟩,
  ⟨1, 24621, 59, 14⟩,
  ⟨1, 24637, 59, 0⟩,
  ⟨1, 24637, 59, 2⟩,
  ⟨1, 24637, 59, 3⟩,
  ⟨1, 24637, 59, 4⟩,
  ⟨1, 24637, 59, 13⟩,
  ⟨1, 24637, 59, 14⟩,
  ⟨1, 24877, 59, 0⟩,
  ⟨1, 24877, 59, 2⟩,
  ⟨1, 24877, 59, 3⟩,
  ⟨1, 24877, 59, 8⟩,
  ⟨1, 24877, 59, 13⟩,
  ⟨1, 24877, 59, 14⟩,
  ⟨1, 24893, 59, 0⟩,
  ⟨1, 24893, 59, 2⟩,
  ⟨1, 24893, 59, 3⟩,
  ⟨1, 24893, 59, 4⟩,
  ⟨1, 24893, 59, 8⟩,
  ⟨1, 24893, 59, 13⟩,
  ⟨1, 24893, 59, 14⟩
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

end EN.Certificate.ReplayGluingRows.Block312
end

/- EN.Certificate.ReplayGluingRows.Block314.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block314


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 31, 7, 0⟩,
  ⟨0, 31, 7, 1⟩,
  ⟨0, 31, 7, 4⟩,
  ⟨1, 63, 7, 0⟩,
  ⟨1, 63, 39, 0⟩,
  ⟨1, 63, 7, 1⟩,
  ⟨1, 63, 39, 1⟩,
  ⟨1, 63, 39, 4⟩,
  ⟨1, 63, 7, 5⟩,
  ⟨1, 63, 39, 5⟩,
  ⟨1, 303, 7, 0⟩,
  ⟨1, 303, 39, 0⟩,
  ⟨1, 303, 7, 1⟩,
  ⟨1, 303, 39, 1⟩,
  ⟨1, 303, 7, 5⟩,
  ⟨1, 303, 39, 5⟩,
  ⟨1, 303, 39, 8⟩,
  ⟨1, 319, 39, 0⟩,
  ⟨1, 319, 39, 1⟩,
  ⟨1, 319, 39, 4⟩,
  ⟨1, 319, 39, 5⟩,
  ⟨1, 319, 39, 8⟩,
  ⟨1, 2095, 7, 0⟩,
  ⟨1, 2095, 39, 0⟩,
  ⟨1, 2095, 7, 1⟩,
  ⟨1, 2095, 39, 1⟩,
  ⟨1, 2095, 7, 5⟩,
  ⟨1, 2095, 39, 5⟩,
  ⟨1, 2095, 39, 11⟩,
  ⟨1, 2111, 39, 0⟩,
  ⟨1, 2111, 39, 1⟩,
  ⟨1, 2111, 39, 4⟩,
  ⟨1, 2111, 39, 5⟩,
  ⟨1, 2111, 39, 11⟩,
  ⟨1, 2351, 39, 0⟩,
  ⟨1, 2351, 39, 1⟩,
  ⟨1, 2351, 39, 5⟩,
  ⟨1, 2351, 39, 8⟩,
  ⟨1, 2351, 39, 11⟩,
  ⟨1, 2367, 39, 0⟩,
  ⟨1, 2367, 39, 1⟩,
  ⟨1, 2367, 39, 4⟩,
  ⟨1, 2367, 39, 5⟩,
  ⟨1, 2367, 39, 8⟩,
  ⟨1, 2367, 39, 11⟩,
  ⟨1, 8239, 7, 0⟩,
  ⟨1, 8239, 7, 1⟩,
  ⟨1, 8239, 7, 5⟩,
  ⟨1, 16431, 7, 0⟩,
  ⟨1, 16431, 7, 1⟩,
  ⟨1, 16431, 7, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block314
end

/- EN.Certificate.ReplayGluingRows.Block315.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block315


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 31, 15, 0⟩,
  ⟨0, 31, 15, 1⟩,
  ⟨0, 31, 15, 2⟩,
  ⟨0, 31, 15, 4⟩,
  ⟨1, 63, 15, 0⟩,
  ⟨1, 63, 47, 0⟩,
  ⟨1, 63, 15, 1⟩,
  ⟨1, 63, 47, 1⟩,
  ⟨1, 63, 15, 2⟩,
  ⟨1, 63, 47, 2⟩,
  ⟨1, 63, 47, 4⟩,
  ⟨1, 63, 15, 5⟩,
  ⟨1, 63, 47, 5⟩,
  ⟨1, 303, 15, 0⟩,
  ⟨1, 303, 47, 0⟩,
  ⟨1, 303, 15, 1⟩,
  ⟨1, 303, 47, 1⟩,
  ⟨1, 303, 15, 2⟩,
  ⟨1, 303, 47, 2⟩,
  ⟨1, 303, 15, 5⟩,
  ⟨1, 303, 47, 5⟩,
  ⟨1, 303, 47, 8⟩,
  ⟨1, 319, 47, 0⟩,
  ⟨1, 319, 47, 1⟩,
  ⟨1, 319, 47, 2⟩,
  ⟨1, 319, 47, 4⟩,
  ⟨1, 319, 47, 5⟩,
  ⟨1, 319, 47, 8⟩,
  ⟨1, 2095, 15, 0⟩,
  ⟨1, 2095, 47, 0⟩,
  ⟨1, 2095, 15, 1⟩,
  ⟨1, 2095, 47, 1⟩,
  ⟨1, 2095, 15, 2⟩,
  ⟨1, 2095, 47, 2⟩,
  ⟨1, 2095, 15, 5⟩,
  ⟨1, 2095, 47, 5⟩,
  ⟨1, 2095, 47, 11⟩,
  ⟨1, 2111, 47, 0⟩,
  ⟨1, 2111, 47, 1⟩,
  ⟨1, 2111, 47, 2⟩,
  ⟨1, 2111, 47, 4⟩,
  ⟨1, 2111, 47, 5⟩,
  ⟨1, 2111, 47, 11⟩,
  ⟨1, 2351, 47, 0⟩,
  ⟨1, 2351, 47, 1⟩,
  ⟨1, 2351, 47, 2⟩,
  ⟨1, 2351, 47, 5⟩,
  ⟨1, 2351, 47, 8⟩,
  ⟨1, 2351, 47, 11⟩,
  ⟨1, 2367, 47, 0⟩,
  ⟨1, 2367, 47, 1⟩,
  ⟨1, 2367, 47, 2⟩,
  ⟨1, 2367, 47, 4⟩,
  ⟨1, 2367, 47, 5⟩,
  ⟨1, 2367, 47, 8⟩,
  ⟨1, 2367, 47, 11⟩,
  ⟨1, 8239, 15, 0⟩,
  ⟨1, 8239, 47, 0⟩,
  ⟨1, 8239, 15, 1⟩,
  ⟨1, 8239, 47, 1⟩,
  ⟨1, 8239, 15, 2⟩,
  ⟨1, 8239, 47, 2⟩,
  ⟨1, 8239, 15, 5⟩,
  ⟨1, 8239, 47, 5⟩,
  ⟨1, 8239, 47, 13⟩,
  ⟨1, 8255, 47, 0⟩,
  ⟨1, 8255, 47, 1⟩,
  ⟨1, 8255, 47, 2⟩,
  ⟨1, 8255, 47, 4⟩,
  ⟨1, 8255, 47, 5⟩,
  ⟨1, 8255, 47, 13⟩,
  ⟨1, 8495, 47, 0⟩,
  ⟨1, 8495, 47, 1⟩,
  ⟨1, 8495, 47, 2⟩,
  ⟨1, 8495, 47, 5⟩,
  ⟨1, 8495, 47, 8⟩,
  ⟨1, 8495, 47, 13⟩,
  ⟨1, 8511, 47, 0⟩,
  ⟨1, 8511, 47, 1⟩,
  ⟨1, 8511, 47, 2⟩,
  ⟨1, 8511, 47, 4⟩,
  ⟨1, 8511, 47, 5⟩,
  ⟨1, 8511, 47, 8⟩,
  ⟨1, 8511, 47, 13⟩,
  ⟨1, 10287, 47, 0⟩,
  ⟨1, 10287, 47, 1⟩,
  ⟨1, 10287, 47, 2⟩,
  ⟨1, 10287, 47, 5⟩,
  ⟨1, 10287, 47, 11⟩,
  ⟨1, 10287, 47, 13⟩,
  ⟨1, 10303, 47, 0⟩,
  ⟨1, 10303, 47, 1⟩,
  ⟨1, 10303, 47, 2⟩,
  ⟨1, 10303, 47, 4⟩,
  ⟨1, 10303, 47, 5⟩,
  ⟨1, 10303, 47, 11⟩,
  ⟨1, 10303, 47, 13⟩,
  ⟨1, 10543, 47, 0⟩,
  ⟨1, 10543, 47, 1⟩,
  ⟨1, 10543, 47, 2⟩,
  ⟨1, 10543, 47, 5⟩,
  ⟨1, 10543, 47, 8⟩,
  ⟨1, 10543, 47, 11⟩,
  ⟨1, 10543, 47, 13⟩,
  ⟨1, 10559, 47, 0⟩,
  ⟨1, 10559, 47, 1⟩,
  ⟨1, 10559, 47, 2⟩,
  ⟨1, 10559, 47, 4⟩,
  ⟨1, 10559, 47, 5⟩,
  ⟨1, 10559, 47, 8⟩,
  ⟨1, 10559, 47, 11⟩,
  ⟨1, 10559, 47, 13⟩,
  ⟨1, 16431, 15, 0⟩,
  ⟨1, 16431, 15, 1⟩,
  ⟨1, 16431, 15, 2⟩,
  ⟨1, 16431, 15, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block315
end

/- EN.Certificate.ReplayGluingRows.Block319.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block319


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 58, 5, 1⟩,
  ⟨1, 122, 5, 1⟩,
  ⟨1, 122, 37, 1⟩,
  ⟨1, 122, 37, 4⟩,
  ⟨1, 362, 5, 1⟩,
  ⟨1, 2154, 5, 1⟩,
  ⟨1, 2154, 37, 1⟩,
  ⟨1, 2154, 37, 11⟩,
  ⟨1, 2170, 37, 1⟩,
  ⟨1, 2170, 37, 4⟩,
  ⟨1, 2170, 37, 11⟩,
  ⟨1, 8298, 5, 1⟩,
  ⟨1, 16490, 5, 1⟩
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

end EN.Certificate.ReplayGluingRows.Block319
end

/- EN.Certificate.ReplayGluingRows.Block320.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block320


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 58, 7, 1⟩,
  ⟨0, 58, 7, 4⟩,
  ⟨1, 122, 7, 1⟩,
  ⟨1, 122, 39, 1⟩,
  ⟨1, 122, 39, 4⟩,
  ⟨1, 122, 7, 5⟩,
  ⟨1, 122, 39, 5⟩,
  ⟨1, 362, 7, 1⟩,
  ⟨1, 362, 39, 1⟩,
  ⟨1, 362, 7, 5⟩,
  ⟨1, 362, 39, 5⟩,
  ⟨1, 362, 39, 8⟩,
  ⟨1, 378, 39, 1⟩,
  ⟨1, 378, 39, 4⟩,
  ⟨1, 378, 39, 5⟩,
  ⟨1, 378, 39, 8⟩,
  ⟨1, 2154, 7, 1⟩,
  ⟨1, 2154, 39, 1⟩,
  ⟨1, 2154, 7, 5⟩,
  ⟨1, 2154, 39, 5⟩,
  ⟨1, 2154, 39, 11⟩,
  ⟨1, 2170, 39, 1⟩,
  ⟨1, 2170, 39, 4⟩,
  ⟨1, 2170, 39, 5⟩,
  ⟨1, 2170, 39, 11⟩,
  ⟨1, 2410, 39, 1⟩,
  ⟨1, 2410, 39, 5⟩,
  ⟨1, 2410, 39, 8⟩,
  ⟨1, 2410, 39, 11⟩,
  ⟨1, 2426, 39, 1⟩,
  ⟨1, 2426, 39, 4⟩,
  ⟨1, 2426, 39, 5⟩,
  ⟨1, 2426, 39, 8⟩,
  ⟨1, 2426, 39, 11⟩,
  ⟨1, 8298, 7, 1⟩,
  ⟨1, 8298, 7, 5⟩,
  ⟨1, 16490, 7, 1⟩,
  ⟨1, 16490, 7, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block320
end

/- EN.Certificate.ReplayGluingRows.Block322.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block322


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 58, 10, 5⟩,
  ⟨1, 122, 10, 6⟩,
  ⟨1, 362, 10, 6⟩,
  ⟨1, 362, 42, 6⟩,
  ⟨1, 362, 42, 8⟩,
  ⟨1, 2154, 10, 6⟩,
  ⟨1, 8298, 10, 6⟩,
  ⟨1, 8298, 42, 6⟩,
  ⟨1, 8298, 42, 13⟩,
  ⟨1, 8554, 42, 6⟩,
  ⟨1, 8554, 42, 8⟩,
  ⟨1, 8554, 42, 13⟩,
  ⟨1, 16490, 10, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block322
end

/- EN.Certificate.ReplayGluingRows.Block323.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block323


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 58, 14, 4⟩,
  ⟨0, 58, 14, 5⟩,
  ⟨1, 122, 14, 5⟩,
  ⟨1, 122, 14, 6⟩,
  ⟨1, 362, 14, 5⟩,
  ⟨1, 362, 46, 5⟩,
  ⟨1, 362, 14, 6⟩,
  ⟨1, 362, 46, 6⟩,
  ⟨1, 362, 46, 8⟩,
  ⟨1, 2154, 14, 5⟩,
  ⟨1, 2154, 46, 5⟩,
  ⟨1, 2154, 14, 6⟩,
  ⟨1, 2154, 46, 6⟩,
  ⟨1, 2154, 46, 11⟩,
  ⟨1, 2410, 46, 5⟩,
  ⟨1, 2410, 46, 6⟩,
  ⟨1, 2410, 46, 8⟩,
  ⟨1, 2410, 46, 11⟩,
  ⟨1, 8298, 14, 5⟩,
  ⟨1, 8298, 46, 5⟩,
  ⟨1, 8298, 14, 6⟩,
  ⟨1, 8298, 46, 6⟩,
  ⟨1, 8298, 46, 13⟩,
  ⟨1, 8554, 46, 5⟩,
  ⟨1, 8554, 46, 6⟩,
  ⟨1, 8554, 46, 8⟩,
  ⟨1, 8554, 46, 13⟩,
  ⟨1, 10346, 46, 5⟩,
  ⟨1, 10346, 46, 6⟩,
  ⟨1, 10346, 46, 11⟩,
  ⟨1, 10346, 46, 13⟩,
  ⟨1, 10602, 46, 5⟩,
  ⟨1, 10602, 46, 6⟩,
  ⟨1, 10602, 46, 8⟩,
  ⟨1, 10602, 46, 11⟩,
  ⟨1, 10602, 46, 13⟩,
  ⟨1, 16490, 14, 5⟩,
  ⟨1, 16490, 14, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block323
end

/- EN.Certificate.ReplayGluingRows.Block324.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block324


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨5, #[
  ⟨0, 58, 15, 1⟩,
  ⟨0, 58, 15, 4⟩,
  ⟨0, 58, 15, 5⟩,
  ⟨1, 122, 15, 1⟩,
  ⟨1, 122, 47, 1⟩,
  ⟨1, 122, 47, 4⟩,
  ⟨1, 122, 15, 5⟩,
  ⟨1, 122, 47, 5⟩,
  ⟨1, 122, 15, 6⟩,
  ⟨1, 122, 47, 6⟩,
  ⟨1, 362, 15, 1⟩,
  ⟨1, 362, 47, 1⟩,
  ⟨1, 362, 15, 5⟩,
  ⟨1, 362, 47, 5⟩,
  ⟨1, 362, 15, 6⟩,
  ⟨1, 362, 47, 6⟩,
  ⟨1, 362, 47, 8⟩,
  ⟨1, 378, 47, 1⟩,
  ⟨1, 378, 47, 4⟩,
  ⟨1, 378, 47, 5⟩,
  ⟨1, 378, 47, 6⟩,
  ⟨1, 378, 47, 8⟩,
  ⟨1, 2154, 15, 1⟩,
  ⟨1, 2154, 47, 1⟩,
  ⟨1, 2154, 15, 5⟩,
  ⟨1, 2154, 47, 5⟩,
  ⟨1, 2154, 15, 6⟩,
  ⟨1, 2154, 47, 6⟩,
  ⟨1, 2154, 47, 11⟩,
  ⟨1, 2170, 47, 1⟩,
  ⟨1, 2170, 47, 4⟩,
  ⟨1, 2170, 47, 5⟩,
  ⟨1, 2170, 47, 6⟩,
  ⟨1, 2170, 47, 11⟩,
  ⟨1, 2410, 47, 1⟩,
  ⟨1, 2410, 47, 5⟩,
  ⟨1, 2410, 47, 6⟩,
  ⟨1, 2410, 47, 8⟩,
  ⟨1, 2410, 47, 11⟩,
  ⟨1, 2426, 47, 1⟩,
  ⟨1, 2426, 47, 4⟩,
  ⟨1, 2426, 47, 5⟩,
  ⟨1, 2426, 47, 6⟩,
  ⟨1, 2426, 47, 8⟩,
  ⟨1, 2426, 47, 11⟩,
  ⟨1, 8298, 15, 1⟩,
  ⟨1, 8298, 47, 1⟩,
  ⟨1, 8298, 15, 5⟩,
  ⟨1, 8298, 47, 5⟩,
  ⟨1, 8298, 15, 6⟩,
  ⟨1, 8298, 47, 6⟩,
  ⟨1, 8298, 47, 13⟩,
  ⟨1, 8314, 47, 1⟩,
  ⟨1, 8314, 47, 4⟩,
  ⟨1, 8314, 47, 5⟩,
  ⟨1, 8314, 47, 6⟩,
  ⟨1, 8314, 47, 13⟩,
  ⟨1, 8554, 47, 1⟩,
  ⟨1, 8554, 47, 5⟩,
  ⟨1, 8554, 47, 6⟩,
  ⟨1, 8554, 47, 8⟩,
  ⟨1, 8554, 47, 13⟩,
  ⟨1, 8570, 47, 1⟩,
  ⟨1, 8570, 47, 4⟩,
  ⟨1, 8570, 47, 5⟩,
  ⟨1, 8570, 47, 6⟩,
  ⟨1, 8570, 47, 8⟩,
  ⟨1, 8570, 47, 13⟩,
  ⟨1, 10346, 47, 1⟩,
  ⟨1, 10346, 47, 5⟩,
  ⟨1, 10346, 47, 6⟩,
  ⟨1, 10346, 47, 11⟩,
  ⟨1, 10346, 47, 13⟩,
  ⟨1, 10362, 47, 1⟩,
  ⟨1, 10362, 47, 4⟩,
  ⟨1, 10362, 47, 5⟩,
  ⟨1, 10362, 47, 6⟩,
  ⟨1, 10362, 47, 11⟩,
  ⟨1, 10362, 47, 13⟩,
  ⟨1, 10602, 47, 1⟩,
  ⟨1, 10602, 47, 5⟩,
  ⟨1, 10602, 47, 6⟩,
  ⟨1, 10602, 47, 8⟩,
  ⟨1, 10602, 47, 11⟩,
  ⟨1, 10602, 47, 13⟩,
  ⟨1, 10618, 47, 1⟩,
  ⟨1, 10618, 47, 4⟩,
  ⟨1, 10618, 47, 5⟩,
  ⟨1, 10618, 47, 6⟩,
  ⟨1, 10618, 47, 8⟩,
  ⟨1, 10618, 47, 11⟩,
  ⟨1, 10618, 47, 13⟩,
  ⟨1, 16490, 15, 1⟩,
  ⟨1, 16490, 15, 5⟩,
  ⟨1, 16490, 15, 6⟩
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

end EN.Certificate.ReplayGluingRows.Block324
end
