/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 0. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block003.Flags -/
section
namespace EN.Certificate.ReplayGluingRows.Block003


/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock := ⟨2, #[
  ⟨1, 3, 5, 1⟩,
  ⟨2, 7, 5, 1⟩,
  ⟨2, 7, 13, 1⟩,
  ⟨2, 13, 9, 2⟩,
  ⟨2, 35, 5, 1⟩,
  ⟨2, 35, 13, 1⟩,
  ⟨2, 35, 13, 5⟩,
  ⟨2, 39, 13, 1⟩,
  ⟨2, 39, 13, 5⟩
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

end EN.Certificate.ReplayGluingRows.Block003
end
