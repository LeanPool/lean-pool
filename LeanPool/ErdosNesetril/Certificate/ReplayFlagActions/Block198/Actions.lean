/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block192.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
198. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block198


open EN.Certificate.ReplayGluingRows.Block198

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[3, 4, 5, 0, 1, 2, 6, 7, 9, 8]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((10 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((10 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 10, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 1 → VerifiedFlagAction block root flagsPresent := ![action0]

end EN.Certificate.ReplayFlagActions.Block198
