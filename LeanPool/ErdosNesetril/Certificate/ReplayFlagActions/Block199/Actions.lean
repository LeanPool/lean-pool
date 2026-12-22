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
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
199. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block199.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block199


open EN.Certificate.ReplayGluingRows.Block199

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 3, 0, 2], #[2, 0, 3, 1]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[14, 15, 13, 16, 2, 3, 0, 1, 19, 20, 17, 21, 18, 23, 22, 25, 24,
    32, 33, 31, 35, 34, 6, 4, 5, 7, 10, 11, 8, 9, 12, 28, 26, 30, 27, 29, 38, 39, 36, 41, 37, 40
    ]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 42, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 12, 11, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 32, 34, 33, 35, 36, 37, 38, 40, 39,
    41]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 42, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block199
end

/- EN.Certificate.ReplayFlagActions.Block199.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block199


end EN.Certificate.ReplayFlagActions.Block199
end
