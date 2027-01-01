/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block105.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
111. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block111.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block111


open EN.Certificate.ReplayGluingRows.Block111

theorem flagsSize : block.flags.size = 152 := by decide +kernel

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[3, 4, 0, 5, 1, 2, 25, 26, 27, 28, 19, 20, 29, 30, 31, 21, 22,
    23, 24, 46, 47, 48, 49, 40, 41, 50, 51, 42, 43, 52, 44, 45, 64, 65, 61, 66, 67, 62, 68, 63,
    84, 85, 86, 87, 78, 79, 88, 89, 80, 81, 82, 83, 90, 102, 103, 99, 104, 105, 100, 101, 106,
    119, 120, 116, 121, 117, 122, 118, 123, 136, 137, 133, 138, 139, 134, 140, 135, 141, 13, 14,
    15, 16, 6, 7, 17, 18, 8, 9, 10, 11, 12, 36, 37, 32, 38, 39, 33, 34, 35, 57, 58, 53, 59, 54,
    60, 55, 56, 73, 74, 69, 75, 76, 70, 77, 71, 72, 95, 96, 91, 97, 92, 93, 98, 94, 111, 112,
    107, 113, 114, 108, 109, 115, 110, 128, 129, 124, 130, 125, 131, 126, 132, 127, 146, 147,
    142, 148, 149, 143, 150, 144, 151, 145]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part6 (i : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part7 (i : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part8 (i : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action0Part9 (i : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    have all : ∀ i : Fin 152, action0Check (i.cast flagsSize.symm) := by
      apply forallFin_of_slices
      intro i
      fin_cases i
      · exact action0Part0
      · exact action0Part1
      · exact action0Part2
      · exact action0Part3
      · exact action0Part4
      · exact action0Part5
      · exact action0Part6
      · exact action0Part7
      · exact action0Part8
      · exact action0Part9
    intro i
    simpa only [Fin.leftInverse_cast flagsSize i] using all (i.cast flagsSize)

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 2, 1, 4, 3, 5, 6, 7, 10, 11, 8, 9, 12, 15, 16, 13, 14, 17,
    18, 19, 20, 23, 24, 21, 22, 27, 28, 25, 26, 29, 30, 31, 32, 34, 33, 35, 37, 36, 38, 39, 78,
    79, 82, 83, 80, 81, 86, 87, 84, 85, 88, 89, 90, 91, 93, 92, 94, 96, 95, 97, 98, 99, 101,
    100, 103, 102, 104, 105, 106, 107, 109, 108, 110, 112, 111, 113, 114, 115, 40, 41, 44, 45,
    42, 43, 48, 49, 46, 47, 50, 51, 52, 53, 55, 54, 56, 58, 57, 59, 60, 61, 63, 62, 65, 64, 66,
    67, 68, 69, 71, 70, 72, 74, 73, 75, 76, 77, 116, 118, 117, 120, 119, 121, 123, 122, 124,
    126, 125, 127, 129, 128, 130, 132, 131, 133, 135, 134, 137, 136, 138, 139, 141, 140, 142,
    144, 143, 145, 147, 146, 148, 149, 151, 150]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (0 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (1 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (2 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (3 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part4 (i : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (4 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part5 (i : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (5 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part6 (i : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (6 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part7 (i : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (7 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part8 (i : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (8 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

theorem action1Part9 (i : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((152 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 152 (9 : Fin ((152 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((152 + 15) / 16)) j).cast flagsSize.symm) :=
    by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    have all : ∀ i : Fin 152, action1Check (i.cast flagsSize.symm) := by
      apply forallFin_of_slices
      intro i
      fin_cases i
      · exact action1Part0
      · exact action1Part1
      · exact action1Part2
      · exact action1Part3
      · exact action1Part4
      · exact action1Part5
      · exact action1Part6
      · exact action1Part7
      · exact action1Part8
      · exact action1Part9
    intro i
    simpa only [Fin.leftInverse_cast flagsSize i] using all (i.cast flagsSize)

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block111
end

/- EN.Certificate.ReplayFlagActions.Block111.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block111


end EN.Certificate.ReplayFlagActions.Block111
end
