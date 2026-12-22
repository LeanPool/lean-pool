/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block300.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
300. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block300.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 2, 3, 0, 6, 7, 8, 9, 10, 11, 4, 5, 12, 30, 31, 32, 33, 34,
    35, 28, 29, 36, 38, 39, 40, 37, 41, 42, 58, 59, 60, 61, 62, 63, 56, 57, 64, 66, 67, 68, 65,
    69, 70, 85, 86, 87, 84, 88, 89, 91, 92, 93, 90, 94, 95, 96, 114, 115, 116, 117, 118, 119,
    112, 113, 120, 122, 123, 124, 121, 125, 126, 141, 142, 143, 140, 144, 145, 147, 148, 149,
    146, 150, 151, 152, 169, 170, 171, 168, 172, 173, 175, 176, 177, 174, 178, 179, 180, 197,
    198, 199, 196, 200, 201, 202, 204, 205, 206, 203, 207, 208, 209, 210, 15, 16, 17, 18, 19,
    20, 13, 14, 21, 23, 24, 25, 22, 26, 27, 44, 45, 46, 43, 48, 47, 50, 51, 52, 49, 53, 55, 54,
    72, 73, 74, 71, 76, 75, 78, 79, 80, 77, 81, 83, 82, 98, 99, 100, 97, 102, 103, 101, 105,
    106, 107, 104, 108, 110, 111, 109, 128, 129, 130, 127, 132, 131, 134, 135, 136, 133, 137,
    139, 138, 154, 155, 156, 153, 158, 159, 157, 161, 162, 163, 160, 164, 166, 167, 165, 182,
    183, 184, 181, 186, 187, 185, 189, 190, 191, 188, 192, 194, 195, 193, 212, 213, 214, 211,
    216, 217, 218, 215, 220, 221, 222, 219, 223, 225, 226, 227, 224]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 1, 3, 2, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15, 16, 19,
    20, 17, 18, 21, 22, 23, 25, 24, 26, 27, 28, 29, 30, 31, 34, 35, 32, 33, 36, 37, 38, 40, 39,
    41, 42, 43, 44, 46, 45, 47, 48, 49, 50, 52, 51, 53, 54, 55, 112, 113, 114, 115, 118, 119,
    116, 117, 120, 121, 122, 124, 123, 125, 126, 127, 128, 130, 129, 131, 132, 133, 134, 136,
    135, 137, 138, 139, 140, 141, 143, 142, 144, 145, 146, 147, 149, 148, 150, 151, 152, 153,
    154, 156, 155, 157, 158, 159, 160, 161, 163, 162, 164, 165, 166, 167, 56, 57, 58, 59, 62,
    63, 60, 61, 64, 65, 66, 68, 67, 69, 70, 71, 72, 74, 73, 75, 76, 77, 78, 80, 79, 81, 82, 83,
    84, 85, 87, 86, 88, 89, 90, 91, 93, 92, 94, 95, 96, 97, 98, 100, 99, 101, 102, 103, 104,
    105, 107, 106, 108, 109, 110, 111, 168, 169, 171, 170, 173, 172, 174, 175, 177, 176, 178,
    180, 179, 181, 182, 184, 183, 185, 187, 186, 188, 189, 191, 190, 192, 193, 195, 194, 196,
    197, 199, 198, 200, 202, 201, 203, 204, 206, 205, 207, 208, 210, 209, 211, 212, 214, 213,
    215, 216, 218, 217, 219, 220, 222, 221, 223, 224, 225, 227, 226]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block300
end

/- ENReplay.Batches.FlagBlock300Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part0 (i : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part1 (i : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part2 (i : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part3 (i : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part4 (i : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part5 (i : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part6 (i : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part7 (i : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part8 (i : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part9 (i : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part10 (i : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (10 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (10 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part11 (i : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (11 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (11 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part12 (i : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (12 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (12 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part13 (i : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (13 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (13 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action0Part14 (i : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16)))) :
    action0Check ((indexFromSlice (14 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16))),
      action0Check ((indexFromSlice (14 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part0 (i : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (0 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part1 (i : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (1 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part2 (i : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (2 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part3 (i : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (3 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part4 (i : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (4 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part5 (i : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (5 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part6 (i : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (6 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part7 (i : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (7 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part8 (i : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (8 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part9 (i : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (9 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part10 (i : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (10 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (10 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (10 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part11 (i : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (11 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (11 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (11 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part12 (i : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (12 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (12 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (12 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part13 (i : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (13 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (13 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (13 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end

section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

theorem action1Part14 (i : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16)))) :
    action1Check ((indexFromSlice (14 : Fin ((228 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 228 (14 : Fin ((228 + 15) / 16))),
      action1Check ((indexFromSlice (14 : Fin ((228 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block300
end
end
end

/- EN.Certificate.ReplayFlagActions.Block300.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block300.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block300


open EN.Certificate.ReplayGluingRows.Block300

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin block.flags.size, action0Check i
    refine forallFin_of_slices_cast flagsSize (P := action0Check) ?_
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
    · exact action0Part10
    · exact action0Part11
    · exact action0Part12
    · exact action0Part13
    · exact action0Part14

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin block.flags.size, action1Check i
    refine forallFin_of_slices_cast flagsSize (P := action1Check) ?_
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
    · exact action1Part10
    · exact action1Part11
    · exact action1Part12
    · exact action1Part13
    · exact action1Part14

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block300
end

/- EN.Certificate.ReplayFlagActions.Block300.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block300



open EN.Certificate.ReplayGluingRows.Block300 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 4), (0, 5), (0, 6), (0, 7), (0, 12), (0,
    13), (0, 14), (0, 15), (0, 16), (0, 21), (0, 22), (0, 23), (0, 26), (0, 27), (0, 28), (0,
    29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 36), (0, 37), (0, 38), (0, 39), (0, 41), (0,
    42), (0, 43), (0, 44), (0, 45), (0, 47)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 48), (0, 49), (0, 50), (0, 51), (0, 53), (0, 54), (0,
    55), (0, 84), (0, 85), (0, 87), (0, 88), (0, 90), (0, 91), (0, 93), (0, 94), (0, 95), (0,
    97), (0, 98), (0, 100), (0, 101), (0, 102), (0, 104), (0, 105), (0, 107), (0, 108), (0,
    109), (0, 110), (0, 196), (0, 197), (0, 200), (0, 203), (0, 204)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(0, 207), (0, 208), (0, 211), (0, 212), (0, 215), (0, 216),
    (0, 219), (0, 220), (0, 223), (0, 224), (0, 225), (4, 4), (4, 5), (4, 6), (4, 7), (4, 12),
    (4, 13), (4, 14), (4, 15), (4, 16), (4, 21), (4, 22), (4, 23), (4, 26), (4, 27), (4, 28),
    (4, 29), (4, 30), (4, 31), (4, 32), (4, 33), (4, 36)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(4, 37), (4, 38), (4, 39), (4, 41), (4, 42), (4, 43), (4,
    44), (4, 45), (4, 47), (4, 48), (4, 49), (4, 50), (4, 51), (4, 53), (4, 54), (4, 55), (4,
    84), (4, 85), (4, 87), (4, 88), (4, 90), (4, 91), (4, 93), (4, 94), (4, 95), (4, 97), (4,
    98), (4, 100), (4, 101), (4, 102), (4, 104), (4, 105)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(4, 107), (4, 108), (4, 109), (4, 110), (4, 196), (4, 197),
    (4, 200), (4, 203), (4, 204), (4, 207), (4, 208), (4, 211), (4, 212), (4, 215), (4, 216),
    (4, 219), (4, 220), (4, 223), (4, 224), (4, 225), (5, 5), (5, 7), (5, 12), (5, 13), (5, 14),
    (5, 15), (5, 16), (5, 21), (5, 22), (5, 23), (5, 26), (5, 27)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(5, 28), (5, 29), (5, 30), (5, 31), (5, 32), (5, 33), (5,
    36), (5, 37), (5, 38), (5, 39), (5, 41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 47), (5,
    48), (5, 49), (5, 50), (5, 51), (5, 53), (5, 54), (5, 55), (5, 84), (5, 85), (5, 87), (5,
    88), (5, 90), (5, 91), (5, 93), (5, 94), (5, 95)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(5, 97), (5, 98), (5, 100), (5, 101), (5, 102), (5, 104),
    (5, 105), (5, 107), (5, 108), (5, 109), (5, 110), (5, 196), (5, 197), (5, 200), (5, 203),
    (5, 204), (5, 207), (5, 208), (5, 211), (5, 212), (5, 215), (5, 216), (5, 219), (5, 220),
    (5, 223), (5, 224), (5, 225), (12, 12), (12, 13), (12, 14), (12, 15), (12, 16)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(12, 21), (12, 22), (12, 23), (12, 26), (12, 27), (12, 43),
    (12, 45), (12, 47), (12, 49), (12, 51), (12, 53), (12, 54), (12, 97), (12, 100), (12, 101),
    (12, 104), (12, 107), (12, 108), (12, 109), (12, 211), (12, 215), (12, 219), (12, 223), (12,
    224), (13, 13), (13, 14), (13, 15), (13, 16), (13, 21), (13, 22), (13, 23), (13, 26)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(13, 27), (13, 28), (13, 29), (13, 30), (13, 31), (13, 32),
    (13, 33), (13, 36), (13, 37), (13, 38), (13, 39), (13, 41), (13, 42), (13, 43), (13, 44),
    (13, 45), (13, 47), (13, 48), (13, 49), (13, 50), (13, 51), (13, 53), (13, 54), (13, 55),
    (13, 84), (13, 85), (13, 87), (13, 88), (13, 90), (13, 91), (13, 93), (13, 94)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(13, 95), (13, 97), (13, 98), (13, 100), (13, 101), (13,
    102), (13, 104), (13, 105), (13, 107), (13, 108), (13, 109), (13, 110), (13, 196), (13,
    197), (13, 200), (13, 203), (13, 204), (13, 207), (13, 208), (13, 211), (13, 212), (13,
    215), (13, 216), (13, 219), (13, 220), (13, 223), (13, 224), (13, 225), (14, 14), (14, 15),
    (14, 16), (14, 21)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(14, 22), (14, 23), (14, 26), (14, 27), (14, 28), (14, 29),
    (14, 31), (14, 32), (14, 33), (14, 36), (14, 37), (14, 38), (14, 39), (14, 41), (14, 42),
    (14, 43), (14, 44), (14, 45), (14, 47), (14, 48), (14, 49), (14, 50), (14, 51), (14, 53),
    (14, 54), (14, 55), (14, 84), (14, 85), (14, 87), (14, 88), (14, 90), (14, 91)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(14, 93), (14, 94), (14, 95), (14, 97), (14, 98), (14, 100),
    (14, 101), (14, 102), (14, 104), (14, 105), (14, 107), (14, 108), (14, 109), (14, 110), (14,
    196), (14, 197), (14, 200), (14, 203), (14, 204), (14, 207), (14, 208), (14, 211), (14,
    212), (14, 215), (14, 216), (14, 219), (14, 220), (14, 223), (14, 224), (14, 225), (15, 15),
    (15, 16)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(15, 17), (15, 18), (15, 21), (15, 22), (15, 23), (15, 24),
    (15, 26), (15, 27), (15, 28), (15, 29), (15, 32), (15, 33), (15, 36), (15, 37), (15, 38),
    (15, 39), (15, 41), (15, 42), (15, 43), (15, 44), (15, 45), (15, 47), (15, 48), (15, 49),
    (15, 50), (15, 51), (15, 53), (15, 54), (15, 55), (15, 57), (15, 58), (15, 59)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(15, 62), (15, 63), (15, 64), (15, 65), (15, 66), (15, 67),
    (15, 68), (15, 69), (15, 70), (15, 71), (15, 72), (15, 73), (15, 74), (15, 75), (15, 76),
    (15, 77), (15, 78), (15, 79), (15, 80), (15, 81), (15, 82), (15, 83), (15, 84), (15, 85),
    (15, 86), (15, 87), (15, 88), (15, 89), (15, 90), (15, 91), (15, 92), (15, 93)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(15, 94), (15, 95), (15, 96), (15, 97), (15, 98), (15, 99),
    (15, 100), (15, 101), (15, 102), (15, 103), (15, 104), (15, 105), (15, 106), (15, 107), (15,
    108), (15, 109), (15, 110), (15, 111), (15, 168), (15, 169), (15, 170), (15, 172), (15,
    174), (15, 175), (15, 176), (15, 178), (15, 179), (15, 181), (15, 182), (15, 183), (15,
    185), (15, 186)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(15, 188), (15, 189), (15, 190), (15, 192), (15, 193), (15,
    194), (15, 196), (15, 197), (15, 198), (15, 200), (15, 201), (15, 203), (15, 204), (15,
    205), (15, 207), (15, 208), (15, 209), (15, 211), (15, 212), (15, 213), (15, 215), (15,
    216), (15, 217), (15, 219), (15, 220), (15, 221), (15, 223), (15, 224), (15, 225), (15,
    226), (16, 16), (16, 18)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(16, 21), (16, 22), (16, 23), (16, 24), (16, 26), (16, 27),
    (16, 29), (16, 33), (16, 36), (16, 37), (16, 38), (16, 39), (16, 41), (16, 42), (16, 43),
    (16, 44), (16, 45), (16, 47), (16, 48), (16, 49), (16, 50), (16, 51), (16, 53), (16, 54),
    (16, 55), (16, 59), (16, 63), (16, 64), (16, 65), (16, 66), (16, 67), (16, 68)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(16, 69), (16, 70), (16, 71), (16, 72), (16, 73), (16, 74),
    (16, 75), (16, 76), (16, 77), (16, 78), (16, 79), (16, 80), (16, 81), (16, 82), (16, 83),
    (16, 84), (16, 85), (16, 86), (16, 87), (16, 88), (16, 89), (16, 90), (16, 91), (16, 92),
    (16, 93), (16, 94), (16, 95), (16, 96), (16, 97), (16, 98), (16, 99), (16, 100)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(16, 101), (16, 102), (16, 103), (16, 104), (16, 105), (16,
    106), (16, 107), (16, 108), (16, 109), (16, 110), (16, 111), (16, 168), (16, 169), (16,
    170), (16, 172), (16, 174), (16, 175), (16, 176), (16, 178), (16, 179), (16, 181), (16,
    182), (16, 183), (16, 185), (16, 186), (16, 188), (16, 189), (16, 190), (16, 192), (16,
    193), (16, 194), (16, 196)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(16, 197), (16, 198), (16, 200), (16, 201), (16, 203), (16,
    204), (16, 205), (16, 207), (16, 208), (16, 209), (16, 211), (16, 212), (16, 213), (16,
    215), (16, 216), (16, 217), (16, 219), (16, 220), (16, 221), (16, 223), (16, 224), (16,
    225), (16, 226), (21, 21), (21, 22), (21, 23), (21, 26), (21, 27), (21, 36), (21, 37), (21,
    38), (21, 39)]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(21, 41), (21, 42), (21, 43), (21, 44), (21, 45), (21, 47),
    (21, 48), (21, 49), (21, 50), (21, 51), (21, 53), (21, 54), (21, 55), (21, 84), (21, 85),
    (21, 87), (21, 88), (21, 90), (21, 91), (21, 93), (21, 94), (21, 95), (21, 97), (21, 98),
    (21, 100), (21, 101), (21, 102), (21, 104), (21, 105), (21, 107), (21, 108), (21, 109)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(21, 110), (21, 196), (21, 197), (21, 200), (21, 203), (21,
    204), (21, 207), (21, 208), (21, 211), (21, 212), (21, 215), (21, 216), (21, 219), (21,
    220), (21, 223), (21, 224), (21, 225), (22, 22), (22, 23), (22, 26), (22, 27), (22, 37),
    (22, 38), (22, 39), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 47), (22, 48),
    (22, 49)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(22, 50), (22, 51), (22, 53), (22, 54), (22, 55), (22, 84),
    (22, 85), (22, 87), (22, 88), (22, 90), (22, 91), (22, 93), (22, 94), (22, 95), (22, 97),
    (22, 98), (22, 100), (22, 101), (22, 102), (22, 104), (22, 105), (22, 107), (22, 108), (22,
    109), (22, 110), (22, 196), (22, 197), (22, 200), (22, 203), (22, 204), (22, 207), (22, 208)
    ]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(22, 211), (22, 212), (22, 215), (22, 216), (22, 219), (22,
    220), (22, 223), (22, 224), (22, 225), (23, 23), (23, 24), (23, 26), (23, 27), (23, 37),
    (23, 39), (23, 41), (23, 42), (23, 43), (23, 44), (23, 45), (23, 47), (23, 48), (23, 49),
    (23, 50), (23, 51), (23, 53), (23, 54), (23, 55), (23, 66), (23, 68), (23, 69), (23, 70)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(23, 71), (23, 72), (23, 73), (23, 74), (23, 75), (23, 76),
    (23, 77), (23, 78), (23, 79), (23, 80), (23, 81), (23, 82), (23, 83), (23, 84), (23, 85),
    (23, 86), (23, 87), (23, 88), (23, 89), (23, 90), (23, 91), (23, 92), (23, 93), (23, 94),
    (23, 95), (23, 96), (23, 97), (23, 98), (23, 99), (23, 100), (23, 101), (23, 102)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(23, 103), (23, 104), (23, 105), (23, 106), (23, 107), (23,
    108), (23, 109), (23, 110), (23, 111), (23, 168), (23, 169), (23, 170), (23, 172), (23,
    174), (23, 175), (23, 176), (23, 178), (23, 179), (23, 181), (23, 182), (23, 183), (23,
    185), (23, 186), (23, 188), (23, 189), (23, 190), (23, 192), (23, 193), (23, 194), (23,
    196), (23, 197), (23, 198)]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(23, 200), (23, 201), (23, 203), (23, 204), (23, 205), (23,
    207), (23, 208), (23, 209), (23, 211), (23, 212), (23, 213), (23, 215), (23, 216), (23,
    217), (23, 219), (23, 220), (23, 221), (23, 223), (23, 224), (23, 225), (23, 226), (26, 26),
    (26, 27), (26, 41), (26, 42), (26, 43), (26, 44), (26, 45), (26, 47), (26, 48), (26, 49),
    (26, 50)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(26, 51), (26, 53), (26, 54), (26, 55), (26, 84), (26, 85),
    (26, 87), (26, 88), (26, 90), (26, 91), (26, 93), (26, 94), (26, 95), (26, 97), (26, 98),
    (26, 100), (26, 101), (26, 102), (26, 104), (26, 105), (26, 107), (26, 108), (26, 109), (26,
    110), (26, 196), (26, 197), (26, 200), (26, 203), (26, 204), (26, 207), (26, 208), (26, 211)
    ]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(26, 212), (26, 215), (26, 216), (26, 219), (26, 220), (26,
    223), (26, 224), (26, 225), (27, 27), (27, 42), (27, 43), (27, 44), (27, 45), (27, 47), (27,
    48), (27, 49), (27, 50), (27, 51), (27, 53), (27, 54), (27, 55), (27, 84), (27, 85), (27,
    87), (27, 88), (27, 90), (27, 91), (27, 93), (27, 94), (27, 95), (27, 97), (27, 98)]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(27, 100), (27, 101), (27, 102), (27, 104), (27, 105), (27,
    107), (27, 108), (27, 109), (27, 110), (27, 196), (27, 197), (27, 200), (27, 203), (27,
    204), (27, 207), (27, 208), (27, 211), (27, 212), (27, 215), (27, 216), (27, 219), (27,
    220), (27, 223), (27, 224), (27, 225), (43, 43), (43, 44), (43, 45), (43, 47), (43, 48),
    (43, 49), (43, 50)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(43, 51), (43, 53), (43, 54), (43, 55), (43, 71), (43, 72),
    (43, 73), (43, 74), (43, 75), (43, 76), (43, 77), (43, 78), (43, 79), (43, 80), (43, 81),
    (43, 82), (43, 83), (43, 84), (43, 86), (43, 87), (43, 88), (43, 89), (43, 90), (43, 91),
    (43, 92), (43, 93), (43, 94), (43, 95), (43, 96), (43, 97), (43, 98), (43, 99)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(43, 100), (43, 101), (43, 102), (43, 103), (43, 104), (43,
    105), (43, 106), (43, 107), (43, 108), (43, 109), (43, 110), (43, 111), (43, 168), (43,
    169), (43, 170), (43, 172), (43, 174), (43, 175), (43, 176), (43, 178), (43, 179), (43,
    181), (43, 182), (43, 183), (43, 185), (43, 186), (43, 188), (43, 189), (43, 190), (43,
    192), (43, 193), (43, 194)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(43, 196), (43, 197), (43, 198), (43, 200), (43, 201), (43,
    203), (43, 204), (43, 205), (43, 207), (43, 208), (43, 209), (43, 211), (43, 212), (43,
    213), (43, 215), (43, 216), (43, 217), (43, 219), (43, 220), (43, 221), (43, 223), (43,
    224), (43, 225), (43, 226), (45, 45), (45, 46), (45, 47), (45, 49), (45, 51), (45, 52), (45,
    53), (45, 54)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(45, 72), (45, 74), (45, 75), (45, 76), (45, 77), (45, 78),
    (45, 79), (45, 80), (45, 81), (45, 82), (45, 83), (45, 97), (45, 99), (45, 100), (45, 101),
    (45, 103), (45, 104), (45, 106), (45, 107), (45, 108), (45, 109), (45, 111), (45, 129), (45,
    131), (45, 132), (45, 133), (45, 134), (45, 135), (45, 136), (45, 137), (45, 138), (45, 139)
    ]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(45, 153), (45, 155), (45, 156), (45, 157), (45, 159), (45,
    160), (45, 162), (45, 163), (45, 164), (45, 165), (45, 167), (45, 168), (45, 172), (45,
    173), (45, 174), (45, 176), (45, 177), (45, 178), (45, 179), (45, 180), (45, 181), (45,
    182), (45, 183), (45, 184), (45, 185), (45, 186), (45, 187), (45, 188), (45, 189), (45,
    190), (45, 191), (45, 192)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(45, 193), (45, 194), (45, 195), (45, 211), (45, 213), (45,
    214), (45, 215), (45, 217), (45, 218), (45, 219), (45, 221), (45, 222), (45, 223), (45,
    224), (45, 226), (45, 227), (47, 47), (47, 48), (47, 49), (47, 50), (47, 51), (47, 53), (47,
    54), (47, 55), (47, 75), (47, 76), (47, 77), (47, 78), (47, 79), (47, 80), (47, 81), (47,
    82)]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(47, 83), (47, 89), (47, 90), (47, 91), (47, 92), (47, 93),
    (47, 94), (47, 95), (47, 96), (47, 97), (47, 98), (47, 99), (47, 100), (47, 101), (47, 102),
    (47, 103), (47, 104), (47, 105), (47, 106), (47, 107), (47, 108), (47, 109), (47, 110), (47,
    111), (47, 172), (47, 174), (47, 175), (47, 176), (47, 178), (47, 179), (47, 181), (47, 182)
    ]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(47, 183), (47, 185), (47, 186), (47, 188), (47, 189), (47,
    190), (47, 192), (47, 193), (47, 194), (47, 196), (47, 197), (47, 198), (47, 200), (47,
    201), (47, 203), (47, 204), (47, 205), (47, 207), (47, 208), (47, 209), (47, 211), (47,
    212), (47, 213), (47, 215), (47, 216), (47, 217), (47, 219), (47, 220), (47, 221), (47,
    223), (47, 224), (47, 225)]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(47, 226), (49, 49), (49, 50), (49, 51), (49, 53), (49, 54),
    (49, 55), (49, 77), (49, 78), (49, 79), (49, 80), (49, 81), (49, 82), (49, 83), (49, 90),
    (49, 92), (49, 93), (49, 94), (49, 95), (49, 96), (49, 97), (49, 98), (49, 99), (49, 100),
    (49, 101), (49, 102), (49, 103), (49, 104), (49, 105), (49, 106), (49, 107), (49, 108)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(49, 109), (49, 110), (49, 111), (49, 174), (49, 175), (49,
    176), (49, 178), (49, 179), (49, 181), (49, 182), (49, 183), (49, 185), (49, 186), (49,
    188), (49, 189), (49, 190), (49, 192), (49, 193), (49, 194), (49, 196), (49, 197), (49,
    198), (49, 200), (49, 201), (49, 203), (49, 204), (49, 205), (49, 207), (49, 208), (49,
    209), (49, 211), (49, 212)]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(49, 213), (49, 215), (49, 216), (49, 217), (49, 219), (49,
    220), (49, 221), (49, 223), (49, 224), (49, 225), (49, 226), (51, 51), (51, 52), (51, 53),
    (51, 54), (51, 78), (51, 80), (51, 81), (51, 82), (51, 83), (51, 97), (51, 99), (51, 100),
    (51, 101), (51, 103), (51, 104), (51, 106), (51, 107), (51, 108), (51, 109), (51, 111), (51,
    135)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(51, 137), (51, 138), (51, 139), (51, 153), (51, 155), (51,
    156), (51, 157), (51, 159), (51, 160), (51, 162), (51, 163), (51, 164), (51, 165), (51,
    167), (51, 174), (51, 178), (51, 179), (51, 180), (51, 181), (51, 182), (51, 183), (51,
    184), (51, 185), (51, 186), (51, 187), (51, 188), (51, 189), (51, 190), (51, 191), (51,
    192), (51, 193), (51, 194)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(51, 195), (51, 211), (51, 213), (51, 214), (51, 215), (51,
    217), (51, 218), (51, 219), (51, 221), (51, 222), (51, 223), (51, 224), (51, 226), (51,
    227), (53, 53), (53, 54), (53, 81), (53, 82), (53, 83), (53, 97), (53, 99), (53, 100), (53,
    101), (53, 103), (53, 104), (53, 106), (53, 107), (53, 108), (53, 109), (53, 111), (53,
    178), (53, 179)]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(53, 181), (53, 182), (53, 183), (53, 185), (53, 186), (53,
    188), (53, 189), (53, 190), (53, 192), (53, 193), (53, 194), (53, 211), (53, 213), (53,
    215), (53, 217), (53, 219), (53, 221), (53, 223), (53, 224), (53, 226), (54, 54), (54, 55),
    (54, 82), (54, 83), (54, 96), (54, 97), (54, 98), (54, 99), (54, 100), (54, 101), (54, 102),
    (54, 103)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(54, 104), (54, 105), (54, 106), (54, 107), (54, 108), (54,
    109), (54, 110), (54, 111), (54, 179), (54, 181), (54, 182), (54, 183), (54, 185), (54,
    186), (54, 188), (54, 189), (54, 190), (54, 192), (54, 193), (54, 194), (54, 196), (54,
    197), (54, 198), (54, 200), (54, 201), (54, 203), (54, 204), (54, 205), (54, 207), (54,
    208), (54, 209), (54, 211)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(54, 212), (54, 213), (54, 215), (54, 216), (54, 217), (54,
    219), (54, 220), (54, 221), (54, 223), (54, 224), (54, 225), (54, 226), (97, 97), (97, 98),
    (97, 100), (97, 101), (97, 102), (97, 104), (97, 105), (97, 107), (97, 108), (97, 109), (97,
    110), (97, 153), (97, 154), (97, 155), (97, 156), (97, 157), (97, 158), (97, 159), (97,
    160), (97, 161)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(97, 162), (97, 163), (97, 164), (97, 165), (97, 166), (97,
    167), (97, 196), (97, 199), (97, 200), (97, 202), (97, 203), (97, 204), (97, 206), (97,
    207), (97, 208), (97, 210), (97, 211), (97, 212), (97, 214), (97, 215), (97, 216), (97,
    218), (97, 219), (97, 220), (97, 222), (97, 223), (97, 224), (97, 225), (97, 227), (100,
    100), (100, 101), (100, 104)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(100, 107), (100, 108), (100, 109), (100, 155), (100, 157),
    (100, 159), (100, 160), (100, 162), (100, 163), (100, 164), (100, 165), (100, 167), (100,
    211), (100, 214), (100, 215), (100, 218), (100, 219), (100, 222), (100, 223), (100, 224),
    (100, 227), (101, 101), (101, 102), (101, 104), (101, 105), (101, 107), (101, 108), (101,
    109), (101, 110), (101, 157), (101, 158), (101, 159)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(101, 160), (101, 161), (101, 162), (101, 163), (101, 164),
    (101, 165), (101, 166), (101, 167), (101, 202), (101, 203), (101, 204), (101, 206), (101,
    207), (101, 208), (101, 210), (101, 211), (101, 212), (101, 214), (101, 215), (101, 216),
    (101, 218), (101, 219), (101, 220), (101, 222), (101, 223), (101, 224), (101, 225), (101,
    227), (104, 104), (104, 105), (104, 107), (104, 108)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(104, 109), (104, 110), (104, 160), (104, 161), (104, 162),
    (104, 163), (104, 164), (104, 165), (104, 166), (104, 167), (104, 203), (104, 206), (104,
    207), (104, 208), (104, 210), (104, 211), (104, 212), (104, 214), (104, 215), (104, 216),
    (104, 218), (104, 219), (104, 220), (104, 222), (104, 223), (104, 224), (104, 225), (104,
    227), (107, 107), (107, 108), (107, 109), (107, 162)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(107, 164), (107, 165), (107, 167), (107, 211), (107, 214),
    (107, 215), (107, 218), (107, 219), (107, 222), (107, 223), (107, 224), (107, 227), (108,
    108), (108, 109), (108, 164), (108, 165), (108, 167), (108, 211), (108, 214), (108, 215),
    (108, 218), (108, 219), (108, 222), (108, 223), (108, 224), (108, 227), (109, 109), (109,
    110), (109, 165), (109, 166), (109, 167), (109, 210)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(109, 211), (109, 212), (109, 214), (109, 215), (109, 216),
    (109, 218), (109, 219), (109, 220), (109, 222), (109, 223), (109, 224), (109, 225), (109,
    227), (211, 211), (211, 212), (211, 215), (211, 216), (211, 219), (211, 220), (211, 223),
    (211, 224), (211, 225), (215, 215), (215, 216), (215, 219), (215, 220), (215, 223), (215,
    224), (215, 225), (219, 219), (219, 220), (219, 223)]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(219, 224), (219, 225), (223, 223), (223, 224), (224, 224),
    (224, 225)]


/-- The flag-pair coordinates stored as pages of natural-number pairs. -/
def numericPages : Array (Array (ℕ × ℕ)) := #[points0000, points0032, points0064, points0096,
    points0128, points0160, points0192, points0224, points0256, points0288, points0320,
    points0352, points0384, points0416, points0448, points0480, points0512, points0544,
    points0576, points0608, points0640, points0672, points0704, points0736, points0768,
    points0800, points0832, points0864, points0896, points0928, points0960, points0992,
    points1024, points1056, points1088, points1120, points1152, points1184, points1216,
    points1248, points1280, points1312, points1344, points1376, points1408, points1440,
    points1472, points1504, points1536, points1568, points1600, points1632, points1664]

end EN.Certificate.ReplayFlagActions.Block300
end
end
