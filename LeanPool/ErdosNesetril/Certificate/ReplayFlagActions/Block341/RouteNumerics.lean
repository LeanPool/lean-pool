/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block341.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
341. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block341.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 2, 0, 3, 6, 4, 5, 9, 10, 11, 12, 7, 8, 13, 14, 15, 20, 21,
    16, 17, 18, 19, 48, 49, 50, 51, 46, 47, 52, 53, 58, 59, 54, 55, 60, 56, 57, 62, 63, 61, 64,
    65, 68, 66, 69, 67, 91, 92, 93, 94, 89, 90, 95, 96, 101, 102, 97, 98, 99, 100, 103, 105,
    106, 104, 107, 108, 111, 109, 110, 112, 133, 134, 132, 135, 138, 136, 139, 137, 140, 142,
    143, 141, 144, 145, 148, 146, 149, 147, 150, 24, 25, 26, 27, 22, 23, 28, 29, 35, 36, 30, 31,
    32, 33, 34, 38, 39, 37, 40, 41, 45, 42, 43, 44, 71, 72, 70, 73, 77, 74, 78, 75, 76, 80, 81,
    79, 82, 83, 87, 84, 88, 85, 86, 114, 115, 113, 116, 120, 117, 118, 121, 119, 123, 124, 122,
    125, 126, 130, 127, 128, 131, 129, 152, 153, 151, 154, 158, 155, 159, 156, 160, 157, 162,
    163, 161, 164, 165, 169, 166, 170, 167, 171, 168, 174, 175, 176, 177, 172, 173, 178, 179,
    184, 185, 180, 181, 182, 183, 186, 188, 189, 187, 190, 191, 194, 192, 193, 195, 216, 217,
    215, 218, 221, 219, 222, 220, 223, 225, 226, 224, 227, 228, 231, 229, 232, 230, 233, 256,
    257, 255, 258, 261, 259, 260, 262, 263, 265, 266, 264, 267, 268, 271, 269, 270, 272, 273,
    296, 297, 295, 298, 301, 299, 302, 300, 303, 304, 306, 307, 305, 308, 309, 312, 310, 313,
    311, 314, 315, 197, 198, 196, 199, 203, 200, 201, 202, 204, 206, 207, 205, 208, 209, 213,
    210, 211, 212, 214, 235, 236, 234, 237, 241, 238, 242, 239, 240, 243, 245, 246, 244, 247,
    248, 252, 249, 253, 250, 251, 254, 275, 276, 274, 277, 281, 278, 279, 282, 280, 283, 285,
    286, 284, 287, 288, 292, 289, 290, 293, 291, 294, 317, 318, 316, 319, 323, 320, 324, 321,
    325, 322, 326, 328, 329, 327, 330, 331, 335, 332, 336, 333, 337, 334, 338]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 2, 1, 3, 5, 4, 6, 7, 8, 11, 12, 9, 10, 13, 14, 15, 18, 19,
    16, 17, 20, 21, 22, 23, 26, 27, 24, 25, 28, 29, 32, 33, 30, 31, 34, 35, 36, 37, 39, 38, 40,
    41, 43, 42, 44, 45, 89, 90, 93, 94, 91, 92, 95, 96, 99, 100, 97, 98, 101, 102, 103, 104,
    106, 105, 107, 108, 110, 109, 111, 112, 113, 115, 114, 116, 118, 117, 119, 120, 121, 122,
    124, 123, 125, 126, 128, 127, 129, 130, 131, 46, 47, 50, 51, 48, 49, 52, 53, 56, 57, 54, 55,
    58, 59, 60, 61, 63, 62, 64, 65, 67, 66, 68, 69, 70, 72, 71, 73, 75, 74, 76, 77, 78, 79, 81,
    80, 82, 83, 85, 84, 86, 87, 88, 132, 134, 133, 135, 137, 136, 138, 140, 139, 141, 143, 142,
    144, 145, 147, 146, 148, 150, 149, 151, 153, 152, 154, 156, 155, 157, 158, 160, 159, 161,
    163, 162, 164, 165, 167, 166, 168, 169, 171, 170, 172, 173, 176, 177, 174, 175, 178, 179,
    182, 183, 180, 181, 184, 185, 186, 187, 189, 188, 190, 191, 193, 192, 194, 195, 196, 198,
    197, 199, 201, 200, 202, 203, 204, 205, 207, 206, 208, 209, 211, 210, 212, 213, 214, 255,
    257, 256, 258, 260, 259, 261, 262, 263, 264, 266, 265, 267, 268, 270, 269, 271, 272, 273,
    274, 276, 275, 277, 279, 278, 280, 281, 282, 283, 284, 286, 285, 287, 288, 290, 289, 291,
    292, 293, 294, 215, 217, 216, 218, 220, 219, 221, 222, 223, 224, 226, 225, 227, 228, 230,
    229, 231, 232, 233, 234, 236, 235, 237, 239, 238, 240, 241, 242, 243, 244, 246, 245, 247,
    248, 250, 249, 251, 252, 253, 254, 295, 297, 296, 298, 300, 299, 301, 303, 302, 304, 305,
    307, 306, 308, 309, 311, 310, 312, 314, 313, 315, 316, 318, 317, 319, 321, 320, 322, 323,
    325, 324, 326, 327, 329, 328, 330, 331, 333, 332, 334, 335, 337, 336, 338]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block341
end

/- ENReplay.Batches.FlagBlock341Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part0 (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part1 (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part2 (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part3 (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part4 (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part5 (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part6 (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part7 (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part8 (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part9 (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part10 (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part11 (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part12 (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part13 (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part14 (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part15 (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part16 (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part17 (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part18 (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part19 (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part20 (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action0Part21 (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part0 (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part1 (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part2 (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part3 (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part4 (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part5 (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part6 (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part7 (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part8 (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part9 (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part10 (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part11 (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part12 (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part13 (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part14 (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part15 (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part16 (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part17 (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part18 (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part19 (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part20 (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

theorem action1Part21 (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

/- EN.Certificate.ReplayFlagActions.Block341.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block341.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block341


open EN.Certificate.ReplayGluingRows.Block341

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
    · exact action0Part15
    · exact action0Part16
    · exact action0Part17
    · exact action0Part18
    · exact action0Part19
    · exact action0Part20
    · exact action0Part21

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
    · exact action1Part15
    · exact action1Part16
    · exact action1Part17
    · exact action1Part18
    · exact action1Part19
    · exact action1Part20
    · exact action1Part21

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block341
end

/- EN.Certificate.ReplayFlagActions.Block341.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block341



open EN.Certificate.ReplayGluingRows.Block341 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (0,
    9), (0, 10), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 20), (0, 21), (0, 22), (0,
    23), (0, 24), (0, 25), (0, 28), (0, 29), (0, 30), (0, 31), (0, 34), (0, 35), (0, 36), (0,
    37), (0, 38), (0, 40), (0, 41), (0, 42)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0,
    50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0,
    60), (0, 61), (0, 62), (0, 63), (0, 64), (0, 65), (0, 66), (0, 67), (0, 68), (0, 69), (0,
    70), (0, 71), (0, 72), (0, 73), (0, 74), (0, 75)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(0, 76), (0, 77), (0, 78), (0, 79), (0, 80), (0, 81), (0,
    82), (0, 83), (0, 84), (0, 85), (0, 86), (0, 87), (0, 88), (0, 132), (0, 133), (0, 135), (0,
    136), (0, 138), (0, 139), (0, 141), (0, 142), (0, 144), (0, 145), (0, 146), (0, 148), (0,
    149), (0, 151), (0, 152), (0, 154), (0, 155), (0, 157), (0, 158)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(0, 159), (0, 161), (0, 162), (0, 164), (0, 165), (0, 166),
    (0, 168), (0, 169), (0, 170), (0, 172), (0, 173), (0, 174), (0, 175), (0, 178), (0, 179),
    (0, 180), (0, 181), (0, 184), (0, 185), (0, 186), (0, 187), (0, 188), (0, 190), (0, 191),
    (0, 192), (0, 194), (0, 195), (0, 196), (0, 197), (0, 199), (0, 200), (0, 202)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(0, 203), (0, 204), (0, 205), (0, 206), (0, 208), (0, 209),
    (0, 210), (0, 212), (0, 213), (0, 214), (0, 215), (0, 216), (0, 217), (0, 218), (0, 219),
    (0, 220), (0, 221), (0, 222), (0, 223), (0, 224), (0, 225), (0, 226), (0, 227), (0, 228),
    (0, 229), (0, 230), (0, 231), (0, 232), (0, 233), (0, 234), (0, 235), (0, 236)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(0, 237), (0, 238), (0, 239), (0, 240), (0, 241), (0, 242),
    (0, 243), (0, 244), (0, 245), (0, 246), (0, 247), (0, 248), (0, 249), (0, 250), (0, 251),
    (0, 252), (0, 253), (0, 254), (0, 295), (0, 296), (0, 298), (0, 299), (0, 301), (0, 302),
    (0, 304), (0, 305), (0, 306), (0, 308), (0, 309), (0, 310), (0, 312), (0, 313)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(0, 315), (0, 316), (0, 317), (0, 319), (0, 320), (0, 322),
    (0, 323), (0, 324), (0, 326), (0, 327), (0, 328), (0, 330), (0, 331), (0, 332), (0, 334),
    (0, 335), (0, 336), (0, 338), (3, 3), (3, 4), (3, 7), (3, 8), (3, 13), (3, 14), (3, 15), (3,
    16), (3, 17), (3, 22), (3, 23), (3, 24), (3, 25), (3, 28)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(3, 29), (3, 30), (3, 31), (3, 34), (3, 35), (3, 36), (3,
    37), (3, 38), (3, 40), (3, 41), (3, 42), (3, 44), (3, 45), (3, 70), (3, 72), (3, 73), (3,
    74), (3, 75), (3, 76), (3, 79), (3, 81), (3, 82), (3, 83), (3, 84), (3, 85), (3, 86), (3,
    151), (3, 154), (3, 155), (3, 157), (3, 161), (3, 164)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(3, 165), (3, 166), (3, 168), (3, 172), (3, 173), (3, 178),
    (3, 179), (3, 180), (3, 181), (3, 186), (3, 187), (3, 190), (3, 191), (3, 192), (3, 195),
    (3, 196), (3, 197), (3, 199), (3, 200), (3, 202), (3, 203), (3, 204), (3, 205), (3, 206),
    (3, 208), (3, 209), (3, 210), (3, 212), (3, 213), (3, 214), (3, 234), (3, 236)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(3, 237), (3, 238), (3, 239), (3, 240), (3, 243), (3, 244),
    (3, 246), (3, 247), (3, 248), (3, 249), (3, 250), (3, 251), (3, 254), (3, 316), (3, 319),
    (3, 320), (3, 322), (3, 326), (3, 327), (3, 330), (3, 331), (3, 332), (3, 334), (3, 338),
    (4, 4), (4, 5), (4, 7), (4, 8), (4, 11), (4, 12), (4, 13), (4, 14)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 22), (4,
    23), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29), (4, 30), (4, 31), (4, 32), (4,
    33), (4, 34), (4, 35), (4, 36), (4, 37), (4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4,
    43), (4, 44), (4, 45), (4, 70), (4, 72), (4, 73)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(4, 74), (4, 75), (4, 76), (4, 79), (4, 81), (4, 82), (4,
    83), (4, 84), (4, 85), (4, 86), (4, 89), (4, 90), (4, 93), (4, 94), (4, 95), (4, 96), (4,
    97), (4, 98), (4, 99), (4, 100), (4, 103), (4, 104), (4, 106), (4, 107), (4, 108), (4, 109),
    (4, 110), (4, 112), (4, 113), (4, 114), (4, 115), (4, 116)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(4, 117), (4, 118), (4, 119), (4, 120), (4, 121), (4, 122),
    (4, 123), (4, 124), (4, 125), (4, 126), (4, 127), (4, 128), (4, 129), (4, 130), (4, 131),
    (4, 151), (4, 153), (4, 154), (4, 155), (4, 156), (4, 157), (4, 160), (4, 161), (4, 163),
    (4, 164), (4, 165), (4, 166), (4, 167), (4, 168), (4, 171), (4, 172), (4, 173)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(4, 176), (4, 177), (4, 178), (4, 179), (4, 180), (4, 181),
    (4, 182), (4, 183), (4, 186), (4, 187), (4, 189), (4, 190), (4, 191), (4, 192), (4, 193),
    (4, 195), (4, 196), (4, 197), (4, 198), (4, 199), (4, 200), (4, 201), (4, 202), (4, 203),
    (4, 204), (4, 205), (4, 206), (4, 207), (4, 208), (4, 209), (4, 210), (4, 211)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(4, 212), (4, 213), (4, 214), (4, 234), (4, 236), (4, 237),
    (4, 238), (4, 239), (4, 240), (4, 243), (4, 244), (4, 246), (4, 247), (4, 248), (4, 249),
    (4, 250), (4, 251), (4, 254), (4, 255), (4, 257), (4, 258), (4, 259), (4, 260), (4, 262),
    (4, 263), (4, 264), (4, 266), (4, 267), (4, 268), (4, 269), (4, 270), (4, 272)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(4, 273), (4, 274), (4, 275), (4, 276), (4, 277), (4, 278),
    (4, 279), (4, 280), (4, 281), (4, 282), (4, 283), (4, 284), (4, 285), (4, 286), (4, 287),
    (4, 288), (4, 289), (4, 290), (4, 291), (4, 292), (4, 293), (4, 294), (4, 316), (4, 318),
    (4, 319), (4, 320), (4, 321), (4, 322), (4, 325), (4, 326), (4, 327), (4, 329)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(4, 330), (4, 331), (4, 332), (4, 333), (4, 334), (4, 337),
    (4, 338), (7, 7), (7, 8), (7, 9), (7, 10), (7, 13), (7, 14), (7, 15), (7, 16), (7, 17), (7,
    20), (7, 21), (7, 22), (7, 23), (7, 24), (7, 25), (7, 28), (7, 29), (7, 30), (7, 31), (7,
    34), (7, 35), (7, 36), (7, 37), (7, 38), (7, 40)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(7, 41), (7, 42), (7, 44), (7, 45), (7, 46), (7, 47), (7,
    48), (7, 49), (7, 50), (7, 51), (7, 52), (7, 53), (7, 54), (7, 55), (7, 56), (7, 57), (7,
    58), (7, 59), (7, 60), (7, 61), (7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67), (7,
    68), (7, 69), (7, 70), (7, 71), (7, 72), (7, 73)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(7, 74), (7, 75), (7, 76), (7, 77), (7, 78), (7, 79), (7,
    80), (7, 81), (7, 82), (7, 83), (7, 84), (7, 85), (7, 86), (7, 87), (7, 88), (7, 132), (7,
    133), (7, 135), (7, 136), (7, 138), (7, 139), (7, 141), (7, 142), (7, 144), (7, 145), (7,
    146), (7, 148), (7, 149), (7, 151), (7, 152), (7, 154), (7, 155)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(7, 157), (7, 158), (7, 159), (7, 161), (7, 162), (7, 164),
    (7, 165), (7, 166), (7, 168), (7, 169), (7, 170), (7, 172), (7, 173), (7, 174), (7, 175),
    (7, 178), (7, 179), (7, 180), (7, 181), (7, 184), (7, 185), (7, 186), (7, 187), (7, 188),
    (7, 190), (7, 191), (7, 192), (7, 194), (7, 195), (7, 196), (7, 197), (7, 199)]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(7, 200), (7, 202), (7, 203), (7, 204), (7, 205), (7, 206),
    (7, 208), (7, 209), (7, 210), (7, 212), (7, 213), (7, 214), (7, 215), (7, 216), (7, 217),
    (7, 218), (7, 219), (7, 220), (7, 221), (7, 222), (7, 223), (7, 224), (7, 225), (7, 226),
    (7, 227), (7, 228), (7, 229), (7, 230), (7, 231), (7, 232), (7, 233), (7, 234)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(7, 235), (7, 236), (7, 237), (7, 238), (7, 239), (7, 240),
    (7, 241), (7, 242), (7, 243), (7, 244), (7, 245), (7, 246), (7, 247), (7, 248), (7, 249),
    (7, 250), (7, 251), (7, 252), (7, 253), (7, 254), (7, 295), (7, 296), (7, 298), (7, 299),
    (7, 301), (7, 302), (7, 304), (7, 305), (7, 306), (7, 308), (7, 309), (7, 310)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(7, 312), (7, 313), (7, 315), (7, 316), (7, 317), (7, 319),
    (7, 320), (7, 322), (7, 323), (7, 324), (7, 326), (7, 327), (7, 328), (7, 330), (7, 331),
    (7, 332), (7, 334), (7, 335), (7, 336), (7, 338), (8, 8), (8, 10), (8, 13), (8, 14), (8,
    15), (8, 16), (8, 17), (8, 20), (8, 21), (8, 22), (8, 23), (8, 24)]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(8, 25), (8, 28), (8, 29), (8, 30), (8, 31), (8, 34), (8,
    35), (8, 36), (8, 37), (8, 38), (8, 40), (8, 41), (8, 42), (8, 44), (8, 45), (8, 46), (8,
    47), (8, 48), (8, 49), (8, 50), (8, 51), (8, 52), (8, 53), (8, 54), (8, 55), (8, 56), (8,
    57), (8, 58), (8, 59), (8, 60), (8, 61), (8, 62)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(8, 63), (8, 64), (8, 65), (8, 66), (8, 67), (8, 68), (8,
    69), (8, 70), (8, 71), (8, 72), (8, 73), (8, 74), (8, 75), (8, 76), (8, 77), (8, 78), (8,
    79), (8, 80), (8, 81), (8, 82), (8, 83), (8, 84), (8, 85), (8, 86), (8, 87), (8, 88), (8,
    132), (8, 133), (8, 135), (8, 136), (8, 138), (8, 139)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(8, 141), (8, 142), (8, 144), (8, 145), (8, 146), (8, 148),
    (8, 149), (8, 151), (8, 152), (8, 154), (8, 155), (8, 157), (8, 158), (8, 159), (8, 161),
    (8, 162), (8, 164), (8, 165), (8, 166), (8, 168), (8, 169), (8, 170), (8, 172), (8, 173),
    (8, 174), (8, 175), (8, 178), (8, 179), (8, 180), (8, 181), (8, 184), (8, 185)]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(8, 186), (8, 187), (8, 188), (8, 190), (8, 191), (8, 192),
    (8, 194), (8, 195), (8, 196), (8, 197), (8, 199), (8, 200), (8, 202), (8, 203), (8, 204),
    (8, 205), (8, 206), (8, 208), (8, 209), (8, 210), (8, 212), (8, 213), (8, 214), (8, 215),
    (8, 216), (8, 217), (8, 218), (8, 219), (8, 220), (8, 221), (8, 222), (8, 223)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(8, 224), (8, 225), (8, 226), (8, 227), (8, 228), (8, 229),
    (8, 230), (8, 231), (8, 232), (8, 233), (8, 234), (8, 235), (8, 236), (8, 237), (8, 238),
    (8, 239), (8, 240), (8, 241), (8, 242), (8, 243), (8, 244), (8, 245), (8, 246), (8, 247),
    (8, 248), (8, 249), (8, 250), (8, 251), (8, 252), (8, 253), (8, 254), (8, 295)]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(8, 296), (8, 298), (8, 299), (8, 301), (8, 302), (8, 304),
    (8, 305), (8, 306), (8, 308), (8, 309), (8, 310), (8, 312), (8, 313), (8, 315), (8, 316),
    (8, 317), (8, 319), (8, 320), (8, 322), (8, 323), (8, 324), (8, 326), (8, 327), (8, 328),
    (8, 330), (8, 331), (8, 332), (8, 334), (8, 335), (8, 336), (8, 338), (13, 13)]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(13, 14), (13, 15), (13, 16), (13, 17), (13, 22), (13, 23),
    (13, 24), (13, 25), (13, 28), (13, 29), (13, 30), (13, 31), (13, 34), (13, 35), (13, 36),
    (13, 37), (13, 38), (13, 40), (13, 41), (13, 42), (13, 44), (13, 45), (13, 70), (13, 72),
    (13, 73), (13, 74), (13, 75), (13, 76), (13, 79), (13, 81), (13, 82), (13, 83)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(13, 84), (13, 85), (13, 86), (13, 151), (13, 154), (13,
    155), (13, 157), (13, 161), (13, 164), (13, 165), (13, 166), (13, 168), (13, 172), (13,
    173), (13, 178), (13, 179), (13, 180), (13, 181), (13, 186), (13, 187), (13, 190), (13,
    191), (13, 192), (13, 195), (13, 196), (13, 197), (13, 199), (13, 200), (13, 202), (13,
    203), (13, 204), (13, 205)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(13, 206), (13, 208), (13, 209), (13, 210), (13, 212), (13,
    213), (13, 214), (13, 234), (13, 236), (13, 237), (13, 238), (13, 239), (13, 240), (13,
    243), (13, 244), (13, 246), (13, 247), (13, 248), (13, 249), (13, 250), (13, 251), (13,
    254), (13, 316), (13, 319), (13, 320), (13, 322), (13, 326), (13, 327), (13, 330), (13,
    331), (13, 332), (13, 334)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(13, 338), (14, 14), (14, 15), (14, 16), (14, 17), (14, 22),
    (14, 23), (14, 24), (14, 25), (14, 28), (14, 29), (14, 30), (14, 31), (14, 34), (14, 35),
    (14, 36), (14, 37), (14, 38), (14, 40), (14, 41), (14, 42), (14, 44), (14, 45), (14, 70),
    (14, 72), (14, 73), (14, 74), (14, 75), (14, 76), (14, 79), (14, 81), (14, 82)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(14, 83), (14, 84), (14, 85), (14, 86), (14, 151), (14,
    154), (14, 155), (14, 157), (14, 161), (14, 164), (14, 165), (14, 166), (14, 168), (14,
    172), (14, 173), (14, 178), (14, 179), (14, 180), (14, 181), (14, 186), (14, 187), (14,
    190), (14, 191), (14, 192), (14, 195), (14, 196), (14, 197), (14, 199), (14, 200), (14,
    202), (14, 203), (14, 204)]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(14, 205), (14, 206), (14, 208), (14, 209), (14, 210), (14,
    212), (14, 213), (14, 214), (14, 234), (14, 236), (14, 237), (14, 238), (14, 239), (14,
    240), (14, 243), (14, 244), (14, 246), (14, 247), (14, 248), (14, 249), (14, 250), (14,
    251), (14, 254), (14, 316), (14, 319), (14, 320), (14, 322), (14, 326), (14, 327), (14,
    330), (14, 331), (14, 332)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(14, 334), (14, 338), (15, 15), (15, 16), (15, 17), (15,
    22), (15, 23), (15, 24), (15, 25), (15, 28), (15, 29), (15, 30), (15, 31), (15, 34), (15,
    35), (15, 36), (15, 37), (15, 38), (15, 40), (15, 41), (15, 42), (15, 44), (15, 45), (15,
    70), (15, 72), (15, 73), (15, 74), (15, 75), (15, 76), (15, 79), (15, 81), (15, 82)]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(15, 83), (15, 84), (15, 85), (15, 86), (15, 151), (15,
    154), (15, 155), (15, 157), (15, 161), (15, 164), (15, 165), (15, 166), (15, 168), (15,
    172), (15, 173), (15, 178), (15, 179), (15, 180), (15, 181), (15, 186), (15, 187), (15,
    190), (15, 191), (15, 192), (15, 195), (15, 196), (15, 197), (15, 199), (15, 200), (15,
    202), (15, 203), (15, 204)]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(15, 205), (15, 206), (15, 208), (15, 209), (15, 210), (15,
    212), (15, 213), (15, 214), (15, 234), (15, 236), (15, 237), (15, 238), (15, 239), (15,
    240), (15, 243), (15, 244), (15, 246), (15, 247), (15, 248), (15, 249), (15, 250), (15,
    251), (15, 254), (15, 316), (15, 319), (15, 320), (15, 322), (15, 326), (15, 327), (15,
    330), (15, 331), (15, 332)]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(15, 334), (15, 338), (16, 16), (16, 17), (16, 18), (16,
    19), (16, 22), (16, 23), (16, 24), (16, 25), (16, 26), (16, 27), (16, 28), (16, 29), (16,
    30), (16, 31), (16, 32), (16, 33), (16, 34), (16, 35), (16, 36), (16, 37), (16, 38), (16,
    39), (16, 40), (16, 41), (16, 42), (16, 43), (16, 44), (16, 45), (16, 70), (16, 72)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(16, 73), (16, 74), (16, 75), (16, 76), (16, 79), (16, 81),
    (16, 82), (16, 83), (16, 84), (16, 85), (16, 86), (16, 89), (16, 90), (16, 93), (16, 94),
    (16, 95), (16, 96), (16, 97), (16, 98), (16, 99), (16, 100), (16, 103), (16, 104), (16,
    106), (16, 107), (16, 108), (16, 109), (16, 110), (16, 112), (16, 113), (16, 114), (16, 115)
    ]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(16, 116), (16, 117), (16, 118), (16, 119), (16, 120), (16,
    121), (16, 122), (16, 123), (16, 124), (16, 125), (16, 126), (16, 127), (16, 128), (16,
    129), (16, 130), (16, 131), (16, 151), (16, 153), (16, 154), (16, 155), (16, 156), (16,
    157), (16, 160), (16, 161), (16, 163), (16, 164), (16, 165), (16, 166), (16, 167), (16,
    168), (16, 171), (16, 172)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(16, 173), (16, 176), (16, 177), (16, 178), (16, 179), (16,
    180), (16, 181), (16, 182), (16, 183), (16, 186), (16, 187), (16, 189), (16, 190), (16,
    191), (16, 192), (16, 193), (16, 195), (16, 196), (16, 197), (16, 198), (16, 199), (16,
    200), (16, 201), (16, 202), (16, 203), (16, 204), (16, 205), (16, 206), (16, 207), (16,
    208), (16, 209), (16, 210)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(16, 211), (16, 212), (16, 213), (16, 214), (16, 234), (16,
    236), (16, 237), (16, 238), (16, 239), (16, 240), (16, 243), (16, 244), (16, 246), (16,
    247), (16, 248), (16, 249), (16, 250), (16, 251), (16, 254), (16, 255), (16, 257), (16,
    258), (16, 259), (16, 260), (16, 262), (16, 263), (16, 264), (16, 266), (16, 267), (16,
    268), (16, 269), (16, 270)]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(16, 272), (16, 273), (16, 274), (16, 275), (16, 276), (16,
    277), (16, 278), (16, 279), (16, 280), (16, 281), (16, 282), (16, 283), (16, 284), (16,
    285), (16, 286), (16, 287), (16, 288), (16, 289), (16, 290), (16, 291), (16, 292), (16,
    293), (16, 294), (16, 316), (16, 318), (16, 319), (16, 320), (16, 321), (16, 322), (16,
    325), (16, 326), (16, 327)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(16, 329), (16, 330), (16, 331), (16, 332), (16, 333), (16,
    334), (16, 337), (16, 338), (17, 17), (17, 19), (17, 22), (17, 23), (17, 24), (17, 25), (17,
    26), (17, 27), (17, 28), (17, 29), (17, 30), (17, 31), (17, 32), (17, 33), (17, 34), (17,
    35), (17, 36), (17, 37), (17, 38), (17, 39), (17, 40), (17, 41), (17, 42), (17, 43)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(17, 44), (17, 45), (17, 70), (17, 72), (17, 73), (17, 74),
    (17, 75), (17, 76), (17, 79), (17, 81), (17, 82), (17, 83), (17, 84), (17, 85), (17, 86),
    (17, 89), (17, 90), (17, 93), (17, 94), (17, 95), (17, 96), (17, 97), (17, 98), (17, 99),
    (17, 100), (17, 103), (17, 104), (17, 106), (17, 107), (17, 108), (17, 109), (17, 110)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(17, 112), (17, 113), (17, 114), (17, 115), (17, 116), (17,
    117), (17, 118), (17, 119), (17, 120), (17, 121), (17, 122), (17, 123), (17, 124), (17,
    125), (17, 126), (17, 127), (17, 128), (17, 129), (17, 130), (17, 131), (17, 151), (17,
    153), (17, 154), (17, 155), (17, 156), (17, 157), (17, 160), (17, 161), (17, 163), (17,
    164), (17, 165), (17, 166)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(17, 167), (17, 168), (17, 171), (17, 172), (17, 173), (17,
    176), (17, 177), (17, 178), (17, 179), (17, 180), (17, 181), (17, 182), (17, 183), (17,
    186), (17, 187), (17, 189), (17, 190), (17, 191), (17, 192), (17, 193), (17, 195), (17,
    196), (17, 197), (17, 198), (17, 199), (17, 200), (17, 201), (17, 202), (17, 203), (17,
    204), (17, 205), (17, 206)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(17, 207), (17, 208), (17, 209), (17, 210), (17, 211), (17,
    212), (17, 213), (17, 214), (17, 234), (17, 236), (17, 237), (17, 238), (17, 239), (17,
    240), (17, 243), (17, 244), (17, 246), (17, 247), (17, 248), (17, 249), (17, 250), (17,
    251), (17, 254), (17, 255), (17, 257), (17, 258), (17, 259), (17, 260), (17, 262), (17,
    263), (17, 264), (17, 266)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(17, 267), (17, 268), (17, 269), (17, 270), (17, 272), (17,
    273), (17, 274), (17, 275), (17, 276), (17, 277), (17, 278), (17, 279), (17, 280), (17,
    281), (17, 282), (17, 283), (17, 284), (17, 285), (17, 286), (17, 287), (17, 288), (17,
    289), (17, 290), (17, 291), (17, 292), (17, 293), (17, 294), (17, 316), (17, 318), (17,
    319), (17, 320), (17, 321)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(17, 322), (17, 325), (17, 326), (17, 327), (17, 329), (17,
    330), (17, 331), (17, 332), (17, 333), (17, 334), (17, 337), (17, 338), (22, 22), (22, 23),
    (22, 24), (22, 25), (22, 28), (22, 29), (22, 30), (22, 31), (22, 34), (22, 35), (22, 36),
    (22, 37), (22, 38), (22, 40), (22, 41), (22, 42), (22, 44), (22, 45), (22, 46), (22, 47)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(22, 48), (22, 49), (22, 50), (22, 51), (22, 52), (22, 53),
    (22, 54), (22, 55), (22, 56), (22, 57), (22, 58), (22, 59), (22, 60), (22, 61), (22, 62),
    (22, 63), (22, 64), (22, 65), (22, 66), (22, 67), (22, 68), (22, 69), (22, 70), (22, 71),
    (22, 72), (22, 73), (22, 74), (22, 75), (22, 76), (22, 77), (22, 78), (22, 79)]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(22, 80), (22, 81), (22, 82), (22, 83), (22, 84), (22, 85),
    (22, 86), (22, 87), (22, 88), (22, 132), (22, 133), (22, 135), (22, 136), (22, 138), (22,
    139), (22, 141), (22, 142), (22, 144), (22, 145), (22, 146), (22, 148), (22, 149), (22,
    151), (22, 152), (22, 154), (22, 155), (22, 157), (22, 158), (22, 159), (22, 161), (22,
    162), (22, 164)]

/-- The flag-pair coordinate page beginning at representative 1696. -/
def points1696 : Array (ℕ × ℕ) := #[(22, 165), (22, 166), (22, 168), (22, 169), (22, 170), (22,
    172), (22, 173), (22, 174), (22, 175), (22, 178), (22, 179), (22, 180), (22, 181), (22,
    184), (22, 185), (22, 186), (22, 187), (22, 188), (22, 190), (22, 191), (22, 192), (22,
    194), (22, 195), (22, 196), (22, 197), (22, 199), (22, 200), (22, 202), (22, 203), (22,
    204), (22, 205), (22, 206)]

/-- The flag-pair coordinate page beginning at representative 1728. -/
def points1728 : Array (ℕ × ℕ) := #[(22, 208), (22, 209), (22, 210), (22, 212), (22, 213), (22,
    214), (22, 215), (22, 216), (22, 217), (22, 218), (22, 219), (22, 220), (22, 221), (22,
    222), (22, 223), (22, 224), (22, 225), (22, 226), (22, 227), (22, 228), (22, 229), (22,
    230), (22, 231), (22, 232), (22, 233), (22, 234), (22, 235), (22, 236), (22, 237), (22,
    238), (22, 239), (22, 240)]

/-- The flag-pair coordinate page beginning at representative 1760. -/
def points1760 : Array (ℕ × ℕ) := #[(22, 241), (22, 242), (22, 243), (22, 244), (22, 245), (22,
    246), (22, 247), (22, 248), (22, 249), (22, 250), (22, 251), (22, 252), (22, 253), (22,
    254), (22, 295), (22, 296), (22, 298), (22, 299), (22, 301), (22, 302), (22, 304), (22,
    305), (22, 306), (22, 308), (22, 309), (22, 310), (22, 312), (22, 313), (22, 315), (22,
    316), (22, 317), (22, 319)]

/-- The flag-pair coordinate page beginning at representative 1792. -/
def points1792 : Array (ℕ × ℕ) := #[(22, 320), (22, 322), (22, 323), (22, 324), (22, 326), (22,
    327), (22, 328), (22, 330), (22, 331), (22, 332), (22, 334), (22, 335), (22, 336), (22,
    338), (23, 23), (23, 24), (23, 25), (23, 28), (23, 29), (23, 30), (23, 31), (23, 34), (23,
    35), (23, 36), (23, 37), (23, 38), (23, 40), (23, 41), (23, 42), (23, 44), (23, 45), (23,
    46)]

/-- The flag-pair coordinate page beginning at representative 1824. -/
def points1824 : Array (ℕ × ℕ) := #[(23, 47), (23, 49), (23, 50), (23, 51), (23, 52), (23, 53),
    (23, 54), (23, 55), (23, 56), (23, 57), (23, 58), (23, 59), (23, 60), (23, 61), (23, 62),
    (23, 63), (23, 64), (23, 65), (23, 66), (23, 67), (23, 68), (23, 69), (23, 70), (23, 71),
    (23, 72), (23, 73), (23, 74), (23, 75), (23, 76), (23, 77), (23, 78), (23, 79)]

/-- The flag-pair coordinate page beginning at representative 1856. -/
def points1856 : Array (ℕ × ℕ) := #[(23, 80), (23, 81), (23, 82), (23, 83), (23, 84), (23, 85),
    (23, 86), (23, 87), (23, 88), (23, 132), (23, 133), (23, 135), (23, 136), (23, 138), (23,
    139), (23, 141), (23, 142), (23, 144), (23, 145), (23, 146), (23, 148), (23, 149), (23,
    151), (23, 152), (23, 154), (23, 155), (23, 157), (23, 158), (23, 159), (23, 161), (23,
    162), (23, 164)]

/-- The flag-pair coordinate page beginning at representative 1888. -/
def points1888 : Array (ℕ × ℕ) := #[(23, 165), (23, 166), (23, 168), (23, 169), (23, 170), (23,
    172), (23, 173), (23, 174), (23, 175), (23, 178), (23, 179), (23, 180), (23, 181), (23,
    184), (23, 185), (23, 186), (23, 187), (23, 188), (23, 190), (23, 191), (23, 192), (23,
    194), (23, 195), (23, 196), (23, 197), (23, 199), (23, 200), (23, 202), (23, 203), (23,
    204), (23, 205), (23, 206)]

/-- The flag-pair coordinate page beginning at representative 1920. -/
def points1920 : Array (ℕ × ℕ) := #[(23, 208), (23, 209), (23, 210), (23, 212), (23, 213), (23,
    214), (23, 215), (23, 216), (23, 217), (23, 218), (23, 219), (23, 220), (23, 221), (23,
    222), (23, 223), (23, 224), (23, 225), (23, 226), (23, 227), (23, 228), (23, 229), (23,
    230), (23, 231), (23, 232), (23, 233), (23, 234), (23, 235), (23, 236), (23, 237), (23,
    238), (23, 239), (23, 240)]

/-- The flag-pair coordinate page beginning at representative 1952. -/
def points1952 : Array (ℕ × ℕ) := #[(23, 241), (23, 242), (23, 243), (23, 244), (23, 245), (23,
    246), (23, 247), (23, 248), (23, 249), (23, 250), (23, 251), (23, 252), (23, 253), (23,
    254), (23, 295), (23, 296), (23, 298), (23, 299), (23, 301), (23, 302), (23, 304), (23,
    305), (23, 306), (23, 308), (23, 309), (23, 310), (23, 312), (23, 313), (23, 315), (23,
    316), (23, 317), (23, 319)]

/-- The flag-pair coordinate page beginning at representative 1984. -/
def points1984 : Array (ℕ × ℕ) := #[(23, 320), (23, 322), (23, 323), (23, 324), (23, 326), (23,
    327), (23, 328), (23, 330), (23, 331), (23, 332), (23, 334), (23, 335), (23, 336), (23,
    338), (24, 24), (24, 25), (24, 26), (24, 27), (24, 28), (24, 29), (24, 30), (24, 31), (24,
    32), (24, 33), (24, 34), (24, 35), (24, 36), (24, 37), (24, 38), (24, 39), (24, 40), (24,
    41)]

/-- The flag-pair coordinate page beginning at representative 2016. -/
def points2016 : Array (ℕ × ℕ) := #[(24, 42), (24, 43), (24, 44), (24, 45), (24, 46), (24, 47),
    (24, 50), (24, 51), (24, 52), (24, 53), (24, 54), (24, 55), (24, 56), (24, 57), (24, 58),
    (24, 59), (24, 60), (24, 61), (24, 62), (24, 63), (24, 64), (24, 65), (24, 66), (24, 67),
    (24, 68), (24, 69), (24, 70), (24, 71), (24, 72), (24, 73), (24, 74), (24, 75)]

/-- The flag-pair coordinate page beginning at representative 2048. -/
def points2048 : Array (ℕ × ℕ) := #[(24, 76), (24, 77), (24, 78), (24, 79), (24, 80), (24, 81),
    (24, 82), (24, 83), (24, 84), (24, 85), (24, 86), (24, 87), (24, 88), (24, 90), (24, 91),
    (24, 92), (24, 95), (24, 96), (24, 97), (24, 98), (24, 99), (24, 100), (24, 101), (24, 102),
    (24, 103), (24, 104), (24, 105), (24, 106), (24, 107), (24, 108), (24, 109), (24, 110)]

/-- The flag-pair coordinate page beginning at representative 2080. -/
def points2080 : Array (ℕ × ℕ) := #[(24, 111), (24, 112), (24, 113), (24, 114), (24, 115), (24,
    116), (24, 117), (24, 118), (24, 119), (24, 120), (24, 121), (24, 122), (24, 123), (24,
    124), (24, 125), (24, 126), (24, 127), (24, 128), (24, 129), (24, 130), (24, 131), (24,
    132), (24, 133), (24, 134), (24, 135), (24, 136), (24, 137), (24, 138), (24, 139), (24,
    140), (24, 141), (24, 142)]

/-- The flag-pair coordinate page beginning at representative 2112. -/
def points2112 : Array (ℕ × ℕ) := #[(24, 143), (24, 144), (24, 145), (24, 146), (24, 147), (24,
    148), (24, 149), (24, 150), (24, 151), (24, 152), (24, 153), (24, 154), (24, 155), (24,
    156), (24, 157), (24, 158), (24, 159), (24, 160), (24, 161), (24, 162), (24, 163), (24,
    164), (24, 165), (24, 166), (24, 167), (24, 168), (24, 169), (24, 170), (24, 171), (24,
    172), (24, 173), (24, 174)]

/-- The flag-pair coordinate page beginning at representative 2144. -/
def points2144 : Array (ℕ × ℕ) := #[(24, 175), (24, 176), (24, 177), (24, 178), (24, 179), (24,
    180), (24, 181), (24, 182), (24, 183), (24, 184), (24, 185), (24, 186), (24, 187), (24,
    188), (24, 189), (24, 190), (24, 191), (24, 192), (24, 193), (24, 194), (24, 195), (24,
    196), (24, 197), (24, 198), (24, 199), (24, 200), (24, 201), (24, 202), (24, 203), (24,
    204), (24, 205), (24, 206)]

/-- The flag-pair coordinate page beginning at representative 2176. -/
def points2176 : Array (ℕ × ℕ) := #[(24, 207), (24, 208), (24, 209), (24, 210), (24, 211), (24,
    212), (24, 213), (24, 214), (24, 215), (24, 216), (24, 217), (24, 218), (24, 219), (24,
    220), (24, 221), (24, 222), (24, 223), (24, 224), (24, 225), (24, 226), (24, 227), (24,
    228), (24, 229), (24, 230), (24, 231), (24, 232), (24, 233), (24, 234), (24, 235), (24,
    236), (24, 237), (24, 238)]

/-- The flag-pair coordinate page beginning at representative 2208. -/
def points2208 : Array (ℕ × ℕ) := #[(24, 239), (24, 240), (24, 241), (24, 242), (24, 243), (24,
    244), (24, 245), (24, 246), (24, 247), (24, 248), (24, 249), (24, 250), (24, 251), (24,
    252), (24, 253), (24, 254), (24, 255), (24, 256), (24, 257), (24, 258), (24, 259), (24,
    260), (24, 261), (24, 262), (24, 263), (24, 264), (24, 265), (24, 266), (24, 267), (24,
    268), (24, 269), (24, 270)]

/-- The flag-pair coordinate page beginning at representative 2240. -/
def points2240 : Array (ℕ × ℕ) := #[(24, 271), (24, 272), (24, 273), (24, 274), (24, 275), (24,
    276), (24, 277), (24, 278), (24, 279), (24, 280), (24, 281), (24, 282), (24, 283), (24,
    284), (24, 285), (24, 286), (24, 287), (24, 288), (24, 289), (24, 290), (24, 291), (24,
    292), (24, 293), (24, 294), (24, 295), (24, 296), (24, 297), (24, 298), (24, 299), (24,
    300), (24, 301), (24, 302)]

/-- The flag-pair coordinate page beginning at representative 2272. -/
def points2272 : Array (ℕ × ℕ) := #[(24, 303), (24, 304), (24, 305), (24, 306), (24, 307), (24,
    308), (24, 309), (24, 310), (24, 311), (24, 312), (24, 313), (24, 314), (24, 315), (24,
    316), (24, 317), (24, 318), (24, 319), (24, 320), (24, 321), (24, 322), (24, 323), (24,
    324), (24, 325), (24, 326), (24, 327), (24, 328), (24, 329), (24, 330), (24, 331), (24,
    332), (24, 333), (24, 334)]

/-- The flag-pair coordinate page beginning at representative 2304. -/
def points2304 : Array (ℕ × ℕ) := #[(24, 335), (24, 336), (24, 337), (24, 338), (25, 25), (25,
    27), (25, 28), (25, 29), (25, 30), (25, 31), (25, 32), (25, 33), (25, 34), (25, 35), (25,
    36), (25, 37), (25, 38), (25, 39), (25, 40), (25, 41), (25, 42), (25, 43), (25, 44), (25,
    45), (25, 47), (25, 51), (25, 52), (25, 53), (25, 54), (25, 55), (25, 56), (25, 57)]

/-- The flag-pair coordinate page beginning at representative 2336. -/
def points2336 : Array (ℕ × ℕ) := #[(25, 58), (25, 59), (25, 60), (25, 61), (25, 62), (25, 63),
    (25, 64), (25, 65), (25, 66), (25, 67), (25, 68), (25, 69), (25, 70), (25, 71), (25, 72),
    (25, 73), (25, 74), (25, 75), (25, 76), (25, 77), (25, 78), (25, 79), (25, 80), (25, 81),
    (25, 82), (25, 83), (25, 84), (25, 85), (25, 86), (25, 87), (25, 88), (25, 92)]

/-- The flag-pair coordinate page beginning at representative 2368. -/
def points2368 : Array (ℕ × ℕ) := #[(25, 95), (25, 96), (25, 97), (25, 98), (25, 99), (25, 100),
    (25, 101), (25, 102), (25, 103), (25, 104), (25, 105), (25, 106), (25, 107), (25, 108), (25,
    109), (25, 110), (25, 111), (25, 112), (25, 113), (25, 114), (25, 115), (25, 116), (25,
    117), (25, 118), (25, 119), (25, 120), (25, 121), (25, 122), (25, 123), (25, 124), (25,
    125), (25, 126)]

/-- The flag-pair coordinate page beginning at representative 2400. -/
def points2400 : Array (ℕ × ℕ) := #[(25, 127), (25, 128), (25, 129), (25, 130), (25, 131), (25,
    132), (25, 133), (25, 134), (25, 135), (25, 136), (25, 137), (25, 138), (25, 139), (25,
    140), (25, 141), (25, 142), (25, 143), (25, 144), (25, 145), (25, 146), (25, 147), (25,
    148), (25, 149), (25, 150), (25, 151), (25, 152), (25, 153), (25, 154), (25, 155), (25,
    156), (25, 157), (25, 158)]

/-- The flag-pair coordinate page beginning at representative 2432. -/
def points2432 : Array (ℕ × ℕ) := #[(25, 159), (25, 160), (25, 161), (25, 162), (25, 163), (25,
    164), (25, 165), (25, 166), (25, 167), (25, 168), (25, 169), (25, 170), (25, 171), (25,
    172), (25, 173), (25, 174), (25, 175), (25, 176), (25, 177), (25, 178), (25, 179), (25,
    180), (25, 181), (25, 182), (25, 183), (25, 184), (25, 185), (25, 186), (25, 187), (25,
    188), (25, 189), (25, 190)]

/-- The flag-pair coordinate page beginning at representative 2464. -/
def points2464 : Array (ℕ × ℕ) := #[(25, 191), (25, 192), (25, 193), (25, 194), (25, 195), (25,
    196), (25, 197), (25, 198), (25, 199), (25, 200), (25, 201), (25, 202), (25, 203), (25,
    204), (25, 205), (25, 206), (25, 207), (25, 208), (25, 209), (25, 210), (25, 211), (25,
    212), (25, 213), (25, 214), (25, 215), (25, 216), (25, 217), (25, 218), (25, 219), (25,
    220), (25, 221), (25, 222)]

/-- The flag-pair coordinate page beginning at representative 2496. -/
def points2496 : Array (ℕ × ℕ) := #[(25, 223), (25, 224), (25, 225), (25, 226), (25, 227), (25,
    228), (25, 229), (25, 230), (25, 231), (25, 232), (25, 233), (25, 234), (25, 235), (25,
    236), (25, 237), (25, 238), (25, 239), (25, 240), (25, 241), (25, 242), (25, 243), (25,
    244), (25, 245), (25, 246), (25, 247), (25, 248), (25, 249), (25, 250), (25, 251), (25,
    252), (25, 253), (25, 254)]

/-- The flag-pair coordinate page beginning at representative 2528. -/
def points2528 : Array (ℕ × ℕ) := #[(25, 255), (25, 256), (25, 257), (25, 258), (25, 259), (25,
    260), (25, 261), (25, 262), (25, 263), (25, 264), (25, 265), (25, 266), (25, 267), (25,
    268), (25, 269), (25, 270), (25, 271), (25, 272), (25, 273), (25, 274), (25, 275), (25,
    276), (25, 277), (25, 278), (25, 279), (25, 280), (25, 281), (25, 282), (25, 283), (25,
    284), (25, 285), (25, 286)]

/-- The flag-pair coordinate page beginning at representative 2560. -/
def points2560 : Array (ℕ × ℕ) := #[(25, 287), (25, 288), (25, 289), (25, 290), (25, 291), (25,
    292), (25, 293), (25, 294), (25, 295), (25, 296), (25, 297), (25, 298), (25, 299), (25,
    300), (25, 301), (25, 302), (25, 303), (25, 304), (25, 305), (25, 306), (25, 307), (25,
    308), (25, 309), (25, 310), (25, 311), (25, 312), (25, 313), (25, 314), (25, 315), (25,
    316), (25, 317), (25, 318)]

/-- The flag-pair coordinate page beginning at representative 2592. -/
def points2592 : Array (ℕ × ℕ) := #[(25, 319), (25, 320), (25, 321), (25, 322), (25, 323), (25,
    324), (25, 325), (25, 326), (25, 327), (25, 328), (25, 329), (25, 330), (25, 331), (25,
    332), (25, 333), (25, 334), (25, 335), (25, 336), (25, 337), (25, 338), (28, 28), (28, 29),
    (28, 30), (28, 31), (28, 34), (28, 35), (28, 36), (28, 37), (28, 38), (28, 40), (28, 41),
    (28, 42)]

/-- The flag-pair coordinate page beginning at representative 2624. -/
def points2624 : Array (ℕ × ℕ) := #[(28, 44), (28, 45), (28, 52), (28, 53), (28, 54), (28, 55),
    (28, 56), (28, 57), (28, 58), (28, 59), (28, 60), (28, 61), (28, 62), (28, 63), (28, 64),
    (28, 65), (28, 66), (28, 67), (28, 68), (28, 69), (28, 70), (28, 71), (28, 72), (28, 73),
    (28, 74), (28, 75), (28, 76), (28, 77), (28, 78), (28, 79), (28, 80), (28, 81)]

/-- The flag-pair coordinate page beginning at representative 2656. -/
def points2656 : Array (ℕ × ℕ) := #[(28, 82), (28, 83), (28, 84), (28, 85), (28, 86), (28, 87),
    (28, 88), (28, 132), (28, 133), (28, 135), (28, 136), (28, 138), (28, 139), (28, 141), (28,
    142), (28, 144), (28, 145), (28, 146), (28, 148), (28, 149), (28, 151), (28, 152), (28,
    154), (28, 155), (28, 157), (28, 158), (28, 159), (28, 161), (28, 162), (28, 164), (28,
    165), (28, 166)]

/-- The flag-pair coordinate page beginning at representative 2688. -/
def points2688 : Array (ℕ × ℕ) := #[(28, 168), (28, 169), (28, 170), (28, 172), (28, 173), (28,
    174), (28, 175), (28, 178), (28, 179), (28, 180), (28, 181), (28, 184), (28, 185), (28,
    186), (28, 187), (28, 188), (28, 190), (28, 191), (28, 192), (28, 194), (28, 195), (28,
    196), (28, 197), (28, 199), (28, 200), (28, 202), (28, 203), (28, 204), (28, 205), (28,
    206), (28, 208), (28, 209)]

/-- The flag-pair coordinate page beginning at representative 2720. -/
def points2720 : Array (ℕ × ℕ) := #[(28, 210), (28, 212), (28, 213), (28, 214), (28, 215), (28,
    216), (28, 217), (28, 218), (28, 219), (28, 220), (28, 221), (28, 222), (28, 223), (28,
    224), (28, 225), (28, 226), (28, 227), (28, 228), (28, 229), (28, 230), (28, 231), (28,
    232), (28, 233), (28, 234), (28, 235), (28, 236), (28, 237), (28, 238), (28, 239), (28,
    240), (28, 241), (28, 242)]

/-- The flag-pair coordinate page beginning at representative 2752. -/
def points2752 : Array (ℕ × ℕ) := #[(28, 243), (28, 244), (28, 245), (28, 246), (28, 247), (28,
    248), (28, 249), (28, 250), (28, 251), (28, 252), (28, 253), (28, 254), (28, 295), (28,
    296), (28, 298), (28, 299), (28, 301), (28, 302), (28, 304), (28, 305), (28, 306), (28,
    308), (28, 309), (28, 310), (28, 312), (28, 313), (28, 315), (28, 316), (28, 317), (28,
    319), (28, 320), (28, 322)]

/-- The flag-pair coordinate page beginning at representative 2784. -/
def points2784 : Array (ℕ × ℕ) := #[(28, 323), (28, 324), (28, 326), (28, 327), (28, 328), (28,
    330), (28, 331), (28, 332), (28, 334), (28, 335), (28, 336), (28, 338), (29, 29), (29, 30),
    (29, 31), (29, 34), (29, 35), (29, 36), (29, 37), (29, 38), (29, 40), (29, 41), (29, 42),
    (29, 44), (29, 45), (29, 53), (29, 54), (29, 55), (29, 56), (29, 57), (29, 58), (29, 59)]

/-- The flag-pair coordinate page beginning at representative 2816. -/
def points2816 : Array (ℕ × ℕ) := #[(29, 60), (29, 61), (29, 62), (29, 63), (29, 64), (29, 65),
    (29, 66), (29, 67), (29, 68), (29, 69), (29, 70), (29, 71), (29, 72), (29, 73), (29, 74),
    (29, 75), (29, 76), (29, 77), (29, 78), (29, 79), (29, 80), (29, 81), (29, 82), (29, 83),
    (29, 84), (29, 85), (29, 86), (29, 87), (29, 88), (29, 132), (29, 133), (29, 135)]

/-- The flag-pair coordinate page beginning at representative 2848. -/
def points2848 : Array (ℕ × ℕ) := #[(29, 136), (29, 138), (29, 139), (29, 141), (29, 142), (29,
    144), (29, 145), (29, 146), (29, 148), (29, 149), (29, 151), (29, 152), (29, 154), (29,
    155), (29, 157), (29, 158), (29, 159), (29, 161), (29, 162), (29, 164), (29, 165), (29,
    166), (29, 168), (29, 169), (29, 170), (29, 172), (29, 173), (29, 174), (29, 175), (29,
    178), (29, 179), (29, 180)]

/-- The flag-pair coordinate page beginning at representative 2880. -/
def points2880 : Array (ℕ × ℕ) := #[(29, 181), (29, 184), (29, 185), (29, 186), (29, 187), (29,
    188), (29, 190), (29, 191), (29, 192), (29, 194), (29, 195), (29, 196), (29, 197), (29,
    199), (29, 200), (29, 202), (29, 203), (29, 204), (29, 205), (29, 206), (29, 208), (29,
    209), (29, 210), (29, 212), (29, 213), (29, 214), (29, 215), (29, 216), (29, 217), (29,
    218), (29, 219), (29, 220)]

/-- The flag-pair coordinate page beginning at representative 2912. -/
def points2912 : Array (ℕ × ℕ) := #[(29, 221), (29, 222), (29, 223), (29, 224), (29, 225), (29,
    226), (29, 227), (29, 228), (29, 229), (29, 230), (29, 231), (29, 232), (29, 233), (29,
    234), (29, 235), (29, 236), (29, 237), (29, 238), (29, 239), (29, 240), (29, 241), (29,
    242), (29, 243), (29, 244), (29, 245), (29, 246), (29, 247), (29, 248), (29, 249), (29,
    250), (29, 251), (29, 252)]

/-- The flag-pair coordinate page beginning at representative 2944. -/
def points2944 : Array (ℕ × ℕ) := #[(29, 253), (29, 254), (29, 295), (29, 296), (29, 298), (29,
    299), (29, 301), (29, 302), (29, 304), (29, 305), (29, 306), (29, 308), (29, 309), (29,
    310), (29, 312), (29, 313), (29, 315), (29, 316), (29, 317), (29, 319), (29, 320), (29,
    322), (29, 323), (29, 324), (29, 326), (29, 327), (29, 328), (29, 330), (29, 331), (29,
    332), (29, 334), (29, 335)]

/-- The flag-pair coordinate page beginning at representative 2976. -/
def points2976 : Array (ℕ × ℕ) := #[(29, 336), (29, 338), (30, 30), (30, 31), (30, 32), (30,
    33), (30, 34), (30, 35), (30, 36), (30, 37), (30, 38), (30, 39), (30, 40), (30, 41), (30,
    42), (30, 43), (30, 44), (30, 45), (30, 54), (30, 55), (30, 56), (30, 57), (30, 58), (30,
    59), (30, 60), (30, 61), (30, 62), (30, 63), (30, 64), (30, 65), (30, 66), (30, 67)]

/-- The flag-pair coordinate page beginning at representative 3008. -/
def points3008 : Array (ℕ × ℕ) := #[(30, 68), (30, 69), (30, 70), (30, 71), (30, 72), (30, 73),
    (30, 74), (30, 75), (30, 76), (30, 77), (30, 78), (30, 79), (30, 80), (30, 81), (30, 82),
    (30, 83), (30, 84), (30, 85), (30, 86), (30, 87), (30, 88), (30, 97), (30, 98), (30, 100),
    (30, 101), (30, 102), (30, 103), (30, 104), (30, 105), (30, 106), (30, 107), (30, 108)]

/-- The flag-pair coordinate page beginning at representative 3040. -/
def points3040 : Array (ℕ × ℕ) := #[(30, 109), (30, 110), (30, 111), (30, 112), (30, 113), (30,
    114), (30, 115), (30, 116), (30, 117), (30, 118), (30, 119), (30, 120), (30, 121), (30,
    122), (30, 123), (30, 124), (30, 125), (30, 126), (30, 127), (30, 128), (30, 129), (30,
    130), (30, 131), (30, 132), (30, 133), (30, 134), (30, 135), (30, 136), (30, 137), (30,
    138), (30, 139), (30, 140)]

/-- The flag-pair coordinate page beginning at representative 3072. -/
def points3072 : Array (ℕ × ℕ) := #[(30, 141), (30, 142), (30, 143), (30, 144), (30, 145), (30,
    146), (30, 147), (30, 148), (30, 149), (30, 150), (30, 151), (30, 152), (30, 153), (30,
    154), (30, 155), (30, 156), (30, 157), (30, 158), (30, 159), (30, 160), (30, 161), (30,
    162), (30, 163), (30, 164), (30, 165), (30, 166), (30, 167), (30, 168), (30, 169), (30,
    170), (30, 171), (30, 172)]

/-- The flag-pair coordinate page beginning at representative 3104. -/
def points3104 : Array (ℕ × ℕ) := #[(30, 173), (30, 174), (30, 175), (30, 176), (30, 177), (30,
    178), (30, 179), (30, 180), (30, 181), (30, 182), (30, 183), (30, 184), (30, 185), (30,
    186), (30, 187), (30, 188), (30, 189), (30, 190), (30, 191), (30, 192), (30, 193), (30,
    194), (30, 195), (30, 196), (30, 197), (30, 198), (30, 199), (30, 200), (30, 201), (30,
    202), (30, 203), (30, 204)]

/-- The flag-pair coordinate page beginning at representative 3136. -/
def points3136 : Array (ℕ × ℕ) := #[(30, 205), (30, 206), (30, 207), (30, 208), (30, 209), (30,
    210), (30, 211), (30, 212), (30, 213), (30, 214), (30, 215), (30, 216), (30, 217), (30,
    218), (30, 219), (30, 220), (30, 221), (30, 222), (30, 223), (30, 224), (30, 225), (30,
    226), (30, 227), (30, 228), (30, 229), (30, 230), (30, 231), (30, 232), (30, 233), (30,
    234), (30, 235), (30, 236)]

/-- The flag-pair coordinate page beginning at representative 3168. -/
def points3168 : Array (ℕ × ℕ) := #[(30, 237), (30, 238), (30, 239), (30, 240), (30, 241), (30,
    242), (30, 243), (30, 244), (30, 245), (30, 246), (30, 247), (30, 248), (30, 249), (30,
    250), (30, 251), (30, 252), (30, 253), (30, 254), (30, 255), (30, 256), (30, 257), (30,
    258), (30, 259), (30, 260), (30, 261), (30, 262), (30, 263), (30, 264), (30, 265), (30,
    266), (30, 267), (30, 268)]

/-- The flag-pair coordinate page beginning at representative 3200. -/
def points3200 : Array (ℕ × ℕ) := #[(30, 269), (30, 270), (30, 271), (30, 272), (30, 273), (30,
    274), (30, 275), (30, 276), (30, 277), (30, 278), (30, 279), (30, 280), (30, 281), (30,
    282), (30, 283), (30, 284), (30, 285), (30, 286), (30, 287), (30, 288), (30, 289), (30,
    290), (30, 291), (30, 292), (30, 293), (30, 294), (30, 295), (30, 296), (30, 297), (30,
    298), (30, 299), (30, 300)]

/-- The flag-pair coordinate page beginning at representative 3232. -/
def points3232 : Array (ℕ × ℕ) := #[(30, 301), (30, 302), (30, 303), (30, 304), (30, 305), (30,
    306), (30, 307), (30, 308), (30, 309), (30, 310), (30, 311), (30, 312), (30, 313), (30,
    314), (30, 315), (30, 316), (30, 317), (30, 318), (30, 319), (30, 320), (30, 321), (30,
    322), (30, 323), (30, 324), (30, 325), (30, 326), (30, 327), (30, 328), (30, 329), (30,
    330), (30, 331), (30, 332)]

/-- The flag-pair coordinate page beginning at representative 3264. -/
def points3264 : Array (ℕ × ℕ) := #[(30, 333), (30, 334), (30, 335), (30, 336), (30, 337), (30,
    338), (31, 31), (31, 33), (31, 34), (31, 35), (31, 36), (31, 37), (31, 38), (31, 39), (31,
    40), (31, 41), (31, 42), (31, 43), (31, 44), (31, 45), (31, 55), (31, 56), (31, 57), (31,
    59), (31, 60), (31, 61), (31, 62), (31, 63), (31, 64), (31, 65), (31, 66), (31, 67)]

/-- The flag-pair coordinate page beginning at representative 3296. -/
def points3296 : Array (ℕ × ℕ) := #[(31, 68), (31, 69), (31, 70), (31, 71), (31, 72), (31, 73),
    (31, 74), (31, 75), (31, 76), (31, 77), (31, 78), (31, 79), (31, 80), (31, 81), (31, 82),
    (31, 83), (31, 84), (31, 85), (31, 86), (31, 87), (31, 88), (31, 97), (31, 98), (31, 102),
    (31, 103), (31, 104), (31, 105), (31, 106), (31, 107), (31, 108), (31, 109), (31, 110)]

/-- The flag-pair coordinate page beginning at representative 3328. -/
def points3328 : Array (ℕ × ℕ) := #[(31, 111), (31, 112), (31, 113), (31, 114), (31, 115), (31,
    116), (31, 117), (31, 118), (31, 119), (31, 120), (31, 121), (31, 122), (31, 123), (31,
    124), (31, 125), (31, 126), (31, 127), (31, 128), (31, 129), (31, 130), (31, 131), (31,
    132), (31, 133), (31, 134), (31, 135), (31, 136), (31, 137), (31, 138), (31, 139), (31,
    140), (31, 141), (31, 142)]

/-- The flag-pair coordinate page beginning at representative 3360. -/
def points3360 : Array (ℕ × ℕ) := #[(31, 143), (31, 144), (31, 145), (31, 146), (31, 147), (31,
    148), (31, 149), (31, 150), (31, 151), (31, 152), (31, 153), (31, 154), (31, 155), (31,
    156), (31, 157), (31, 158), (31, 159), (31, 160), (31, 161), (31, 162), (31, 163), (31,
    164), (31, 165), (31, 166), (31, 167), (31, 168), (31, 169), (31, 170), (31, 171), (31,
    172), (31, 173), (31, 174)]

/-- The flag-pair coordinate page beginning at representative 3392. -/
def points3392 : Array (ℕ × ℕ) := #[(31, 175), (31, 176), (31, 177), (31, 178), (31, 179), (31,
    180), (31, 181), (31, 182), (31, 183), (31, 184), (31, 185), (31, 186), (31, 187), (31,
    188), (31, 189), (31, 190), (31, 191), (31, 192), (31, 193), (31, 194), (31, 195), (31,
    196), (31, 197), (31, 198), (31, 199), (31, 200), (31, 201), (31, 202), (31, 203), (31,
    204), (31, 205), (31, 206)]

/-- The flag-pair coordinate page beginning at representative 3424. -/
def points3424 : Array (ℕ × ℕ) := #[(31, 207), (31, 208), (31, 209), (31, 210), (31, 211), (31,
    212), (31, 213), (31, 214), (31, 215), (31, 216), (31, 217), (31, 218), (31, 219), (31,
    220), (31, 221), (31, 222), (31, 223), (31, 224), (31, 225), (31, 226), (31, 227), (31,
    228), (31, 229), (31, 230), (31, 231), (31, 232), (31, 233), (31, 234), (31, 235), (31,
    236), (31, 237), (31, 238)]

/-- The flag-pair coordinate page beginning at representative 3456. -/
def points3456 : Array (ℕ × ℕ) := #[(31, 239), (31, 240), (31, 241), (31, 242), (31, 243), (31,
    244), (31, 245), (31, 246), (31, 247), (31, 248), (31, 249), (31, 250), (31, 251), (31,
    252), (31, 253), (31, 254), (31, 255), (31, 256), (31, 257), (31, 258), (31, 259), (31,
    260), (31, 261), (31, 262), (31, 263), (31, 264), (31, 265), (31, 266), (31, 267), (31,
    268), (31, 269), (31, 270)]

/-- The flag-pair coordinate page beginning at representative 3488. -/
def points3488 : Array (ℕ × ℕ) := #[(31, 271), (31, 272), (31, 273), (31, 274), (31, 275), (31,
    276), (31, 277), (31, 278), (31, 279), (31, 280), (31, 281), (31, 282), (31, 283), (31,
    284), (31, 285), (31, 286), (31, 287), (31, 288), (31, 289), (31, 290), (31, 291), (31,
    292), (31, 293), (31, 294), (31, 295), (31, 296), (31, 297), (31, 298), (31, 299), (31,
    300), (31, 301), (31, 302)]

/-- The flag-pair coordinate page beginning at representative 3520. -/
def points3520 : Array (ℕ × ℕ) := #[(31, 303), (31, 304), (31, 305), (31, 306), (31, 307), (31,
    308), (31, 309), (31, 310), (31, 311), (31, 312), (31, 313), (31, 314), (31, 315), (31,
    316), (31, 317), (31, 318), (31, 319), (31, 320), (31, 321), (31, 322), (31, 323), (31,
    324), (31, 325), (31, 326), (31, 327), (31, 328), (31, 329), (31, 330), (31, 331), (31,
    332), (31, 333), (31, 334)]

/-- The flag-pair coordinate page beginning at representative 3552. -/
def points3552 : Array (ℕ × ℕ) := #[(31, 335), (31, 336), (31, 337), (31, 338), (34, 34), (34,
    35), (34, 36), (34, 37), (34, 38), (34, 40), (34, 41), (34, 42), (34, 44), (34, 45), (34,
    56), (34, 57), (34, 60), (34, 61), (34, 62), (34, 63), (34, 64), (34, 65), (34, 66), (34,
    67), (34, 68), (34, 69), (34, 70), (34, 71), (34, 72), (34, 73), (34, 74), (34, 75)]

/-- The flag-pair coordinate page beginning at representative 3584. -/
def points3584 : Array (ℕ × ℕ) := #[(34, 76), (34, 77), (34, 78), (34, 79), (34, 80), (34, 81),
    (34, 82), (34, 83), (34, 84), (34, 85), (34, 86), (34, 87), (34, 88), (34, 132), (34, 133),
    (34, 135), (34, 136), (34, 138), (34, 139), (34, 141), (34, 142), (34, 144), (34, 145), (34,
    146), (34, 148), (34, 149), (34, 151), (34, 152), (34, 154), (34, 155), (34, 157), (34, 158)
    ]

/-- The flag-pair coordinate page beginning at representative 3616. -/
def points3616 : Array (ℕ × ℕ) := #[(34, 159), (34, 161), (34, 162), (34, 164), (34, 165), (34,
    166), (34, 168), (34, 169), (34, 170), (34, 172), (34, 173), (34, 174), (34, 175), (34,
    178), (34, 179), (34, 180), (34, 181), (34, 184), (34, 185), (34, 186), (34, 187), (34,
    188), (34, 190), (34, 191), (34, 192), (34, 194), (34, 195), (34, 196), (34, 197), (34,
    199), (34, 200), (34, 202)]

/-- The flag-pair coordinate page beginning at representative 3648. -/
def points3648 : Array (ℕ × ℕ) := #[(34, 203), (34, 204), (34, 205), (34, 206), (34, 208), (34,
    209), (34, 210), (34, 212), (34, 213), (34, 214), (34, 215), (34, 216), (34, 217), (34,
    218), (34, 219), (34, 220), (34, 221), (34, 222), (34, 223), (34, 224), (34, 225), (34,
    226), (34, 227), (34, 228), (34, 229), (34, 230), (34, 231), (34, 232), (34, 233), (34,
    234), (34, 235), (34, 236)]

/-- The flag-pair coordinate page beginning at representative 3680. -/
def points3680 : Array (ℕ × ℕ) := #[(34, 237), (34, 238), (34, 239), (34, 240), (34, 241), (34,
    242), (34, 243), (34, 244), (34, 245), (34, 246), (34, 247), (34, 248), (34, 249), (34,
    250), (34, 251), (34, 252), (34, 253), (34, 254), (34, 295), (34, 296), (34, 298), (34,
    299), (34, 301), (34, 302), (34, 304), (34, 305), (34, 306), (34, 308), (34, 309), (34,
    310), (34, 312), (34, 313)]

/-- The flag-pair coordinate page beginning at representative 3712. -/
def points3712 : Array (ℕ × ℕ) := #[(34, 315), (34, 316), (34, 317), (34, 319), (34, 320), (34,
    322), (34, 323), (34, 324), (34, 326), (34, 327), (34, 328), (34, 330), (34, 331), (34,
    332), (34, 334), (34, 335), (34, 336), (34, 338), (35, 35), (35, 36), (35, 37), (35, 38),
    (35, 40), (35, 41), (35, 42), (35, 44), (35, 45), (35, 56), (35, 57), (35, 61), (35, 62),
    (35, 63)]

/-- The flag-pair coordinate page beginning at representative 3744. -/
def points3744 : Array (ℕ × ℕ) := #[(35, 64), (35, 65), (35, 66), (35, 67), (35, 68), (35, 69),
    (35, 70), (35, 71), (35, 72), (35, 73), (35, 74), (35, 75), (35, 76), (35, 77), (35, 78),
    (35, 79), (35, 80), (35, 81), (35, 82), (35, 83), (35, 84), (35, 85), (35, 86), (35, 87),
    (35, 88), (35, 132), (35, 133), (35, 135), (35, 136), (35, 138), (35, 139), (35, 141)]

/-- The flag-pair coordinate page beginning at representative 3776. -/
def points3776 : Array (ℕ × ℕ) := #[(35, 142), (35, 144), (35, 145), (35, 146), (35, 148), (35,
    149), (35, 151), (35, 152), (35, 154), (35, 155), (35, 157), (35, 158), (35, 159), (35,
    161), (35, 162), (35, 164), (35, 165), (35, 166), (35, 168), (35, 169), (35, 170), (35,
    172), (35, 173), (35, 174), (35, 175), (35, 178), (35, 179), (35, 180), (35, 181), (35,
    184), (35, 185), (35, 186)]

/-- The flag-pair coordinate page beginning at representative 3808. -/
def points3808 : Array (ℕ × ℕ) := #[(35, 187), (35, 188), (35, 190), (35, 191), (35, 192), (35,
    194), (35, 195), (35, 196), (35, 197), (35, 199), (35, 200), (35, 202), (35, 203), (35,
    204), (35, 205), (35, 206), (35, 208), (35, 209), (35, 210), (35, 212), (35, 213), (35,
    214), (35, 215), (35, 216), (35, 217), (35, 218), (35, 219), (35, 220), (35, 221), (35,
    222), (35, 223), (35, 224)]

/-- The flag-pair coordinate page beginning at representative 3840. -/
def points3840 : Array (ℕ × ℕ) := #[(35, 225), (35, 226), (35, 227), (35, 228), (35, 229), (35,
    230), (35, 231), (35, 232), (35, 233), (35, 234), (35, 235), (35, 236), (35, 237), (35,
    238), (35, 239), (35, 240), (35, 241), (35, 242), (35, 243), (35, 244), (35, 245), (35,
    246), (35, 247), (35, 248), (35, 249), (35, 250), (35, 251), (35, 252), (35, 253), (35,
    254), (35, 295), (35, 296)]

/-- The flag-pair coordinate page beginning at representative 3872. -/
def points3872 : Array (ℕ × ℕ) := #[(35, 298), (35, 299), (35, 301), (35, 302), (35, 304), (35,
    305), (35, 306), (35, 308), (35, 309), (35, 310), (35, 312), (35, 313), (35, 315), (35,
    316), (35, 317), (35, 319), (35, 320), (35, 322), (35, 323), (35, 324), (35, 326), (35,
    327), (35, 328), (35, 330), (35, 331), (35, 332), (35, 334), (35, 335), (35, 336), (35,
    338), (36, 36), (36, 37)]

/-- The flag-pair coordinate page beginning at representative 3904. -/
def points3904 : Array (ℕ × ℕ) := #[(36, 38), (36, 40), (36, 41), (36, 42), (36, 44), (36, 45),
    (36, 57), (36, 61), (36, 62), (36, 63), (36, 64), (36, 65), (36, 66), (36, 67), (36, 68),
    (36, 69), (36, 70), (36, 71), (36, 72), (36, 73), (36, 74), (36, 75), (36, 76), (36, 77),
    (36, 78), (36, 79), (36, 80), (36, 81), (36, 82), (36, 83), (36, 84), (36, 85)]

/-- The flag-pair coordinate page beginning at representative 3936. -/
def points3936 : Array (ℕ × ℕ) := #[(36, 86), (36, 87), (36, 88), (36, 132), (36, 133), (36,
    135), (36, 136), (36, 138), (36, 139), (36, 141), (36, 142), (36, 144), (36, 145), (36,
    146), (36, 148), (36, 149), (36, 151), (36, 152), (36, 154), (36, 155), (36, 157), (36,
    158), (36, 159), (36, 161), (36, 162), (36, 164), (36, 165), (36, 166), (36, 168), (36,
    169), (36, 170), (36, 172)]

/-- The flag-pair coordinate page beginning at representative 3968. -/
def points3968 : Array (ℕ × ℕ) := #[(36, 173), (36, 174), (36, 175), (36, 178), (36, 179), (36,
    180), (36, 181), (36, 184), (36, 185), (36, 186), (36, 187), (36, 188), (36, 190), (36,
    191), (36, 192), (36, 194), (36, 195), (36, 196), (36, 197), (36, 199), (36, 200), (36,
    202), (36, 203), (36, 204), (36, 205), (36, 206), (36, 208), (36, 209), (36, 210), (36,
    212), (36, 213), (36, 214)]

/-- The flag-pair coordinate page beginning at representative 4000. -/
def points4000 : Array (ℕ × ℕ) := #[(36, 215), (36, 216), (36, 217), (36, 218), (36, 219), (36,
    220), (36, 221), (36, 222), (36, 223), (36, 224), (36, 225), (36, 226), (36, 227), (36,
    228), (36, 229), (36, 230), (36, 231), (36, 232), (36, 233), (36, 234), (36, 235), (36,
    236), (36, 237), (36, 238), (36, 239), (36, 240), (36, 241), (36, 242), (36, 243), (36,
    244), (36, 245), (36, 246)]

/-- The flag-pair coordinate page beginning at representative 4032. -/
def points4032 : Array (ℕ × ℕ) := #[(36, 247), (36, 248), (36, 249), (36, 250), (36, 251), (36,
    252), (36, 253), (36, 254), (36, 295), (36, 296), (36, 298), (36, 299), (36, 301), (36,
    302), (36, 304), (36, 305), (36, 306), (36, 308), (36, 309), (36, 310), (36, 312), (36,
    313), (36, 315), (36, 316), (36, 317), (36, 319), (36, 320), (36, 322), (36, 323), (36,
    324), (36, 326), (36, 327)]

/-- The flag-pair coordinate page beginning at representative 4064. -/
def points4064 : Array (ℕ × ℕ) := #[(36, 328), (36, 330), (36, 331), (36, 332), (36, 334), (36,
    335), (36, 336), (36, 338), (37, 37), (37, 38), (37, 40), (37, 41), (37, 42), (37, 44), (37,
    45), (37, 61), (37, 62), (37, 63), (37, 64), (37, 65), (37, 66), (37, 67), (37, 68), (37,
    69), (37, 70), (37, 71), (37, 72), (37, 73), (37, 74), (37, 75), (37, 76), (37, 77)]

/-- The flag-pair coordinate page beginning at representative 4096. -/
def points4096 : Array (ℕ × ℕ) := #[(37, 78), (37, 79), (37, 80), (37, 81), (37, 82), (37, 83),
    (37, 84), (37, 85), (37, 86), (37, 87), (37, 88), (37, 132), (37, 133), (37, 135), (37,
    136), (37, 138), (37, 139), (37, 141), (37, 142), (37, 144), (37, 145), (37, 146), (37,
    148), (37, 149), (37, 151), (37, 152), (37, 154), (37, 155), (37, 157), (37, 158), (37,
    159), (37, 161)]

/-- The flag-pair coordinate page beginning at representative 4128. -/
def points4128 : Array (ℕ × ℕ) := #[(37, 162), (37, 164), (37, 165), (37, 166), (37, 168), (37,
    169), (37, 170), (37, 172), (37, 173), (37, 174), (37, 175), (37, 178), (37, 179), (37,
    180), (37, 181), (37, 184), (37, 185), (37, 186), (37, 187), (37, 188), (37, 190), (37,
    191), (37, 192), (37, 194), (37, 195), (37, 196), (37, 197), (37, 199), (37, 200), (37,
    202), (37, 203), (37, 204)]

/-- The flag-pair coordinate page beginning at representative 4160. -/
def points4160 : Array (ℕ × ℕ) := #[(37, 205), (37, 206), (37, 208), (37, 209), (37, 210), (37,
    212), (37, 213), (37, 214), (37, 215), (37, 216), (37, 217), (37, 218), (37, 219), (37,
    220), (37, 221), (37, 222), (37, 223), (37, 224), (37, 225), (37, 226), (37, 227), (37,
    228), (37, 229), (37, 230), (37, 231), (37, 232), (37, 233), (37, 234), (37, 235), (37,
    236), (37, 237), (37, 238)]

/-- The flag-pair coordinate page beginning at representative 4192. -/
def points4192 : Array (ℕ × ℕ) := #[(37, 239), (37, 240), (37, 241), (37, 242), (37, 243), (37,
    244), (37, 245), (37, 246), (37, 247), (37, 248), (37, 249), (37, 250), (37, 251), (37,
    252), (37, 253), (37, 254), (37, 295), (37, 296), (37, 298), (37, 299), (37, 301), (37,
    302), (37, 304), (37, 305), (37, 306), (37, 308), (37, 309), (37, 310), (37, 312), (37,
    313), (37, 315), (37, 316)]

/-- The flag-pair coordinate page beginning at representative 4224. -/
def points4224 : Array (ℕ × ℕ) := #[(37, 317), (37, 319), (37, 320), (37, 322), (37, 323), (37,
    324), (37, 326), (37, 327), (37, 328), (37, 330), (37, 331), (37, 332), (37, 334), (37,
    335), (37, 336), (37, 338), (38, 38), (38, 39), (38, 40), (38, 41), (38, 42), (38, 43), (38,
    44), (38, 45), (38, 61), (38, 63), (38, 64), (38, 65), (38, 66), (38, 67), (38, 68), (38,
    69)]

/-- The flag-pair coordinate page beginning at representative 4256. -/
def points4256 : Array (ℕ × ℕ) := #[(38, 70), (38, 71), (38, 72), (38, 73), (38, 74), (38, 75),
    (38, 76), (38, 77), (38, 78), (38, 79), (38, 80), (38, 81), (38, 82), (38, 83), (38, 84),
    (38, 85), (38, 86), (38, 87), (38, 88), (38, 105), (38, 107), (38, 108), (38, 109), (38,
    110), (38, 111), (38, 112), (38, 113), (38, 114), (38, 115), (38, 116), (38, 117), (38, 118)
    ]

/-- The flag-pair coordinate page beginning at representative 4288. -/
def points4288 : Array (ℕ × ℕ) := #[(38, 119), (38, 120), (38, 121), (38, 122), (38, 123), (38,
    124), (38, 125), (38, 126), (38, 127), (38, 128), (38, 129), (38, 130), (38, 131), (38,
    132), (38, 133), (38, 134), (38, 135), (38, 136), (38, 137), (38, 138), (38, 139), (38,
    140), (38, 141), (38, 142), (38, 143), (38, 144), (38, 145), (38, 146), (38, 147), (38,
    148), (38, 149), (38, 150)]

/-- The flag-pair coordinate page beginning at representative 4320. -/
def points4320 : Array (ℕ × ℕ) := #[(38, 151), (38, 152), (38, 153), (38, 154), (38, 155), (38,
    156), (38, 157), (38, 158), (38, 159), (38, 160), (38, 161), (38, 162), (38, 163), (38,
    164), (38, 165), (38, 166), (38, 167), (38, 168), (38, 169), (38, 170), (38, 171), (38,
    172), (38, 173), (38, 174), (38, 175), (38, 176), (38, 177), (38, 178), (38, 179), (38,
    180), (38, 181), (38, 182)]

/-- The flag-pair coordinate page beginning at representative 4352. -/
def points4352 : Array (ℕ × ℕ) := #[(38, 183), (38, 184), (38, 185), (38, 186), (38, 187), (38,
    188), (38, 189), (38, 190), (38, 191), (38, 192), (38, 193), (38, 194), (38, 195), (38,
    196), (38, 197), (38, 198), (38, 199), (38, 200), (38, 201), (38, 202), (38, 203), (38,
    204), (38, 205), (38, 206), (38, 207), (38, 208), (38, 209), (38, 210), (38, 211), (38,
    212), (38, 213), (38, 214)]

/-- The flag-pair coordinate page beginning at representative 4384. -/
def points4384 : Array (ℕ × ℕ) := #[(38, 215), (38, 216), (38, 217), (38, 218), (38, 219), (38,
    220), (38, 221), (38, 222), (38, 223), (38, 224), (38, 225), (38, 226), (38, 227), (38,
    228), (38, 229), (38, 230), (38, 231), (38, 232), (38, 233), (38, 234), (38, 235), (38,
    236), (38, 237), (38, 238), (38, 239), (38, 240), (38, 241), (38, 242), (38, 243), (38,
    244), (38, 245), (38, 246)]

/-- The flag-pair coordinate page beginning at representative 4416. -/
def points4416 : Array (ℕ × ℕ) := #[(38, 247), (38, 248), (38, 249), (38, 250), (38, 251), (38,
    252), (38, 253), (38, 254), (38, 255), (38, 256), (38, 257), (38, 258), (38, 259), (38,
    260), (38, 261), (38, 262), (38, 263), (38, 264), (38, 265), (38, 266), (38, 267), (38,
    268), (38, 269), (38, 270), (38, 271), (38, 272), (38, 273), (38, 274), (38, 275), (38,
    276), (38, 277), (38, 278)]

/-- The flag-pair coordinate page beginning at representative 4448. -/
def points4448 : Array (ℕ × ℕ) := #[(38, 279), (38, 280), (38, 281), (38, 282), (38, 283), (38,
    284), (38, 285), (38, 286), (38, 287), (38, 288), (38, 289), (38, 290), (38, 291), (38,
    292), (38, 293), (38, 294), (38, 295), (38, 296), (38, 297), (38, 298), (38, 299), (38,
    300), (38, 301), (38, 302), (38, 303), (38, 304), (38, 305), (38, 306), (38, 307), (38,
    308), (38, 309), (38, 310)]

/-- The flag-pair coordinate page beginning at representative 4480. -/
def points4480 : Array (ℕ × ℕ) := #[(38, 311), (38, 312), (38, 313), (38, 314), (38, 315), (38,
    316), (38, 317), (38, 318), (38, 319), (38, 320), (38, 321), (38, 322), (38, 323), (38,
    324), (38, 325), (38, 326), (38, 327), (38, 328), (38, 329), (38, 330), (38, 331), (38,
    332), (38, 333), (38, 334), (38, 335), (38, 336), (38, 337), (38, 338), (40, 40), (40, 41),
    (40, 42), (40, 44)]

/-- The flag-pair coordinate page beginning at representative 4512. -/
def points4512 : Array (ℕ × ℕ) := #[(40, 45), (40, 64), (40, 65), (40, 66), (40, 67), (40, 68),
    (40, 69), (40, 70), (40, 71), (40, 72), (40, 73), (40, 74), (40, 75), (40, 76), (40, 77),
    (40, 78), (40, 79), (40, 80), (40, 81), (40, 82), (40, 83), (40, 84), (40, 85), (40, 86),
    (40, 87), (40, 88), (40, 132), (40, 133), (40, 135), (40, 136), (40, 138), (40, 139)]

/-- The flag-pair coordinate page beginning at representative 4544. -/
def points4544 : Array (ℕ × ℕ) := #[(40, 141), (40, 142), (40, 144), (40, 145), (40, 146), (40,
    148), (40, 149), (40, 151), (40, 152), (40, 154), (40, 155), (40, 157), (40, 158), (40,
    159), (40, 161), (40, 162), (40, 164), (40, 165), (40, 166), (40, 168), (40, 169), (40,
    170), (40, 172), (40, 173), (40, 174), (40, 175), (40, 178), (40, 179), (40, 180), (40,
    181), (40, 184), (40, 185)]

/-- The flag-pair coordinate page beginning at representative 4576. -/
def points4576 : Array (ℕ × ℕ) := #[(40, 186), (40, 187), (40, 188), (40, 190), (40, 191), (40,
    192), (40, 194), (40, 195), (40, 196), (40, 197), (40, 199), (40, 200), (40, 202), (40,
    203), (40, 204), (40, 205), (40, 206), (40, 208), (40, 209), (40, 210), (40, 212), (40,
    213), (40, 214), (40, 215), (40, 216), (40, 217), (40, 218), (40, 219), (40, 220), (40,
    221), (40, 222), (40, 223)]

/-- The flag-pair coordinate page beginning at representative 4608. -/
def points4608 : Array (ℕ × ℕ) := #[(40, 224), (40, 225), (40, 226), (40, 227), (40, 228), (40,
    229), (40, 230), (40, 231), (40, 232), (40, 233), (40, 234), (40, 235), (40, 236), (40,
    237), (40, 238), (40, 239), (40, 240), (40, 241), (40, 242), (40, 243), (40, 244), (40,
    245), (40, 246), (40, 247), (40, 248), (40, 249), (40, 250), (40, 251), (40, 252), (40,
    253), (40, 254), (40, 295)]

/-- The flag-pair coordinate page beginning at representative 4640. -/
def points4640 : Array (ℕ × ℕ) := #[(40, 296), (40, 298), (40, 299), (40, 301), (40, 302), (40,
    304), (40, 305), (40, 306), (40, 308), (40, 309), (40, 310), (40, 312), (40, 313), (40,
    315), (40, 316), (40, 317), (40, 319), (40, 320), (40, 322), (40, 323), (40, 324), (40,
    326), (40, 327), (40, 328), (40, 330), (40, 331), (40, 332), (40, 334), (40, 335), (40,
    336), (40, 338), (41, 41)]

/-- The flag-pair coordinate page beginning at representative 4672. -/
def points4672 : Array (ℕ × ℕ) := #[(41, 42), (41, 44), (41, 45), (41, 65), (41, 66), (41, 67),
    (41, 68), (41, 69), (41, 70), (41, 71), (41, 72), (41, 73), (41, 74), (41, 75), (41, 76),
    (41, 77), (41, 78), (41, 79), (41, 80), (41, 81), (41, 82), (41, 83), (41, 84), (41, 85),
    (41, 86), (41, 87), (41, 88), (41, 132), (41, 133), (41, 135), (41, 136), (41, 138)]

/-- The flag-pair coordinate page beginning at representative 4704. -/
def points4704 : Array (ℕ × ℕ) := #[(41, 139), (41, 141), (41, 142), (41, 144), (41, 145), (41,
    146), (41, 148), (41, 149), (41, 151), (41, 152), (41, 154), (41, 155), (41, 157), (41,
    158), (41, 159), (41, 161), (41, 162), (41, 164), (41, 165), (41, 166), (41, 168), (41,
    169), (41, 170), (41, 172), (41, 173), (41, 174), (41, 175), (41, 178), (41, 179), (41,
    180), (41, 181), (41, 184)]

/-- The flag-pair coordinate page beginning at representative 4736. -/
def points4736 : Array (ℕ × ℕ) := #[(41, 185), (41, 186), (41, 187), (41, 188), (41, 190), (41,
    191), (41, 192), (41, 194), (41, 195), (41, 196), (41, 197), (41, 199), (41, 200), (41,
    202), (41, 203), (41, 204), (41, 205), (41, 206), (41, 208), (41, 209), (41, 210), (41,
    212), (41, 213), (41, 214), (41, 215), (41, 216), (41, 217), (41, 218), (41, 219), (41,
    220), (41, 221), (41, 222)]

/-- The flag-pair coordinate page beginning at representative 4768. -/
def points4768 : Array (ℕ × ℕ) := #[(41, 223), (41, 224), (41, 225), (41, 226), (41, 227), (41,
    228), (41, 229), (41, 230), (41, 231), (41, 232), (41, 233), (41, 234), (41, 235), (41,
    236), (41, 237), (41, 238), (41, 239), (41, 240), (41, 241), (41, 242), (41, 243), (41,
    244), (41, 245), (41, 246), (41, 247), (41, 248), (41, 249), (41, 250), (41, 251), (41,
    252), (41, 253), (41, 254)]

/-- The flag-pair coordinate page beginning at representative 4800. -/
def points4800 : Array (ℕ × ℕ) := #[(41, 295), (41, 296), (41, 298), (41, 299), (41, 301), (41,
    302), (41, 304), (41, 305), (41, 306), (41, 308), (41, 309), (41, 310), (41, 312), (41,
    313), (41, 315), (41, 316), (41, 317), (41, 319), (41, 320), (41, 322), (41, 323), (41,
    324), (41, 326), (41, 327), (41, 328), (41, 330), (41, 331), (41, 332), (41, 334), (41,
    335), (41, 336), (41, 338)]

/-- The flag-pair coordinate page beginning at representative 4832. -/
def points4832 : Array (ℕ × ℕ) := #[(42, 42), (42, 43), (42, 44), (42, 45), (42, 66), (42, 67),
    (42, 68), (42, 69), (42, 70), (42, 71), (42, 72), (42, 73), (42, 74), (42, 75), (42, 76),
    (42, 77), (42, 78), (42, 79), (42, 80), (42, 81), (42, 82), (42, 83), (42, 84), (42, 85),
    (42, 86), (42, 87), (42, 88), (42, 109), (42, 111), (42, 112), (42, 113), (42, 114)]

/-- The flag-pair coordinate page beginning at representative 4864. -/
def points4864 : Array (ℕ × ℕ) := #[(42, 115), (42, 116), (42, 117), (42, 118), (42, 119), (42,
    120), (42, 121), (42, 122), (42, 123), (42, 124), (42, 125), (42, 126), (42, 127), (42,
    128), (42, 129), (42, 130), (42, 131), (42, 132), (42, 133), (42, 134), (42, 135), (42,
    136), (42, 137), (42, 138), (42, 139), (42, 140), (42, 141), (42, 142), (42, 143), (42,
    144), (42, 145), (42, 146)]

/-- The flag-pair coordinate page beginning at representative 4896. -/
def points4896 : Array (ℕ × ℕ) := #[(42, 147), (42, 148), (42, 149), (42, 150), (42, 151), (42,
    152), (42, 153), (42, 154), (42, 155), (42, 156), (42, 157), (42, 158), (42, 159), (42,
    160), (42, 161), (42, 162), (42, 163), (42, 164), (42, 165), (42, 166), (42, 167), (42,
    168), (42, 169), (42, 170), (42, 171), (42, 172), (42, 173), (42, 174), (42, 175), (42,
    176), (42, 177), (42, 178)]

/-- The flag-pair coordinate page beginning at representative 4928. -/
def points4928 : Array (ℕ × ℕ) := #[(42, 179), (42, 180), (42, 181), (42, 182), (42, 183), (42,
    184), (42, 185), (42, 186), (42, 187), (42, 188), (42, 189), (42, 190), (42, 191), (42,
    192), (42, 193), (42, 194), (42, 195), (42, 196), (42, 197), (42, 198), (42, 199), (42,
    200), (42, 201), (42, 202), (42, 203), (42, 204), (42, 205), (42, 206), (42, 207), (42,
    208), (42, 209), (42, 210)]

/-- The flag-pair coordinate page beginning at representative 4960. -/
def points4960 : Array (ℕ × ℕ) := #[(42, 211), (42, 212), (42, 213), (42, 214), (42, 215), (42,
    216), (42, 217), (42, 218), (42, 219), (42, 220), (42, 221), (42, 222), (42, 223), (42,
    224), (42, 225), (42, 226), (42, 227), (42, 228), (42, 229), (42, 230), (42, 231), (42,
    232), (42, 233), (42, 234), (42, 235), (42, 236), (42, 237), (42, 238), (42, 239), (42,
    240), (42, 241), (42, 242)]

/-- The flag-pair coordinate page beginning at representative 4992. -/
def points4992 : Array (ℕ × ℕ) := #[(42, 243), (42, 244), (42, 245), (42, 246), (42, 247), (42,
    248), (42, 249), (42, 250), (42, 251), (42, 252), (42, 253), (42, 254), (42, 255), (42,
    256), (42, 257), (42, 258), (42, 259), (42, 260), (42, 261), (42, 262), (42, 263), (42,
    264), (42, 265), (42, 266), (42, 267), (42, 268), (42, 269), (42, 270), (42, 271), (42,
    272), (42, 273), (42, 274)]

/-- The flag-pair coordinate page beginning at representative 5024. -/
def points5024 : Array (ℕ × ℕ) := #[(42, 275), (42, 276), (42, 277), (42, 278), (42, 279), (42,
    280), (42, 281), (42, 282), (42, 283), (42, 284), (42, 285), (42, 286), (42, 287), (42,
    288), (42, 289), (42, 290), (42, 291), (42, 292), (42, 293), (42, 294), (42, 295), (42,
    296), (42, 297), (42, 298), (42, 299), (42, 300), (42, 301), (42, 302), (42, 303), (42,
    304), (42, 305), (42, 306)]

/-- The flag-pair coordinate page beginning at representative 5056. -/
def points5056 : Array (ℕ × ℕ) := #[(42, 307), (42, 308), (42, 309), (42, 310), (42, 311), (42,
    312), (42, 313), (42, 314), (42, 315), (42, 316), (42, 317), (42, 318), (42, 319), (42,
    320), (42, 321), (42, 322), (42, 323), (42, 324), (42, 325), (42, 326), (42, 327), (42,
    328), (42, 329), (42, 330), (42, 331), (42, 332), (42, 333), (42, 334), (42, 335), (42,
    336), (42, 337), (42, 338)]

/-- The flag-pair coordinate page beginning at representative 5088. -/
def points5088 : Array (ℕ × ℕ) := #[(44, 44), (44, 45), (44, 67), (44, 69), (44, 70), (44, 71),
    (44, 72), (44, 73), (44, 74), (44, 75), (44, 76), (44, 77), (44, 78), (44, 79), (44, 80),
    (44, 81), (44, 82), (44, 83), (44, 84), (44, 85), (44, 86), (44, 87), (44, 88), (44, 132),
    (44, 133), (44, 135), (44, 136), (44, 138), (44, 139), (44, 141), (44, 142), (44, 144)]

/-- The flag-pair coordinate page beginning at representative 5120. -/
def points5120 : Array (ℕ × ℕ) := #[(44, 145), (44, 146), (44, 148), (44, 149), (44, 151), (44,
    152), (44, 154), (44, 155), (44, 157), (44, 158), (44, 159), (44, 161), (44, 162), (44,
    164), (44, 165), (44, 166), (44, 168), (44, 169), (44, 170), (44, 172), (44, 173), (44,
    174), (44, 175), (44, 178), (44, 179), (44, 180), (44, 181), (44, 184), (44, 185), (44,
    186), (44, 187), (44, 188)]

/-- The flag-pair coordinate page beginning at representative 5152. -/
def points5152 : Array (ℕ × ℕ) := #[(44, 190), (44, 191), (44, 192), (44, 194), (44, 195), (44,
    196), (44, 197), (44, 199), (44, 200), (44, 202), (44, 203), (44, 204), (44, 205), (44,
    206), (44, 208), (44, 209), (44, 210), (44, 212), (44, 213), (44, 214), (44, 215), (44,
    216), (44, 217), (44, 218), (44, 219), (44, 220), (44, 221), (44, 222), (44, 223), (44,
    224), (44, 225), (44, 226)]

/-- The flag-pair coordinate page beginning at representative 5184. -/
def points5184 : Array (ℕ × ℕ) := #[(44, 227), (44, 228), (44, 229), (44, 230), (44, 231), (44,
    232), (44, 233), (44, 234), (44, 235), (44, 236), (44, 237), (44, 238), (44, 239), (44,
    240), (44, 241), (44, 242), (44, 243), (44, 244), (44, 245), (44, 246), (44, 247), (44,
    248), (44, 249), (44, 250), (44, 251), (44, 252), (44, 253), (44, 254), (44, 295), (44,
    296), (44, 298), (44, 299)]

/-- The flag-pair coordinate page beginning at representative 5216. -/
def points5216 : Array (ℕ × ℕ) := #[(44, 301), (44, 302), (44, 304), (44, 305), (44, 306), (44,
    308), (44, 309), (44, 310), (44, 312), (44, 313), (44, 315), (44, 316), (44, 317), (44,
    319), (44, 320), (44, 322), (44, 323), (44, 324), (44, 326), (44, 327), (44, 328), (44,
    330), (44, 331), (44, 332), (44, 334), (44, 335), (44, 336), (44, 338), (45, 45), (45, 67),
    (45, 70), (45, 71)]

/-- The flag-pair coordinate page beginning at representative 5248. -/
def points5248 : Array (ℕ × ℕ) := #[(45, 72), (45, 73), (45, 74), (45, 75), (45, 76), (45, 77),
    (45, 78), (45, 79), (45, 80), (45, 81), (45, 82), (45, 83), (45, 84), (45, 85), (45, 86),
    (45, 87), (45, 88), (45, 132), (45, 133), (45, 135), (45, 136), (45, 138), (45, 139), (45,
    141), (45, 142), (45, 144), (45, 145), (45, 146), (45, 148), (45, 149), (45, 151), (45, 152)
    ]

/-- The flag-pair coordinate page beginning at representative 5280. -/
def points5280 : Array (ℕ × ℕ) := #[(45, 154), (45, 155), (45, 157), (45, 158), (45, 159), (45,
    161), (45, 162), (45, 164), (45, 165), (45, 166), (45, 168), (45, 169), (45, 170), (45,
    172), (45, 173), (45, 174), (45, 175), (45, 178), (45, 179), (45, 180), (45, 181), (45,
    184), (45, 185), (45, 186), (45, 187), (45, 188), (45, 190), (45, 191), (45, 192), (45,
    194), (45, 195), (45, 196)]

/-- The flag-pair coordinate page beginning at representative 5312. -/
def points5312 : Array (ℕ × ℕ) := #[(45, 197), (45, 199), (45, 200), (45, 202), (45, 203), (45,
    204), (45, 205), (45, 206), (45, 208), (45, 209), (45, 210), (45, 212), (45, 213), (45,
    214), (45, 215), (45, 216), (45, 217), (45, 218), (45, 219), (45, 220), (45, 221), (45,
    222), (45, 223), (45, 224), (45, 225), (45, 226), (45, 227), (45, 228), (45, 229), (45,
    230), (45, 231), (45, 232)]

/-- The flag-pair coordinate page beginning at representative 5344. -/
def points5344 : Array (ℕ × ℕ) := #[(45, 233), (45, 234), (45, 235), (45, 236), (45, 237), (45,
    238), (45, 239), (45, 240), (45, 241), (45, 242), (45, 243), (45, 244), (45, 245), (45,
    246), (45, 247), (45, 248), (45, 249), (45, 250), (45, 251), (45, 252), (45, 253), (45,
    254), (45, 295), (45, 296), (45, 298), (45, 299), (45, 301), (45, 302), (45, 304), (45,
    305), (45, 306), (45, 308)]

/-- The flag-pair coordinate page beginning at representative 5376. -/
def points5376 : Array (ℕ × ℕ) := #[(45, 309), (45, 310), (45, 312), (45, 313), (45, 315), (45,
    316), (45, 317), (45, 319), (45, 320), (45, 322), (45, 323), (45, 324), (45, 326), (45,
    327), (45, 328), (45, 330), (45, 331), (45, 332), (45, 334), (45, 335), (45, 336), (45,
    338), (70, 70), (70, 71), (70, 72), (70, 73), (70, 74), (70, 75), (70, 76), (70, 77), (70,
    78), (70, 79)]

/-- The flag-pair coordinate page beginning at representative 5408. -/
def points5408 : Array (ℕ × ℕ) := #[(70, 80), (70, 81), (70, 82), (70, 83), (70, 84), (70, 85),
    (70, 86), (70, 87), (70, 88), (70, 113), (70, 114), (70, 115), (70, 116), (70, 117), (70,
    118), (70, 119), (70, 120), (70, 121), (70, 122), (70, 123), (70, 124), (70, 125), (70,
    126), (70, 127), (70, 128), (70, 129), (70, 130), (70, 131), (70, 132), (70, 134), (70,
    135), (70, 136)]

/-- The flag-pair coordinate page beginning at representative 5440. -/
def points5440 : Array (ℕ × ℕ) := #[(70, 137), (70, 138), (70, 139), (70, 140), (70, 141), (70,
    142), (70, 143), (70, 144), (70, 145), (70, 146), (70, 147), (70, 148), (70, 149), (70,
    150), (70, 151), (70, 152), (70, 153), (70, 154), (70, 155), (70, 156), (70, 157), (70,
    158), (70, 159), (70, 160), (70, 161), (70, 162), (70, 163), (70, 164), (70, 165), (70,
    166), (70, 167), (70, 168)]

/-- The flag-pair coordinate page beginning at representative 5472. -/
def points5472 : Array (ℕ × ℕ) := #[(70, 169), (70, 170), (70, 171), (70, 172), (70, 173), (70,
    174), (70, 175), (70, 176), (70, 177), (70, 178), (70, 179), (70, 180), (70, 181), (70,
    182), (70, 183), (70, 184), (70, 185), (70, 186), (70, 187), (70, 188), (70, 189), (70,
    190), (70, 191), (70, 192), (70, 193), (70, 194), (70, 195), (70, 196), (70, 197), (70,
    198), (70, 199), (70, 200)]

/-- The flag-pair coordinate page beginning at representative 5504. -/
def points5504 : Array (ℕ × ℕ) := #[(70, 201), (70, 202), (70, 203), (70, 204), (70, 205), (70,
    206), (70, 207), (70, 208), (70, 209), (70, 210), (70, 211), (70, 212), (70, 213), (70,
    214), (70, 215), (70, 216), (70, 217), (70, 218), (70, 219), (70, 220), (70, 221), (70,
    222), (70, 223), (70, 224), (70, 225), (70, 226), (70, 227), (70, 228), (70, 229), (70,
    230), (70, 231), (70, 232)]

/-- The flag-pair coordinate page beginning at representative 5536. -/
def points5536 : Array (ℕ × ℕ) := #[(70, 233), (70, 234), (70, 235), (70, 236), (70, 237), (70,
    238), (70, 239), (70, 240), (70, 241), (70, 242), (70, 243), (70, 244), (70, 245), (70,
    246), (70, 247), (70, 248), (70, 249), (70, 250), (70, 251), (70, 252), (70, 253), (70,
    254), (70, 255), (70, 256), (70, 257), (70, 258), (70, 259), (70, 260), (70, 261), (70,
    262), (70, 263), (70, 264)]

/-- The flag-pair coordinate page beginning at representative 5568. -/
def points5568 : Array (ℕ × ℕ) := #[(70, 265), (70, 266), (70, 267), (70, 268), (70, 269), (70,
    270), (70, 271), (70, 272), (70, 273), (70, 274), (70, 275), (70, 276), (70, 277), (70,
    278), (70, 279), (70, 280), (70, 281), (70, 282), (70, 283), (70, 284), (70, 285), (70,
    286), (70, 287), (70, 288), (70, 289), (70, 290), (70, 291), (70, 292), (70, 293), (70,
    294), (70, 295), (70, 296)]

/-- The flag-pair coordinate page beginning at representative 5600. -/
def points5600 : Array (ℕ × ℕ) := #[(70, 297), (70, 298), (70, 299), (70, 300), (70, 301), (70,
    302), (70, 303), (70, 304), (70, 305), (70, 306), (70, 307), (70, 308), (70, 309), (70,
    310), (70, 311), (70, 312), (70, 313), (70, 314), (70, 315), (70, 316), (70, 317), (70,
    318), (70, 319), (70, 320), (70, 321), (70, 322), (70, 323), (70, 324), (70, 325), (70,
    326), (70, 327), (70, 328)]

/-- The flag-pair coordinate page beginning at representative 5632. -/
def points5632 : Array (ℕ × ℕ) := #[(70, 329), (70, 330), (70, 331), (70, 332), (70, 333), (70,
    334), (70, 335), (70, 336), (70, 337), (70, 338), (72, 72), (72, 73), (72, 74), (72, 75),
    (72, 76), (72, 79), (72, 81), (72, 82), (72, 83), (72, 84), (72, 85), (72, 86), (72, 114),
    (72, 116), (72, 117), (72, 118), (72, 119), (72, 120), (72, 121), (72, 122), (72, 123), (72,
    124)]

/-- The flag-pair coordinate page beginning at representative 5664. -/
def points5664 : Array (ℕ × ℕ) := #[(72, 125), (72, 126), (72, 127), (72, 128), (72, 129), (72,
    130), (72, 131), (72, 151), (72, 153), (72, 154), (72, 155), (72, 156), (72, 157), (72,
    160), (72, 161), (72, 163), (72, 164), (72, 165), (72, 166), (72, 167), (72, 168), (72,
    171), (72, 172), (72, 173), (72, 176), (72, 177), (72, 178), (72, 179), (72, 180), (72,
    181), (72, 182), (72, 183)]

/-- The flag-pair coordinate page beginning at representative 5696. -/
def points5696 : Array (ℕ × ℕ) := #[(72, 186), (72, 187), (72, 189), (72, 190), (72, 191), (72,
    192), (72, 193), (72, 195), (72, 196), (72, 197), (72, 198), (72, 199), (72, 200), (72,
    201), (72, 202), (72, 203), (72, 204), (72, 205), (72, 206), (72, 207), (72, 208), (72,
    209), (72, 210), (72, 211), (72, 212), (72, 213), (72, 214), (72, 234), (72, 236), (72,
    237), (72, 238), (72, 239)]

/-- The flag-pair coordinate page beginning at representative 5728. -/
def points5728 : Array (ℕ × ℕ) := #[(72, 240), (72, 243), (72, 244), (72, 246), (72, 247), (72,
    248), (72, 249), (72, 250), (72, 251), (72, 254), (72, 255), (72, 257), (72, 258), (72,
    259), (72, 260), (72, 262), (72, 263), (72, 264), (72, 266), (72, 267), (72, 268), (72,
    269), (72, 270), (72, 272), (72, 273), (72, 274), (72, 275), (72, 276), (72, 277), (72,
    278), (72, 279), (72, 280)]

/-- The flag-pair coordinate page beginning at representative 5760. -/
def points5760 : Array (ℕ × ℕ) := #[(72, 281), (72, 282), (72, 283), (72, 284), (72, 285), (72,
    286), (72, 287), (72, 288), (72, 289), (72, 290), (72, 291), (72, 292), (72, 293), (72,
    294), (72, 316), (72, 318), (72, 319), (72, 320), (72, 321), (72, 322), (72, 325), (72,
    326), (72, 327), (72, 329), (72, 330), (72, 331), (72, 332), (72, 333), (72, 334), (72,
    337), (72, 338), (73, 73)]

/-- The flag-pair coordinate page beginning at representative 5792. -/
def points5792 : Array (ℕ × ℕ) := #[(73, 74), (73, 75), (73, 76), (73, 79), (73, 81), (73, 82),
    (73, 83), (73, 84), (73, 85), (73, 86), (73, 116), (73, 117), (73, 118), (73, 119), (73,
    120), (73, 121), (73, 122), (73, 123), (73, 124), (73, 125), (73, 126), (73, 127), (73,
    128), (73, 129), (73, 130), (73, 131), (73, 151), (73, 153), (73, 154), (73, 155), (73,
    156), (73, 157)]

/-- The flag-pair coordinate page beginning at representative 5824. -/
def points5824 : Array (ℕ × ℕ) := #[(73, 160), (73, 161), (73, 163), (73, 164), (73, 165), (73,
    166), (73, 167), (73, 168), (73, 171), (73, 172), (73, 173), (73, 176), (73, 177), (73,
    178), (73, 179), (73, 180), (73, 181), (73, 182), (73, 183), (73, 186), (73, 187), (73,
    189), (73, 190), (73, 191), (73, 192), (73, 193), (73, 195), (73, 196), (73, 197), (73,
    198), (73, 199), (73, 200)]

/-- The flag-pair coordinate page beginning at representative 5856. -/
def points5856 : Array (ℕ × ℕ) := #[(73, 201), (73, 202), (73, 203), (73, 204), (73, 205), (73,
    206), (73, 207), (73, 208), (73, 209), (73, 210), (73, 211), (73, 212), (73, 213), (73,
    214), (73, 234), (73, 236), (73, 237), (73, 238), (73, 239), (73, 240), (73, 243), (73,
    244), (73, 246), (73, 247), (73, 248), (73, 249), (73, 250), (73, 251), (73, 254), (73,
    255), (73, 257), (73, 258)]

/-- The flag-pair coordinate page beginning at representative 5888. -/
def points5888 : Array (ℕ × ℕ) := #[(73, 259), (73, 260), (73, 262), (73, 263), (73, 264), (73,
    266), (73, 267), (73, 268), (73, 269), (73, 270), (73, 272), (73, 273), (73, 274), (73,
    275), (73, 276), (73, 277), (73, 278), (73, 279), (73, 280), (73, 281), (73, 282), (73,
    283), (73, 284), (73, 285), (73, 286), (73, 287), (73, 288), (73, 289), (73, 290), (73,
    291), (73, 292), (73, 293)]

/-- The flag-pair coordinate page beginning at representative 5920. -/
def points5920 : Array (ℕ × ℕ) := #[(73, 294), (73, 316), (73, 318), (73, 319), (73, 320), (73,
    321), (73, 322), (73, 325), (73, 326), (73, 327), (73, 329), (73, 330), (73, 331), (73,
    332), (73, 333), (73, 334), (73, 337), (73, 338), (74, 74), (74, 75), (74, 76), (74, 79),
    (74, 81), (74, 82), (74, 83), (74, 84), (74, 85), (74, 86), (74, 117), (74, 118), (74, 119),
    (74, 120)]

/-- The flag-pair coordinate page beginning at representative 5952. -/
def points5952 : Array (ℕ × ℕ) := #[(74, 121), (74, 122), (74, 123), (74, 124), (74, 125), (74,
    126), (74, 127), (74, 128), (74, 129), (74, 130), (74, 131), (74, 151), (74, 153), (74,
    154), (74, 155), (74, 156), (74, 157), (74, 160), (74, 161), (74, 163), (74, 164), (74,
    165), (74, 166), (74, 167), (74, 168), (74, 171), (74, 172), (74, 173), (74, 176), (74,
    177), (74, 178), (74, 179)]

/-- The flag-pair coordinate page beginning at representative 5984. -/
def points5984 : Array (ℕ × ℕ) := #[(74, 180), (74, 181), (74, 182), (74, 183), (74, 186), (74,
    187), (74, 189), (74, 190), (74, 191), (74, 192), (74, 193), (74, 195), (74, 196), (74,
    197), (74, 198), (74, 199), (74, 200), (74, 201), (74, 202), (74, 203), (74, 204), (74,
    205), (74, 206), (74, 207), (74, 208), (74, 209), (74, 210), (74, 211), (74, 212), (74,
    213), (74, 214), (74, 234)]

/-- The flag-pair coordinate page beginning at representative 6016. -/
def points6016 : Array (ℕ × ℕ) := #[(74, 236), (74, 237), (74, 238), (74, 239), (74, 240), (74,
    243), (74, 244), (74, 246), (74, 247), (74, 248), (74, 249), (74, 250), (74, 251), (74,
    254), (74, 255), (74, 257), (74, 258), (74, 259), (74, 260), (74, 262), (74, 263), (74,
    264), (74, 266), (74, 267), (74, 268), (74, 269), (74, 270), (74, 272), (74, 273), (74,
    274), (74, 275), (74, 276)]

/-- The flag-pair coordinate page beginning at representative 6048. -/
def points6048 : Array (ℕ × ℕ) := #[(74, 277), (74, 278), (74, 279), (74, 280), (74, 281), (74,
    282), (74, 283), (74, 284), (74, 285), (74, 286), (74, 287), (74, 288), (74, 289), (74,
    290), (74, 291), (74, 292), (74, 293), (74, 294), (74, 316), (74, 318), (74, 319), (74,
    320), (74, 321), (74, 322), (74, 325), (74, 326), (74, 327), (74, 329), (74, 330), (74,
    331), (74, 332), (74, 333)]

/-- The flag-pair coordinate page beginning at representative 6080. -/
def points6080 : Array (ℕ × ℕ) := #[(74, 334), (74, 337), (74, 338), (75, 75), (75, 76), (75,
    77), (75, 78), (75, 79), (75, 80), (75, 81), (75, 82), (75, 83), (75, 84), (75, 85), (75,
    86), (75, 87), (75, 88), (75, 117), (75, 119), (75, 120), (75, 121), (75, 122), (75, 123),
    (75, 124), (75, 125), (75, 126), (75, 127), (75, 128), (75, 129), (75, 130), (75, 131), (75,
    137)]

/-- The flag-pair coordinate page beginning at representative 6112. -/
def points6112 : Array (ℕ × ℕ) := #[(75, 139), (75, 140), (75, 141), (75, 142), (75, 143), (75,
    144), (75, 145), (75, 146), (75, 147), (75, 148), (75, 149), (75, 150), (75, 151), (75,
    152), (75, 153), (75, 154), (75, 155), (75, 156), (75, 157), (75, 158), (75, 159), (75,
    160), (75, 161), (75, 162), (75, 163), (75, 164), (75, 165), (75, 166), (75, 167), (75,
    168), (75, 169), (75, 170)]

/-- The flag-pair coordinate page beginning at representative 6144. -/
def points6144 : Array (ℕ × ℕ) := #[(75, 171), (75, 172), (75, 173), (75, 174), (75, 175), (75,
    176), (75, 177), (75, 178), (75, 179), (75, 180), (75, 181), (75, 182), (75, 183), (75,
    184), (75, 185), (75, 186), (75, 187), (75, 188), (75, 189), (75, 190), (75, 191), (75,
    192), (75, 193), (75, 194), (75, 195), (75, 196), (75, 197), (75, 198), (75, 199), (75,
    200), (75, 201), (75, 202)]

/-- The flag-pair coordinate page beginning at representative 6176. -/
def points6176 : Array (ℕ × ℕ) := #[(75, 203), (75, 204), (75, 205), (75, 206), (75, 207), (75,
    208), (75, 209), (75, 210), (75, 211), (75, 212), (75, 213), (75, 214), (75, 215), (75,
    216), (75, 217), (75, 218), (75, 219), (75, 220), (75, 221), (75, 222), (75, 223), (75,
    224), (75, 225), (75, 226), (75, 227), (75, 228), (75, 229), (75, 230), (75, 231), (75,
    232), (75, 233), (75, 234)]

/-- The flag-pair coordinate page beginning at representative 6208. -/
def points6208 : Array (ℕ × ℕ) := #[(75, 235), (75, 236), (75, 237), (75, 238), (75, 239), (75,
    240), (75, 241), (75, 242), (75, 243), (75, 244), (75, 245), (75, 246), (75, 247), (75,
    248), (75, 249), (75, 250), (75, 251), (75, 252), (75, 253), (75, 254), (75, 255), (75,
    256), (75, 257), (75, 258), (75, 259), (75, 260), (75, 261), (75, 262), (75, 263), (75,
    264), (75, 265), (75, 266)]

/-- The flag-pair coordinate page beginning at representative 6240. -/
def points6240 : Array (ℕ × ℕ) := #[(75, 267), (75, 268), (75, 269), (75, 270), (75, 271), (75,
    272), (75, 273), (75, 274), (75, 275), (75, 276), (75, 277), (75, 278), (75, 279), (75,
    280), (75, 281), (75, 282), (75, 283), (75, 284), (75, 285), (75, 286), (75, 287), (75,
    288), (75, 289), (75, 290), (75, 291), (75, 292), (75, 293), (75, 294), (75, 295), (75,
    296), (75, 297), (75, 298)]

/-- The flag-pair coordinate page beginning at representative 6272. -/
def points6272 : Array (ℕ × ℕ) := #[(75, 299), (75, 300), (75, 301), (75, 302), (75, 303), (75,
    304), (75, 305), (75, 306), (75, 307), (75, 308), (75, 309), (75, 310), (75, 311), (75,
    312), (75, 313), (75, 314), (75, 315), (75, 316), (75, 317), (75, 318), (75, 319), (75,
    320), (75, 321), (75, 322), (75, 323), (75, 324), (75, 325), (75, 326), (75, 327), (75,
    328), (75, 329), (75, 330)]

/-- The flag-pair coordinate page beginning at representative 6304. -/
def points6304 : Array (ℕ × ℕ) := #[(75, 331), (75, 332), (75, 333), (75, 334), (75, 335), (75,
    336), (75, 337), (75, 338), (76, 76), (76, 78), (76, 79), (76, 80), (76, 81), (76, 82), (76,
    83), (76, 84), (76, 85), (76, 86), (76, 87), (76, 88), (76, 119), (76, 121), (76, 122), (76,
    123), (76, 124), (76, 125), (76, 126), (76, 127), (76, 128), (76, 129), (76, 130), (76, 131)
    ]

/-- The flag-pair coordinate page beginning at representative 6336. -/
def points6336 : Array (ℕ × ℕ) := #[(76, 140), (76, 141), (76, 142), (76, 143), (76, 144), (76,
    145), (76, 146), (76, 147), (76, 148), (76, 149), (76, 150), (76, 151), (76, 152), (76,
    153), (76, 154), (76, 155), (76, 156), (76, 157), (76, 158), (76, 159), (76, 160), (76,
    161), (76, 162), (76, 163), (76, 164), (76, 165), (76, 166), (76, 167), (76, 168), (76,
    169), (76, 170), (76, 171)]

/-- The flag-pair coordinate page beginning at representative 6368. -/
def points6368 : Array (ℕ × ℕ) := #[(76, 172), (76, 173), (76, 174), (76, 175), (76, 176), (76,
    177), (76, 178), (76, 179), (76, 180), (76, 181), (76, 182), (76, 183), (76, 184), (76,
    185), (76, 186), (76, 187), (76, 188), (76, 189), (76, 190), (76, 191), (76, 192), (76,
    193), (76, 194), (76, 195), (76, 196), (76, 197), (76, 198), (76, 199), (76, 200), (76,
    201), (76, 202), (76, 203)]

/-- The flag-pair coordinate page beginning at representative 6400. -/
def points6400 : Array (ℕ × ℕ) := #[(76, 204), (76, 205), (76, 206), (76, 207), (76, 208), (76,
    209), (76, 210), (76, 211), (76, 212), (76, 213), (76, 214), (76, 215), (76, 216), (76,
    217), (76, 218), (76, 219), (76, 220), (76, 221), (76, 222), (76, 223), (76, 224), (76,
    225), (76, 226), (76, 227), (76, 228), (76, 229), (76, 230), (76, 231), (76, 232), (76,
    233), (76, 234), (76, 235)]

/-- The flag-pair coordinate page beginning at representative 6432. -/
def points6432 : Array (ℕ × ℕ) := #[(76, 236), (76, 237), (76, 238), (76, 239), (76, 240), (76,
    241), (76, 242), (76, 243), (76, 244), (76, 245), (76, 246), (76, 247), (76, 248), (76,
    249), (76, 250), (76, 251), (76, 252), (76, 253), (76, 254), (76, 255), (76, 256), (76,
    257), (76, 258), (76, 259), (76, 260), (76, 261), (76, 262), (76, 263), (76, 264), (76,
    265), (76, 266), (76, 267)]

/-- The flag-pair coordinate page beginning at representative 6464. -/
def points6464 : Array (ℕ × ℕ) := #[(76, 268), (76, 269), (76, 270), (76, 271), (76, 272), (76,
    273), (76, 274), (76, 275), (76, 276), (76, 277), (76, 278), (76, 279), (76, 280), (76,
    281), (76, 282), (76, 283), (76, 284), (76, 285), (76, 286), (76, 287), (76, 288), (76,
    289), (76, 290), (76, 291), (76, 292), (76, 293), (76, 294), (76, 295), (76, 296), (76,
    297), (76, 298), (76, 299)]

/-- The flag-pair coordinate page beginning at representative 6496. -/
def points6496 : Array (ℕ × ℕ) := #[(76, 300), (76, 301), (76, 302), (76, 303), (76, 304), (76,
    305), (76, 306), (76, 307), (76, 308), (76, 309), (76, 310), (76, 311), (76, 312), (76,
    313), (76, 314), (76, 315), (76, 316), (76, 317), (76, 318), (76, 319), (76, 320), (76,
    321), (76, 322), (76, 323), (76, 324), (76, 325), (76, 326), (76, 327), (76, 328), (76,
    329), (76, 330), (76, 331)]

/-- The flag-pair coordinate page beginning at representative 6528. -/
def points6528 : Array (ℕ × ℕ) := #[(76, 332), (76, 333), (76, 334), (76, 335), (76, 336), (76,
    337), (76, 338), (79, 79), (79, 80), (79, 81), (79, 82), (79, 83), (79, 84), (79, 85), (79,
    86), (79, 87), (79, 88), (79, 122), (79, 123), (79, 124), (79, 125), (79, 126), (79, 127),
    (79, 128), (79, 129), (79, 130), (79, 131), (79, 141), (79, 143), (79, 144), (79, 145), (79,
    146)]

/-- The flag-pair coordinate page beginning at representative 6560. -/
def points6560 : Array (ℕ × ℕ) := #[(79, 147), (79, 148), (79, 149), (79, 150), (79, 151), (79,
    152), (79, 153), (79, 154), (79, 155), (79, 156), (79, 157), (79, 158), (79, 159), (79,
    160), (79, 161), (79, 162), (79, 163), (79, 164), (79, 165), (79, 166), (79, 167), (79,
    168), (79, 169), (79, 170), (79, 171), (79, 172), (79, 173), (79, 174), (79, 175), (79,
    176), (79, 177), (79, 178)]

/-- The flag-pair coordinate page beginning at representative 6592. -/
def points6592 : Array (ℕ × ℕ) := #[(79, 179), (79, 180), (79, 181), (79, 182), (79, 183), (79,
    184), (79, 185), (79, 186), (79, 187), (79, 188), (79, 189), (79, 190), (79, 191), (79,
    192), (79, 193), (79, 194), (79, 195), (79, 196), (79, 197), (79, 198), (79, 199), (79,
    200), (79, 201), (79, 202), (79, 203), (79, 204), (79, 205), (79, 206), (79, 207), (79,
    208), (79, 209), (79, 210)]

/-- The flag-pair coordinate page beginning at representative 6624. -/
def points6624 : Array (ℕ × ℕ) := #[(79, 211), (79, 212), (79, 213), (79, 214), (79, 215), (79,
    216), (79, 217), (79, 218), (79, 219), (79, 220), (79, 221), (79, 222), (79, 223), (79,
    224), (79, 225), (79, 226), (79, 227), (79, 228), (79, 229), (79, 230), (79, 231), (79,
    232), (79, 233), (79, 234), (79, 235), (79, 236), (79, 237), (79, 238), (79, 239), (79,
    240), (79, 241), (79, 242)]

/-- The flag-pair coordinate page beginning at representative 6656. -/
def points6656 : Array (ℕ × ℕ) := #[(79, 243), (79, 244), (79, 245), (79, 246), (79, 247), (79,
    248), (79, 249), (79, 250), (79, 251), (79, 252), (79, 253), (79, 254), (79, 255), (79,
    256), (79, 257), (79, 258), (79, 259), (79, 260), (79, 261), (79, 262), (79, 263), (79,
    264), (79, 265), (79, 266), (79, 267), (79, 268), (79, 269), (79, 270), (79, 271), (79,
    272), (79, 273), (79, 274)]

/-- The flag-pair coordinate page beginning at representative 6688. -/
def points6688 : Array (ℕ × ℕ) := #[(79, 275), (79, 276), (79, 277), (79, 278), (79, 279), (79,
    280), (79, 281), (79, 282), (79, 283), (79, 284), (79, 285), (79, 286), (79, 287), (79,
    288), (79, 289), (79, 290), (79, 291), (79, 292), (79, 293), (79, 294), (79, 295), (79,
    296), (79, 297), (79, 298), (79, 299), (79, 300), (79, 301), (79, 302), (79, 303), (79,
    304), (79, 305), (79, 306)]

/-- The flag-pair coordinate page beginning at representative 6720. -/
def points6720 : Array (ℕ × ℕ) := #[(79, 307), (79, 308), (79, 309), (79, 310), (79, 311), (79,
    312), (79, 313), (79, 314), (79, 315), (79, 316), (79, 317), (79, 318), (79, 319), (79,
    320), (79, 321), (79, 322), (79, 323), (79, 324), (79, 325), (79, 326), (79, 327), (79,
    328), (79, 329), (79, 330), (79, 331), (79, 332), (79, 333), (79, 334), (79, 335), (79,
    336), (79, 337), (79, 338)]

/-- The flag-pair coordinate page beginning at representative 6752. -/
def points6752 : Array (ℕ × ℕ) := #[(81, 81), (81, 82), (81, 83), (81, 84), (81, 85), (81, 86),
    (81, 123), (81, 125), (81, 126), (81, 127), (81, 128), (81, 129), (81, 130), (81, 131), (81,
    151), (81, 153), (81, 154), (81, 155), (81, 156), (81, 157), (81, 160), (81, 161), (81,
    163), (81, 164), (81, 165), (81, 166), (81, 167), (81, 168), (81, 171), (81, 172), (81,
    173), (81, 176)]

/-- The flag-pair coordinate page beginning at representative 6784. -/
def points6784 : Array (ℕ × ℕ) := #[(81, 177), (81, 178), (81, 179), (81, 180), (81, 181), (81,
    182), (81, 183), (81, 186), (81, 187), (81, 189), (81, 190), (81, 191), (81, 192), (81,
    193), (81, 195), (81, 196), (81, 197), (81, 198), (81, 199), (81, 200), (81, 201), (81,
    202), (81, 203), (81, 204), (81, 205), (81, 206), (81, 207), (81, 208), (81, 209), (81,
    210), (81, 211), (81, 212)]

/-- The flag-pair coordinate page beginning at representative 6816. -/
def points6816 : Array (ℕ × ℕ) := #[(81, 213), (81, 214), (81, 234), (81, 236), (81, 237), (81,
    238), (81, 239), (81, 240), (81, 243), (81, 244), (81, 246), (81, 247), (81, 248), (81,
    249), (81, 250), (81, 251), (81, 254), (81, 255), (81, 257), (81, 258), (81, 259), (81,
    260), (81, 262), (81, 263), (81, 264), (81, 266), (81, 267), (81, 268), (81, 269), (81,
    270), (81, 272), (81, 273)]

/-- The flag-pair coordinate page beginning at representative 6848. -/
def points6848 : Array (ℕ × ℕ) := #[(81, 274), (81, 275), (81, 276), (81, 277), (81, 278), (81,
    279), (81, 280), (81, 281), (81, 282), (81, 283), (81, 284), (81, 285), (81, 286), (81,
    287), (81, 288), (81, 289), (81, 290), (81, 291), (81, 292), (81, 293), (81, 294), (81,
    316), (81, 318), (81, 319), (81, 320), (81, 321), (81, 322), (81, 325), (81, 326), (81,
    327), (81, 329), (81, 330)]

/-- The flag-pair coordinate page beginning at representative 6880. -/
def points6880 : Array (ℕ × ℕ) := #[(81, 331), (81, 332), (81, 333), (81, 334), (81, 337), (81,
    338), (82, 82), (82, 83), (82, 84), (82, 85), (82, 86), (82, 125), (82, 126), (82, 127),
    (82, 128), (82, 129), (82, 130), (82, 131), (82, 151), (82, 153), (82, 154), (82, 155), (82,
    156), (82, 157), (82, 160), (82, 161), (82, 163), (82, 164), (82, 165), (82, 166), (82,
    167), (82, 168)]

/-- The flag-pair coordinate page beginning at representative 6912. -/
def points6912 : Array (ℕ × ℕ) := #[(82, 171), (82, 172), (82, 173), (82, 176), (82, 177), (82,
    178), (82, 179), (82, 180), (82, 181), (82, 182), (82, 183), (82, 186), (82, 187), (82,
    189), (82, 190), (82, 191), (82, 192), (82, 193), (82, 195), (82, 196), (82, 197), (82,
    198), (82, 199), (82, 200), (82, 201), (82, 202), (82, 203), (82, 204), (82, 205), (82,
    206), (82, 207), (82, 208)]

/-- The flag-pair coordinate page beginning at representative 6944. -/
def points6944 : Array (ℕ × ℕ) := #[(82, 209), (82, 210), (82, 211), (82, 212), (82, 213), (82,
    214), (82, 234), (82, 236), (82, 237), (82, 238), (82, 239), (82, 240), (82, 243), (82,
    244), (82, 246), (82, 247), (82, 248), (82, 249), (82, 250), (82, 251), (82, 254), (82,
    255), (82, 257), (82, 258), (82, 259), (82, 260), (82, 262), (82, 263), (82, 264), (82,
    266), (82, 267), (82, 268)]

/-- The flag-pair coordinate page beginning at representative 6976. -/
def points6976 : Array (ℕ × ℕ) := #[(82, 269), (82, 270), (82, 272), (82, 273), (82, 274), (82,
    275), (82, 276), (82, 277), (82, 278), (82, 279), (82, 280), (82, 281), (82, 282), (82,
    283), (82, 284), (82, 285), (82, 286), (82, 287), (82, 288), (82, 289), (82, 290), (82,
    291), (82, 292), (82, 293), (82, 294), (82, 316), (82, 318), (82, 319), (82, 320), (82,
    321), (82, 322), (82, 325)]

/-- The flag-pair coordinate page beginning at representative 7008. -/
def points7008 : Array (ℕ × ℕ) := #[(82, 326), (82, 327), (82, 329), (82, 330), (82, 331), (82,
    332), (82, 333), (82, 334), (82, 337), (82, 338), (83, 83), (83, 84), (83, 85), (83, 86),
    (83, 126), (83, 127), (83, 128), (83, 129), (83, 130), (83, 131), (83, 151), (83, 153), (83,
    154), (83, 155), (83, 156), (83, 157), (83, 160), (83, 161), (83, 163), (83, 164), (83,
    165), (83, 166)]

/-- The flag-pair coordinate page beginning at representative 7040. -/
def points7040 : Array (ℕ × ℕ) := #[(83, 167), (83, 168), (83, 171), (83, 172), (83, 173), (83,
    176), (83, 177), (83, 178), (83, 179), (83, 180), (83, 181), (83, 182), (83, 183), (83,
    186), (83, 187), (83, 189), (83, 190), (83, 191), (83, 192), (83, 193), (83, 195), (83,
    196), (83, 197), (83, 198), (83, 199), (83, 200), (83, 201), (83, 202), (83, 203), (83,
    204), (83, 205), (83, 206)]

/-- The flag-pair coordinate page beginning at representative 7072. -/
def points7072 : Array (ℕ × ℕ) := #[(83, 207), (83, 208), (83, 209), (83, 210), (83, 211), (83,
    212), (83, 213), (83, 214), (83, 234), (83, 236), (83, 237), (83, 238), (83, 239), (83,
    240), (83, 243), (83, 244), (83, 246), (83, 247), (83, 248), (83, 249), (83, 250), (83,
    251), (83, 254), (83, 255), (83, 257), (83, 258), (83, 259), (83, 260), (83, 262), (83,
    263), (83, 264), (83, 266)]

/-- The flag-pair coordinate page beginning at representative 7104. -/
def points7104 : Array (ℕ × ℕ) := #[(83, 267), (83, 268), (83, 269), (83, 270), (83, 272), (83,
    273), (83, 274), (83, 275), (83, 276), (83, 277), (83, 278), (83, 279), (83, 280), (83,
    281), (83, 282), (83, 283), (83, 284), (83, 285), (83, 286), (83, 287), (83, 288), (83,
    289), (83, 290), (83, 291), (83, 292), (83, 293), (83, 294), (83, 316), (83, 318), (83,
    319), (83, 320), (83, 321)]

/-- The flag-pair coordinate page beginning at representative 7136. -/
def points7136 : Array (ℕ × ℕ) := #[(83, 322), (83, 325), (83, 326), (83, 327), (83, 329), (83,
    330), (83, 331), (83, 332), (83, 333), (83, 334), (83, 337), (83, 338), (84, 84), (84, 85),
    (84, 86), (84, 127), (84, 128), (84, 129), (84, 130), (84, 131), (84, 151), (84, 153), (84,
    154), (84, 155), (84, 156), (84, 157), (84, 160), (84, 161), (84, 163), (84, 164), (84,
    165), (84, 166)]

/-- The flag-pair coordinate page beginning at representative 7168. -/
def points7168 : Array (ℕ × ℕ) := #[(84, 167), (84, 168), (84, 171), (84, 172), (84, 173), (84,
    176), (84, 177), (84, 178), (84, 179), (84, 180), (84, 181), (84, 182), (84, 183), (84,
    186), (84, 187), (84, 189), (84, 190), (84, 191), (84, 192), (84, 193), (84, 195), (84,
    196), (84, 197), (84, 198), (84, 199), (84, 200), (84, 201), (84, 202), (84, 203), (84,
    204), (84, 205), (84, 206)]

/-- The flag-pair coordinate page beginning at representative 7200. -/
def points7200 : Array (ℕ × ℕ) := #[(84, 207), (84, 208), (84, 209), (84, 210), (84, 211), (84,
    212), (84, 213), (84, 214), (84, 234), (84, 236), (84, 237), (84, 238), (84, 239), (84,
    240), (84, 243), (84, 244), (84, 246), (84, 247), (84, 248), (84, 249), (84, 250), (84,
    251), (84, 254), (84, 255), (84, 257), (84, 258), (84, 259), (84, 260), (84, 262), (84,
    263), (84, 264), (84, 266)]

/-- The flag-pair coordinate page beginning at representative 7232. -/
def points7232 : Array (ℕ × ℕ) := #[(84, 267), (84, 268), (84, 269), (84, 270), (84, 272), (84,
    273), (84, 274), (84, 275), (84, 276), (84, 277), (84, 278), (84, 279), (84, 280), (84,
    281), (84, 282), (84, 283), (84, 284), (84, 285), (84, 286), (84, 287), (84, 288), (84,
    289), (84, 290), (84, 291), (84, 292), (84, 293), (84, 294), (84, 316), (84, 318), (84,
    319), (84, 320), (84, 321)]

/-- The flag-pair coordinate page beginning at representative 7264. -/
def points7264 : Array (ℕ × ℕ) := #[(84, 322), (84, 325), (84, 326), (84, 327), (84, 329), (84,
    330), (84, 331), (84, 332), (84, 333), (84, 334), (84, 337), (84, 338), (85, 85), (85, 86),
    (85, 87), (85, 88), (85, 127), (85, 129), (85, 130), (85, 131), (85, 147), (85, 149), (85,
    150), (85, 151), (85, 152), (85, 153), (85, 154), (85, 155), (85, 156), (85, 157), (85,
    158), (85, 159)]

/-- The flag-pair coordinate page beginning at representative 7296. -/
def points7296 : Array (ℕ × ℕ) := #[(85, 160), (85, 161), (85, 162), (85, 163), (85, 164), (85,
    165), (85, 166), (85, 167), (85, 168), (85, 169), (85, 170), (85, 171), (85, 172), (85,
    173), (85, 174), (85, 175), (85, 176), (85, 177), (85, 178), (85, 179), (85, 180), (85,
    181), (85, 182), (85, 183), (85, 184), (85, 185), (85, 186), (85, 187), (85, 188), (85,
    189), (85, 190), (85, 191)]

/-- The flag-pair coordinate page beginning at representative 7328. -/
def points7328 : Array (ℕ × ℕ) := #[(85, 192), (85, 193), (85, 194), (85, 195), (85, 196), (85,
    197), (85, 198), (85, 199), (85, 200), (85, 201), (85, 202), (85, 203), (85, 204), (85,
    205), (85, 206), (85, 207), (85, 208), (85, 209), (85, 210), (85, 211), (85, 212), (85,
    213), (85, 214), (85, 215), (85, 216), (85, 217), (85, 218), (85, 219), (85, 220), (85,
    221), (85, 222), (85, 223)]

/-- The flag-pair coordinate page beginning at representative 7360. -/
def points7360 : Array (ℕ × ℕ) := #[(85, 224), (85, 225), (85, 226), (85, 227), (85, 228), (85,
    229), (85, 230), (85, 231), (85, 232), (85, 233), (85, 234), (85, 235), (85, 236), (85,
    237), (85, 238), (85, 239), (85, 240), (85, 241), (85, 242), (85, 243), (85, 244), (85,
    245), (85, 246), (85, 247), (85, 248), (85, 249), (85, 250), (85, 251), (85, 252), (85,
    253), (85, 254), (85, 255)]

/-- The flag-pair coordinate page beginning at representative 7392. -/
def points7392 : Array (ℕ × ℕ) := #[(85, 256), (85, 257), (85, 258), (85, 259), (85, 260), (85,
    261), (85, 262), (85, 263), (85, 264), (85, 265), (85, 266), (85, 267), (85, 268), (85,
    269), (85, 270), (85, 271), (85, 272), (85, 273), (85, 274), (85, 275), (85, 276), (85,
    277), (85, 278), (85, 279), (85, 280), (85, 281), (85, 282), (85, 283), (85, 284), (85,
    285), (85, 286), (85, 287)]

/-- The flag-pair coordinate page beginning at representative 7424. -/
def points7424 : Array (ℕ × ℕ) := #[(85, 288), (85, 289), (85, 290), (85, 291), (85, 292), (85,
    293), (85, 294), (85, 295), (85, 296), (85, 297), (85, 298), (85, 299), (85, 300), (85,
    301), (85, 302), (85, 303), (85, 304), (85, 305), (85, 306), (85, 307), (85, 308), (85,
    309), (85, 310), (85, 311), (85, 312), (85, 313), (85, 314), (85, 315), (85, 316), (85,
    317), (85, 318), (85, 319)]

/-- The flag-pair coordinate page beginning at representative 7456. -/
def points7456 : Array (ℕ × ℕ) := #[(85, 320), (85, 321), (85, 322), (85, 323), (85, 324), (85,
    325), (85, 326), (85, 327), (85, 328), (85, 329), (85, 330), (85, 331), (85, 332), (85,
    333), (85, 334), (85, 335), (85, 336), (85, 337), (85, 338), (86, 86), (86, 88), (86, 129),
    (86, 131), (86, 150), (86, 151), (86, 152), (86, 153), (86, 154), (86, 155), (86, 156), (86,
    157), (86, 158)]

/-- The flag-pair coordinate page beginning at representative 7488. -/
def points7488 : Array (ℕ × ℕ) := #[(86, 159), (86, 160), (86, 161), (86, 162), (86, 163), (86,
    164), (86, 165), (86, 166), (86, 167), (86, 168), (86, 169), (86, 170), (86, 171), (86,
    172), (86, 173), (86, 174), (86, 175), (86, 176), (86, 177), (86, 178), (86, 179), (86,
    180), (86, 181), (86, 182), (86, 183), (86, 184), (86, 185), (86, 186), (86, 187), (86,
    188), (86, 189), (86, 190)]

/-- The flag-pair coordinate page beginning at representative 7520. -/
def points7520 : Array (ℕ × ℕ) := #[(86, 191), (86, 192), (86, 193), (86, 194), (86, 195), (86,
    196), (86, 197), (86, 198), (86, 199), (86, 200), (86, 201), (86, 202), (86, 203), (86,
    204), (86, 205), (86, 206), (86, 207), (86, 208), (86, 209), (86, 210), (86, 211), (86,
    212), (86, 213), (86, 214), (86, 215), (86, 216), (86, 217), (86, 218), (86, 219), (86,
    220), (86, 221), (86, 222)]

/-- The flag-pair coordinate page beginning at representative 7552. -/
def points7552 : Array (ℕ × ℕ) := #[(86, 223), (86, 224), (86, 225), (86, 226), (86, 227), (86,
    228), (86, 229), (86, 230), (86, 231), (86, 232), (86, 233), (86, 234), (86, 235), (86,
    236), (86, 237), (86, 238), (86, 239), (86, 240), (86, 241), (86, 242), (86, 243), (86,
    244), (86, 245), (86, 246), (86, 247), (86, 248), (86, 249), (86, 250), (86, 251), (86,
    252), (86, 253), (86, 254)]

/-- The flag-pair coordinate page beginning at representative 7584. -/
def points7584 : Array (ℕ × ℕ) := #[(86, 255), (86, 256), (86, 257), (86, 258), (86, 259), (86,
    260), (86, 261), (86, 262), (86, 263), (86, 264), (86, 265), (86, 266), (86, 267), (86,
    268), (86, 269), (86, 270), (86, 271), (86, 272), (86, 273), (86, 274), (86, 275), (86,
    276), (86, 277), (86, 278), (86, 279), (86, 280), (86, 281), (86, 282), (86, 283), (86,
    284), (86, 285), (86, 286)]

/-- The flag-pair coordinate page beginning at representative 7616. -/
def points7616 : Array (ℕ × ℕ) := #[(86, 287), (86, 288), (86, 289), (86, 290), (86, 291), (86,
    292), (86, 293), (86, 294), (86, 295), (86, 296), (86, 297), (86, 298), (86, 299), (86,
    300), (86, 301), (86, 302), (86, 303), (86, 304), (86, 305), (86, 306), (86, 307), (86,
    308), (86, 309), (86, 310), (86, 311), (86, 312), (86, 313), (86, 314), (86, 315), (86,
    316), (86, 317), (86, 318)]

/-- The flag-pair coordinate page beginning at representative 7648. -/
def points7648 : Array (ℕ × ℕ) := #[(86, 319), (86, 320), (86, 321), (86, 322), (86, 323), (86,
    324), (86, 325), (86, 326), (86, 327), (86, 328), (86, 329), (86, 330), (86, 331), (86,
    332), (86, 333), (86, 334), (86, 335), (86, 336), (86, 337), (86, 338), (151, 151), (151,
    152), (151, 154), (151, 155), (151, 157), (151, 158), (151, 159), (151, 161), (151, 162),
    (151, 164), (151, 165), (151, 166)]

/-- The flag-pair coordinate page beginning at representative 7680. -/
def points7680 : Array (ℕ × ℕ) := #[(151, 168), (151, 169), (151, 170), (151, 172), (151, 173),
    (151, 174), (151, 175), (151, 178), (151, 179), (151, 180), (151, 181), (151, 184), (151,
    185), (151, 186), (151, 187), (151, 188), (151, 190), (151, 191), (151, 192), (151, 194),
    (151, 195), (151, 196), (151, 197), (151, 199), (151, 200), (151, 202), (151, 203), (151,
    204), (151, 205), (151, 206), (151, 208), (151, 209)]

/-- The flag-pair coordinate page beginning at representative 7712. -/
def points7712 : Array (ℕ × ℕ) := #[(151, 210), (151, 212), (151, 213), (151, 214), (151, 215),
    (151, 216), (151, 217), (151, 218), (151, 219), (151, 220), (151, 221), (151, 222), (151,
    223), (151, 224), (151, 225), (151, 226), (151, 227), (151, 228), (151, 229), (151, 230),
    (151, 231), (151, 232), (151, 233), (151, 234), (151, 235), (151, 236), (151, 237), (151,
    238), (151, 239), (151, 240), (151, 241), (151, 242)]

/-- The flag-pair coordinate page beginning at representative 7744. -/
def points7744 : Array (ℕ × ℕ) := #[(151, 243), (151, 244), (151, 245), (151, 246), (151, 247),
    (151, 248), (151, 249), (151, 250), (151, 251), (151, 252), (151, 253), (151, 254), (151,
    295), (151, 296), (151, 298), (151, 299), (151, 301), (151, 302), (151, 304), (151, 305),
    (151, 306), (151, 308), (151, 309), (151, 310), (151, 312), (151, 313), (151, 315), (151,
    316), (151, 317), (151, 319), (151, 320), (151, 322)]

/-- The flag-pair coordinate page beginning at representative 7776. -/
def points7776 : Array (ℕ × ℕ) := #[(151, 323), (151, 324), (151, 326), (151, 327), (151, 328),
    (151, 330), (151, 331), (151, 332), (151, 334), (151, 335), (151, 336), (151, 338), (154,
    154), (154, 155), (154, 157), (154, 161), (154, 164), (154, 165), (154, 166), (154, 168),
    (154, 172), (154, 173), (154, 178), (154, 179), (154, 180), (154, 181), (154, 186), (154,
    187), (154, 190), (154, 191), (154, 192), (154, 195)]

/-- The flag-pair coordinate page beginning at representative 7808. -/
def points7808 : Array (ℕ × ℕ) := #[(154, 196), (154, 197), (154, 199), (154, 200), (154, 202),
    (154, 203), (154, 204), (154, 205), (154, 206), (154, 208), (154, 209), (154, 210), (154,
    212), (154, 213), (154, 214), (154, 234), (154, 236), (154, 237), (154, 238), (154, 239),
    (154, 240), (154, 243), (154, 244), (154, 246), (154, 247), (154, 248), (154, 249), (154,
    250), (154, 251), (154, 254), (154, 316), (154, 319)]

/-- The flag-pair coordinate page beginning at representative 7840. -/
def points7840 : Array (ℕ × ℕ) := #[(154, 320), (154, 322), (154, 326), (154, 327), (154, 330),
    (154, 331), (154, 332), (154, 334), (154, 338), (155, 155), (155, 156), (155, 157), (155,
    160), (155, 161), (155, 163), (155, 164), (155, 165), (155, 166), (155, 167), (155, 168),
    (155, 171), (155, 172), (155, 173), (155, 176), (155, 177), (155, 178), (155, 179), (155,
    180), (155, 181), (155, 182), (155, 183), (155, 186)]

/-- The flag-pair coordinate page beginning at representative 7872. -/
def points7872 : Array (ℕ × ℕ) := #[(155, 187), (155, 189), (155, 190), (155, 191), (155, 192),
    (155, 193), (155, 195), (155, 196), (155, 197), (155, 198), (155, 199), (155, 200), (155,
    201), (155, 202), (155, 203), (155, 204), (155, 205), (155, 206), (155, 207), (155, 208),
    (155, 209), (155, 210), (155, 211), (155, 212), (155, 213), (155, 214), (155, 234), (155,
    236), (155, 237), (155, 238), (155, 239), (155, 240)]

/-- The flag-pair coordinate page beginning at representative 7904. -/
def points7904 : Array (ℕ × ℕ) := #[(155, 243), (155, 244), (155, 246), (155, 247), (155, 248),
    (155, 249), (155, 250), (155, 251), (155, 254), (155, 255), (155, 257), (155, 258), (155,
    259), (155, 260), (155, 262), (155, 263), (155, 264), (155, 266), (155, 267), (155, 268),
    (155, 269), (155, 270), (155, 272), (155, 273), (155, 274), (155, 275), (155, 276), (155,
    277), (155, 278), (155, 279), (155, 280), (155, 281)]

/-- The flag-pair coordinate page beginning at representative 7936. -/
def points7936 : Array (ℕ × ℕ) := #[(155, 282), (155, 283), (155, 284), (155, 285), (155, 286),
    (155, 287), (155, 288), (155, 289), (155, 290), (155, 291), (155, 292), (155, 293), (155,
    294), (155, 316), (155, 318), (155, 319), (155, 320), (155, 321), (155, 322), (155, 325),
    (155, 326), (155, 327), (155, 329), (155, 330), (155, 331), (155, 332), (155, 333), (155,
    334), (155, 337), (155, 338), (157, 157), (157, 159)]

/-- The flag-pair coordinate page beginning at representative 7968. -/
def points7968 : Array (ℕ × ℕ) := #[(157, 161), (157, 162), (157, 164), (157, 165), (157, 166),
    (157, 168), (157, 169), (157, 170), (157, 172), (157, 173), (157, 174), (157, 175), (157,
    178), (157, 179), (157, 180), (157, 181), (157, 184), (157, 185), (157, 186), (157, 187),
    (157, 188), (157, 190), (157, 191), (157, 192), (157, 194), (157, 195), (157, 196), (157,
    197), (157, 199), (157, 200), (157, 202), (157, 203)]

/-- The flag-pair coordinate page beginning at representative 8000. -/
def points8000 : Array (ℕ × ℕ) := #[(157, 204), (157, 205), (157, 206), (157, 208), (157, 209),
    (157, 210), (157, 212), (157, 213), (157, 214), (157, 215), (157, 216), (157, 217), (157,
    218), (157, 219), (157, 220), (157, 221), (157, 222), (157, 223), (157, 224), (157, 225),
    (157, 226), (157, 227), (157, 228), (157, 229), (157, 230), (157, 231), (157, 232), (157,
    233), (157, 234), (157, 235), (157, 236), (157, 237)]

/-- The flag-pair coordinate page beginning at representative 8032. -/
def points8032 : Array (ℕ × ℕ) := #[(157, 238), (157, 239), (157, 240), (157, 241), (157, 242),
    (157, 243), (157, 244), (157, 245), (157, 246), (157, 247), (157, 248), (157, 249), (157,
    250), (157, 251), (157, 252), (157, 253), (157, 254), (157, 295), (157, 296), (157, 298),
    (157, 299), (157, 301), (157, 302), (157, 304), (157, 305), (157, 306), (157, 308), (157,
    309), (157, 310), (157, 312), (157, 313), (157, 315)]

/-- The flag-pair coordinate page beginning at representative 8064. -/
def points8064 : Array (ℕ × ℕ) := #[(157, 316), (157, 317), (157, 319), (157, 320), (157, 322),
    (157, 323), (157, 324), (157, 326), (157, 327), (157, 328), (157, 330), (157, 331), (157,
    332), (157, 334), (157, 335), (157, 336), (157, 338), (161, 161), (161, 162), (161, 164),
    (161, 165), (161, 166), (161, 168), (161, 169), (161, 170), (161, 172), (161, 173), (161,
    174), (161, 175), (161, 178), (161, 179), (161, 180)]

/-- The flag-pair coordinate page beginning at representative 8096. -/
def points8096 : Array (ℕ × ℕ) := #[(161, 181), (161, 184), (161, 185), (161, 186), (161, 187),
    (161, 188), (161, 190), (161, 191), (161, 192), (161, 194), (161, 195), (161, 196), (161,
    197), (161, 199), (161, 200), (161, 202), (161, 203), (161, 204), (161, 205), (161, 206),
    (161, 208), (161, 209), (161, 210), (161, 212), (161, 213), (161, 214), (161, 215), (161,
    216), (161, 217), (161, 218), (161, 219), (161, 220)]

/-- The flag-pair coordinate page beginning at representative 8128. -/
def points8128 : Array (ℕ × ℕ) := #[(161, 221), (161, 222), (161, 223), (161, 224), (161, 225),
    (161, 226), (161, 227), (161, 228), (161, 229), (161, 230), (161, 231), (161, 232), (161,
    233), (161, 234), (161, 235), (161, 236), (161, 237), (161, 238), (161, 239), (161, 240),
    (161, 241), (161, 242), (161, 243), (161, 244), (161, 245), (161, 246), (161, 247), (161,
    248), (161, 249), (161, 250), (161, 251), (161, 252)]

/-- The flag-pair coordinate page beginning at representative 8160. -/
def points8160 : Array (ℕ × ℕ) := #[(161, 253), (161, 254), (161, 295), (161, 296), (161, 298),
    (161, 299), (161, 301), (161, 302), (161, 304), (161, 305), (161, 306), (161, 308), (161,
    309), (161, 310), (161, 312), (161, 313), (161, 315), (161, 316), (161, 317), (161, 319),
    (161, 320), (161, 322), (161, 323), (161, 324), (161, 326), (161, 327), (161, 328), (161,
    330), (161, 331), (161, 332), (161, 334), (161, 335)]

/-- The flag-pair coordinate page beginning at representative 8192. -/
def points8192 : Array (ℕ × ℕ) := #[(161, 336), (161, 338), (164, 164), (164, 165), (164, 166),
    (164, 168), (164, 172), (164, 173), (164, 178), (164, 179), (164, 180), (164, 181), (164,
    186), (164, 187), (164, 190), (164, 191), (164, 192), (164, 195), (164, 196), (164, 197),
    (164, 199), (164, 200), (164, 202), (164, 203), (164, 204), (164, 205), (164, 206), (164,
    208), (164, 209), (164, 210), (164, 212), (164, 213)]

/-- The flag-pair coordinate page beginning at representative 8224. -/
def points8224 : Array (ℕ × ℕ) := #[(164, 214), (164, 234), (164, 236), (164, 237), (164, 238),
    (164, 239), (164, 240), (164, 243), (164, 244), (164, 246), (164, 247), (164, 248), (164,
    249), (164, 250), (164, 251), (164, 254), (164, 316), (164, 319), (164, 320), (164, 322),
    (164, 326), (164, 327), (164, 330), (164, 331), (164, 332), (164, 334), (164, 338), (165,
    165), (165, 166), (165, 168), (165, 172), (165, 173)]

/-- The flag-pair coordinate page beginning at representative 8256. -/
def points8256 : Array (ℕ × ℕ) := #[(165, 178), (165, 179), (165, 180), (165, 181), (165, 186),
    (165, 187), (165, 190), (165, 191), (165, 192), (165, 195), (165, 196), (165, 197), (165,
    199), (165, 200), (165, 202), (165, 203), (165, 204), (165, 205), (165, 206), (165, 208),
    (165, 209), (165, 210), (165, 212), (165, 213), (165, 214), (165, 234), (165, 236), (165,
    237), (165, 238), (165, 239), (165, 240), (165, 243)]

/-- The flag-pair coordinate page beginning at representative 8288. -/
def points8288 : Array (ℕ × ℕ) := #[(165, 244), (165, 246), (165, 247), (165, 248), (165, 249),
    (165, 250), (165, 251), (165, 254), (165, 316), (165, 319), (165, 320), (165, 322), (165,
    326), (165, 327), (165, 330), (165, 331), (165, 332), (165, 334), (165, 338), (166, 166),
    (166, 167), (166, 168), (166, 171), (166, 172), (166, 173), (166, 176), (166, 177), (166,
    178), (166, 179), (166, 180), (166, 181), (166, 182)]

/-- The flag-pair coordinate page beginning at representative 8320. -/
def points8320 : Array (ℕ × ℕ) := #[(166, 183), (166, 186), (166, 187), (166, 189), (166, 190),
    (166, 191), (166, 192), (166, 193), (166, 195), (166, 196), (166, 197), (166, 198), (166,
    199), (166, 200), (166, 201), (166, 202), (166, 203), (166, 204), (166, 205), (166, 206),
    (166, 207), (166, 208), (166, 209), (166, 210), (166, 211), (166, 212), (166, 213), (166,
    214), (166, 234), (166, 236), (166, 237), (166, 238)]

/-- The flag-pair coordinate page beginning at representative 8352. -/
def points8352 : Array (ℕ × ℕ) := #[(166, 239), (166, 240), (166, 243), (166, 244), (166, 246),
    (166, 247), (166, 248), (166, 249), (166, 250), (166, 251), (166, 254), (166, 255), (166,
    257), (166, 258), (166, 259), (166, 260), (166, 262), (166, 263), (166, 264), (166, 266),
    (166, 267), (166, 268), (166, 269), (166, 270), (166, 272), (166, 273), (166, 274), (166,
    275), (166, 276), (166, 277), (166, 278), (166, 279)]

/-- The flag-pair coordinate page beginning at representative 8384. -/
def points8384 : Array (ℕ × ℕ) := #[(166, 280), (166, 281), (166, 282), (166, 283), (166, 284),
    (166, 285), (166, 286), (166, 287), (166, 288), (166, 289), (166, 290), (166, 291), (166,
    292), (166, 293), (166, 294), (166, 316), (166, 318), (166, 319), (166, 320), (166, 321),
    (166, 322), (166, 325), (166, 326), (166, 327), (166, 329), (166, 330), (166, 331), (166,
    332), (166, 333), (166, 334), (166, 337), (166, 338)]

/-- The flag-pair coordinate page beginning at representative 8416. -/
def points8416 : Array (ℕ × ℕ) := #[(168, 168), (168, 170), (168, 172), (168, 173), (168, 174),
    (168, 175), (168, 178), (168, 179), (168, 180), (168, 181), (168, 184), (168, 185), (168,
    186), (168, 187), (168, 188), (168, 190), (168, 191), (168, 192), (168, 194), (168, 195),
    (168, 196), (168, 197), (168, 199), (168, 200), (168, 202), (168, 203), (168, 204), (168,
    205), (168, 206), (168, 208), (168, 209), (168, 210)]

/-- The flag-pair coordinate page beginning at representative 8448. -/
def points8448 : Array (ℕ × ℕ) := #[(168, 212), (168, 213), (168, 214), (168, 215), (168, 216),
    (168, 217), (168, 218), (168, 219), (168, 220), (168, 221), (168, 222), (168, 223), (168,
    224), (168, 225), (168, 226), (168, 227), (168, 228), (168, 229), (168, 230), (168, 231),
    (168, 232), (168, 233), (168, 234), (168, 235), (168, 236), (168, 237), (168, 238), (168,
    239), (168, 240), (168, 241), (168, 242), (168, 243)]

/-- The flag-pair coordinate page beginning at representative 8480. -/
def points8480 : Array (ℕ × ℕ) := #[(168, 244), (168, 245), (168, 246), (168, 247), (168, 248),
    (168, 249), (168, 250), (168, 251), (168, 252), (168, 253), (168, 254), (168, 295), (168,
    296), (168, 298), (168, 299), (168, 301), (168, 302), (168, 304), (168, 305), (168, 306),
    (168, 308), (168, 309), (168, 310), (168, 312), (168, 313), (168, 315), (168, 316), (168,
    317), (168, 319), (168, 320), (168, 322), (168, 323)]

/-- The flag-pair coordinate page beginning at representative 8512. -/
def points8512 : Array (ℕ × ℕ) := #[(168, 324), (168, 326), (168, 327), (168, 328), (168, 330),
    (168, 331), (168, 332), (168, 334), (168, 335), (168, 336), (168, 338), (172, 172), (172,
    173), (172, 174), (172, 175), (172, 178), (172, 179), (172, 180), (172, 181), (172, 184),
    (172, 185), (172, 186), (172, 187), (172, 188), (172, 190), (172, 191), (172, 192), (172,
    194), (172, 195), (172, 196), (172, 197), (172, 199)]

/-- The flag-pair coordinate page beginning at representative 8544. -/
def points8544 : Array (ℕ × ℕ) := #[(172, 200), (172, 202), (172, 203), (172, 204), (172, 205),
    (172, 206), (172, 208), (172, 209), (172, 210), (172, 212), (172, 213), (172, 214), (172,
    215), (172, 216), (172, 217), (172, 218), (172, 219), (172, 220), (172, 221), (172, 222),
    (172, 223), (172, 224), (172, 225), (172, 226), (172, 227), (172, 228), (172, 229), (172,
    230), (172, 231), (172, 232), (172, 233), (172, 234)]

/-- The flag-pair coordinate page beginning at representative 8576. -/
def points8576 : Array (ℕ × ℕ) := #[(172, 235), (172, 236), (172, 237), (172, 238), (172, 239),
    (172, 240), (172, 241), (172, 242), (172, 243), (172, 244), (172, 245), (172, 246), (172,
    247), (172, 248), (172, 249), (172, 250), (172, 251), (172, 252), (172, 253), (172, 254),
    (172, 295), (172, 296), (172, 298), (172, 299), (172, 301), (172, 302), (172, 304), (172,
    305), (172, 306), (172, 308), (172, 309), (172, 310)]

/-- The flag-pair coordinate page beginning at representative 8608. -/
def points8608 : Array (ℕ × ℕ) := #[(172, 312), (172, 313), (172, 315), (172, 316), (172, 317),
    (172, 319), (172, 320), (172, 322), (172, 323), (172, 324), (172, 326), (172, 327), (172,
    328), (172, 330), (172, 331), (172, 332), (172, 334), (172, 335), (172, 336), (172, 338),
    (173, 173), (173, 175), (173, 178), (173, 179), (173, 180), (173, 181), (173, 184), (173,
    185), (173, 186), (173, 187), (173, 188), (173, 190)]

/-- The flag-pair coordinate page beginning at representative 8640. -/
def points8640 : Array (ℕ × ℕ) := #[(173, 191), (173, 192), (173, 194), (173, 195), (173, 196),
    (173, 197), (173, 199), (173, 200), (173, 202), (173, 203), (173, 204), (173, 205), (173,
    206), (173, 208), (173, 209), (173, 210), (173, 212), (173, 213), (173, 214), (173, 215),
    (173, 216), (173, 217), (173, 218), (173, 219), (173, 220), (173, 221), (173, 222), (173,
    223), (173, 224), (173, 225), (173, 226), (173, 227)]

/-- The flag-pair coordinate page beginning at representative 8672. -/
def points8672 : Array (ℕ × ℕ) := #[(173, 228), (173, 229), (173, 230), (173, 231), (173, 232),
    (173, 233), (173, 234), (173, 235), (173, 236), (173, 237), (173, 238), (173, 239), (173,
    240), (173, 241), (173, 242), (173, 243), (173, 244), (173, 245), (173, 246), (173, 247),
    (173, 248), (173, 249), (173, 250), (173, 251), (173, 252), (173, 253), (173, 254), (173,
    295), (173, 296), (173, 298), (173, 299), (173, 301)]

/-- The flag-pair coordinate page beginning at representative 8704. -/
def points8704 : Array (ℕ × ℕ) := #[(173, 302), (173, 304), (173, 305), (173, 306), (173, 308),
    (173, 309), (173, 310), (173, 312), (173, 313), (173, 315), (173, 316), (173, 317), (173,
    319), (173, 320), (173, 322), (173, 323), (173, 324), (173, 326), (173, 327), (173, 328),
    (173, 330), (173, 331), (173, 332), (173, 334), (173, 335), (173, 336), (173, 338), (178,
    178), (178, 179), (178, 180), (178, 181), (178, 186)]

/-- The flag-pair coordinate page beginning at representative 8736. -/
def points8736 : Array (ℕ × ℕ) := #[(178, 187), (178, 190), (178, 191), (178, 192), (178, 195),
    (178, 196), (178, 197), (178, 199), (178, 200), (178, 202), (178, 203), (178, 204), (178,
    205), (178, 206), (178, 208), (178, 209), (178, 210), (178, 212), (178, 213), (178, 214),
    (178, 234), (178, 236), (178, 237), (178, 238), (178, 239), (178, 240), (178, 243), (178,
    244), (178, 246), (178, 247), (178, 248), (178, 249)]

/-- The flag-pair coordinate page beginning at representative 8768. -/
def points8768 : Array (ℕ × ℕ) := #[(178, 250), (178, 251), (178, 254), (178, 316), (178, 319),
    (178, 320), (178, 322), (178, 326), (178, 327), (178, 330), (178, 331), (178, 332), (178,
    334), (178, 338), (179, 179), (179, 180), (179, 181), (179, 186), (179, 187), (179, 190),
    (179, 191), (179, 192), (179, 195), (179, 196), (179, 197), (179, 199), (179, 200), (179,
    202), (179, 203), (179, 204), (179, 205), (179, 206)]

/-- The flag-pair coordinate page beginning at representative 8800. -/
def points8800 : Array (ℕ × ℕ) := #[(179, 208), (179, 209), (179, 210), (179, 212), (179, 213),
    (179, 214), (179, 234), (179, 236), (179, 237), (179, 238), (179, 239), (179, 240), (179,
    243), (179, 244), (179, 246), (179, 247), (179, 248), (179, 249), (179, 250), (179, 251),
    (179, 254), (179, 316), (179, 319), (179, 320), (179, 322), (179, 326), (179, 327), (179,
    330), (179, 331), (179, 332), (179, 334), (179, 338)]

/-- The flag-pair coordinate page beginning at representative 8832. -/
def points8832 : Array (ℕ × ℕ) := #[(180, 180), (180, 181), (180, 182), (180, 183), (180, 186),
    (180, 187), (180, 189), (180, 190), (180, 191), (180, 192), (180, 193), (180, 195), (180,
    196), (180, 197), (180, 198), (180, 199), (180, 200), (180, 201), (180, 202), (180, 203),
    (180, 204), (180, 205), (180, 206), (180, 207), (180, 208), (180, 209), (180, 210), (180,
    211), (180, 212), (180, 213), (180, 214), (180, 234)]

/-- The flag-pair coordinate page beginning at representative 8864. -/
def points8864 : Array (ℕ × ℕ) := #[(180, 236), (180, 237), (180, 238), (180, 239), (180, 240),
    (180, 243), (180, 244), (180, 246), (180, 247), (180, 248), (180, 249), (180, 250), (180,
    251), (180, 254), (180, 255), (180, 257), (180, 258), (180, 259), (180, 260), (180, 262),
    (180, 263), (180, 264), (180, 266), (180, 267), (180, 268), (180, 269), (180, 270), (180,
    272), (180, 273), (180, 274), (180, 275), (180, 276)]

/-- The flag-pair coordinate page beginning at representative 8896. -/
def points8896 : Array (ℕ × ℕ) := #[(180, 277), (180, 278), (180, 279), (180, 280), (180, 281),
    (180, 282), (180, 283), (180, 284), (180, 285), (180, 286), (180, 287), (180, 288), (180,
    289), (180, 290), (180, 291), (180, 292), (180, 293), (180, 294), (180, 316), (180, 318),
    (180, 319), (180, 320), (180, 321), (180, 322), (180, 325), (180, 326), (180, 327), (180,
    329), (180, 330), (180, 331), (180, 332), (180, 333)]

/-- The flag-pair coordinate page beginning at representative 8928. -/
def points8928 : Array (ℕ × ℕ) := #[(180, 334), (180, 337), (180, 338), (181, 181), (181, 183),
    (181, 186), (181, 187), (181, 189), (181, 190), (181, 191), (181, 192), (181, 193), (181,
    195), (181, 196), (181, 197), (181, 198), (181, 199), (181, 200), (181, 201), (181, 202),
    (181, 203), (181, 204), (181, 205), (181, 206), (181, 207), (181, 208), (181, 209), (181,
    210), (181, 211), (181, 212), (181, 213), (181, 214)]

/-- The flag-pair coordinate page beginning at representative 8960. -/
def points8960 : Array (ℕ × ℕ) := #[(181, 234), (181, 236), (181, 237), (181, 238), (181, 239),
    (181, 240), (181, 243), (181, 244), (181, 246), (181, 247), (181, 248), (181, 249), (181,
    250), (181, 251), (181, 254), (181, 255), (181, 257), (181, 258), (181, 259), (181, 260),
    (181, 262), (181, 263), (181, 264), (181, 266), (181, 267), (181, 268), (181, 269), (181,
    270), (181, 272), (181, 273), (181, 274), (181, 275)]

/-- The flag-pair coordinate page beginning at representative 8992. -/
def points8992 : Array (ℕ × ℕ) := #[(181, 276), (181, 277), (181, 278), (181, 279), (181, 280),
    (181, 281), (181, 282), (181, 283), (181, 284), (181, 285), (181, 286), (181, 287), (181,
    288), (181, 289), (181, 290), (181, 291), (181, 292), (181, 293), (181, 294), (181, 316),
    (181, 318), (181, 319), (181, 320), (181, 321), (181, 322), (181, 325), (181, 326), (181,
    327), (181, 329), (181, 330), (181, 331), (181, 332)]

/-- The flag-pair coordinate page beginning at representative 9024. -/
def points9024 : Array (ℕ × ℕ) := #[(181, 333), (181, 334), (181, 337), (181, 338), (186, 186),
    (186, 187), (186, 190), (186, 191), (186, 192), (186, 195), (186, 196), (186, 197), (186,
    199), (186, 200), (186, 202), (186, 203), (186, 204), (186, 205), (186, 206), (186, 208),
    (186, 209), (186, 210), (186, 212), (186, 213), (186, 214), (186, 234), (186, 236), (186,
    237), (186, 238), (186, 239), (186, 240), (186, 243)]

/-- The flag-pair coordinate page beginning at representative 9056. -/
def points9056 : Array (ℕ × ℕ) := #[(186, 244), (186, 246), (186, 247), (186, 248), (186, 249),
    (186, 250), (186, 251), (186, 254), (186, 316), (186, 319), (186, 320), (186, 322), (186,
    326), (186, 327), (186, 330), (186, 331), (186, 332), (186, 334), (186, 338), (187, 187),
    (187, 188), (187, 190), (187, 191), (187, 192), (187, 194), (187, 195), (187, 196), (187,
    197), (187, 199), (187, 200), (187, 202), (187, 203)]

/-- The flag-pair coordinate page beginning at representative 9088. -/
def points9088 : Array (ℕ × ℕ) := #[(187, 204), (187, 205), (187, 206), (187, 208), (187, 209),
    (187, 210), (187, 212), (187, 213), (187, 214), (187, 215), (187, 216), (187, 217), (187,
    218), (187, 219), (187, 220), (187, 221), (187, 222), (187, 223), (187, 224), (187, 225),
    (187, 226), (187, 227), (187, 228), (187, 229), (187, 230), (187, 231), (187, 232), (187,
    233), (187, 234), (187, 235), (187, 236), (187, 237)]

/-- The flag-pair coordinate page beginning at representative 9120. -/
def points9120 : Array (ℕ × ℕ) := #[(187, 238), (187, 239), (187, 240), (187, 241), (187, 242),
    (187, 243), (187, 244), (187, 245), (187, 246), (187, 247), (187, 248), (187, 249), (187,
    250), (187, 251), (187, 252), (187, 253), (187, 254), (187, 295), (187, 296), (187, 298),
    (187, 299), (187, 301), (187, 302), (187, 304), (187, 305), (187, 306), (187, 308), (187,
    309), (187, 310), (187, 312), (187, 313), (187, 315)]

/-- The flag-pair coordinate page beginning at representative 9152. -/
def points9152 : Array (ℕ × ℕ) := #[(187, 316), (187, 317), (187, 319), (187, 320), (187, 322),
    (187, 323), (187, 324), (187, 326), (187, 327), (187, 328), (187, 330), (187, 331), (187,
    332), (187, 334), (187, 335), (187, 336), (187, 338), (190, 190), (190, 191), (190, 192),
    (190, 195), (190, 196), (190, 197), (190, 199), (190, 200), (190, 202), (190, 203), (190,
    204), (190, 205), (190, 206), (190, 208), (190, 209)]

/-- The flag-pair coordinate page beginning at representative 9184. -/
def points9184 : Array (ℕ × ℕ) := #[(190, 210), (190, 212), (190, 213), (190, 214), (190, 234),
    (190, 236), (190, 237), (190, 238), (190, 239), (190, 240), (190, 243), (190, 244), (190,
    246), (190, 247), (190, 248), (190, 249), (190, 250), (190, 251), (190, 254), (190, 316),
    (190, 319), (190, 320), (190, 322), (190, 326), (190, 327), (190, 330), (190, 331), (190,
    332), (190, 334), (190, 338), (191, 191), (191, 192)]

/-- The flag-pair coordinate page beginning at representative 9216. -/
def points9216 : Array (ℕ × ℕ) := #[(191, 195), (191, 196), (191, 197), (191, 199), (191, 200),
    (191, 202), (191, 203), (191, 204), (191, 205), (191, 206), (191, 208), (191, 209), (191,
    210), (191, 212), (191, 213), (191, 214), (191, 234), (191, 236), (191, 237), (191, 238),
    (191, 239), (191, 240), (191, 243), (191, 244), (191, 246), (191, 247), (191, 248), (191,
    249), (191, 250), (191, 251), (191, 254), (191, 316)]

/-- The flag-pair coordinate page beginning at representative 9248. -/
def points9248 : Array (ℕ × ℕ) := #[(191, 319), (191, 320), (191, 322), (191, 326), (191, 327),
    (191, 330), (191, 331), (191, 332), (191, 334), (191, 338), (192, 192), (192, 193), (192,
    195), (192, 196), (192, 197), (192, 198), (192, 199), (192, 200), (192, 201), (192, 202),
    (192, 203), (192, 204), (192, 205), (192, 206), (192, 207), (192, 208), (192, 209), (192,
    210), (192, 211), (192, 212), (192, 213), (192, 214)]

/-- The flag-pair coordinate page beginning at representative 9280. -/
def points9280 : Array (ℕ × ℕ) := #[(192, 234), (192, 236), (192, 237), (192, 238), (192, 239),
    (192, 240), (192, 243), (192, 244), (192, 246), (192, 247), (192, 248), (192, 249), (192,
    250), (192, 251), (192, 254), (192, 255), (192, 257), (192, 258), (192, 259), (192, 260),
    (192, 262), (192, 263), (192, 264), (192, 266), (192, 267), (192, 268), (192, 269), (192,
    270), (192, 272), (192, 273), (192, 274), (192, 275)]

/-- The flag-pair coordinate page beginning at representative 9312. -/
def points9312 : Array (ℕ × ℕ) := #[(192, 276), (192, 277), (192, 278), (192, 279), (192, 280),
    (192, 281), (192, 282), (192, 283), (192, 284), (192, 285), (192, 286), (192, 287), (192,
    288), (192, 289), (192, 290), (192, 291), (192, 292), (192, 293), (192, 294), (192, 316),
    (192, 318), (192, 319), (192, 320), (192, 321), (192, 322), (192, 325), (192, 326), (192,
    327), (192, 329), (192, 330), (192, 331), (192, 332)]

/-- The flag-pair coordinate page beginning at representative 9344. -/
def points9344 : Array (ℕ × ℕ) := #[(192, 333), (192, 334), (192, 337), (192, 338), (195, 195),
    (195, 196), (195, 197), (195, 199), (195, 200), (195, 202), (195, 203), (195, 204), (195,
    205), (195, 206), (195, 208), (195, 209), (195, 210), (195, 212), (195, 213), (195, 214),
    (195, 234), (195, 236), (195, 237), (195, 238), (195, 239), (195, 240), (195, 243), (195,
    244), (195, 246), (195, 247), (195, 248), (195, 249)]

/-- The flag-pair coordinate page beginning at representative 9376. -/
def points9376 : Array (ℕ × ℕ) := #[(195, 250), (195, 251), (195, 254), (195, 316), (195, 319),
    (195, 320), (195, 322), (195, 326), (195, 327), (195, 330), (195, 331), (195, 332), (195,
    334), (195, 338), (196, 196), (196, 197), (196, 199), (196, 200), (196, 202), (196, 203),
    (196, 204), (196, 205), (196, 206), (196, 208), (196, 209), (196, 210), (196, 212), (196,
    213), (196, 214), (196, 215), (196, 216), (196, 217)]

/-- The flag-pair coordinate page beginning at representative 9408. -/
def points9408 : Array (ℕ × ℕ) := #[(196, 218), (196, 219), (196, 220), (196, 221), (196, 222),
    (196, 223), (196, 224), (196, 225), (196, 226), (196, 227), (196, 228), (196, 229), (196,
    230), (196, 231), (196, 232), (196, 233), (196, 234), (196, 235), (196, 236), (196, 237),
    (196, 238), (196, 239), (196, 240), (196, 241), (196, 242), (196, 243), (196, 244), (196,
    245), (196, 246), (196, 247), (196, 248), (196, 249)]

/-- The flag-pair coordinate page beginning at representative 9440. -/
def points9440 : Array (ℕ × ℕ) := #[(196, 250), (196, 251), (196, 252), (196, 253), (196, 254),
    (196, 295), (196, 296), (196, 298), (196, 299), (196, 301), (196, 302), (196, 304), (196,
    305), (196, 306), (196, 308), (196, 309), (196, 310), (196, 312), (196, 313), (196, 315),
    (196, 316), (196, 317), (196, 319), (196, 320), (196, 322), (196, 323), (196, 324), (196,
    326), (196, 327), (196, 328), (196, 330), (196, 331)]

/-- The flag-pair coordinate page beginning at representative 9472. -/
def points9472 : Array (ℕ × ℕ) := #[(196, 332), (196, 334), (196, 335), (196, 336), (196, 338),
    (197, 197), (197, 198), (197, 199), (197, 200), (197, 201), (197, 202), (197, 203), (197,
    204), (197, 205), (197, 206), (197, 207), (197, 208), (197, 209), (197, 210), (197, 211),
    (197, 212), (197, 213), (197, 214), (197, 215), (197, 217), (197, 218), (197, 219), (197,
    220), (197, 221), (197, 222), (197, 223), (197, 224)]

/-- The flag-pair coordinate page beginning at representative 9504. -/
def points9504 : Array (ℕ × ℕ) := #[(197, 225), (197, 226), (197, 227), (197, 228), (197, 229),
    (197, 230), (197, 231), (197, 232), (197, 233), (197, 234), (197, 235), (197, 236), (197,
    237), (197, 238), (197, 239), (197, 240), (197, 241), (197, 242), (197, 243), (197, 244),
    (197, 245), (197, 246), (197, 247), (197, 248), (197, 249), (197, 250), (197, 251), (197,
    252), (197, 253), (197, 254), (197, 256), (197, 258)]

/-- The flag-pair coordinate page beginning at representative 9536. -/
def points9536 : Array (ℕ × ℕ) := #[(197, 259), (197, 260), (197, 261), (197, 262), (197, 263),
    (197, 264), (197, 265), (197, 266), (197, 267), (197, 268), (197, 269), (197, 270), (197,
    271), (197, 272), (197, 273), (197, 274), (197, 275), (197, 276), (197, 277), (197, 278),
    (197, 279), (197, 280), (197, 281), (197, 282), (197, 283), (197, 284), (197, 285), (197,
    286), (197, 287), (197, 288), (197, 289), (197, 290)]

/-- The flag-pair coordinate page beginning at representative 9568. -/
def points9568 : Array (ℕ × ℕ) := #[(197, 291), (197, 292), (197, 293), (197, 294), (197, 295),
    (197, 296), (197, 297), (197, 298), (197, 299), (197, 300), (197, 301), (197, 302), (197,
    303), (197, 304), (197, 305), (197, 306), (197, 307), (197, 308), (197, 309), (197, 310),
    (197, 311), (197, 312), (197, 313), (197, 314), (197, 315), (197, 316), (197, 317), (197,
    318), (197, 319), (197, 320), (197, 321), (197, 322)]

/-- The flag-pair coordinate page beginning at representative 9600. -/
def points9600 : Array (ℕ × ℕ) := #[(197, 323), (197, 324), (197, 325), (197, 326), (197, 327),
    (197, 328), (197, 329), (197, 330), (197, 331), (197, 332), (197, 333), (197, 334), (197,
    335), (197, 336), (197, 337), (197, 338), (199, 199), (199, 200), (199, 202), (199, 203),
    (199, 204), (199, 205), (199, 206), (199, 208), (199, 209), (199, 210), (199, 212), (199,
    213), (199, 214), (199, 218), (199, 219), (199, 220)]

/-- The flag-pair coordinate page beginning at representative 9632. -/
def points9632 : Array (ℕ × ℕ) := #[(199, 221), (199, 222), (199, 223), (199, 224), (199, 225),
    (199, 226), (199, 227), (199, 228), (199, 229), (199, 230), (199, 231), (199, 232), (199,
    233), (199, 234), (199, 235), (199, 236), (199, 237), (199, 238), (199, 239), (199, 240),
    (199, 241), (199, 242), (199, 243), (199, 244), (199, 245), (199, 246), (199, 247), (199,
    248), (199, 249), (199, 250), (199, 251), (199, 252)]

/-- The flag-pair coordinate page beginning at representative 9664. -/
def points9664 : Array (ℕ × ℕ) := #[(199, 253), (199, 254), (199, 295), (199, 296), (199, 298),
    (199, 299), (199, 301), (199, 302), (199, 304), (199, 305), (199, 306), (199, 308), (199,
    309), (199, 310), (199, 312), (199, 313), (199, 315), (199, 316), (199, 317), (199, 319),
    (199, 320), (199, 322), (199, 323), (199, 324), (199, 326), (199, 327), (199, 328), (199,
    330), (199, 331), (199, 332), (199, 334), (199, 335)]

/-- The flag-pair coordinate page beginning at representative 9696. -/
def points9696 : Array (ℕ × ℕ) := #[(199, 336), (199, 338), (200, 200), (200, 201), (200, 202),
    (200, 203), (200, 204), (200, 205), (200, 206), (200, 207), (200, 208), (200, 209), (200,
    210), (200, 211), (200, 212), (200, 213), (200, 214), (200, 219), (200, 220), (200, 221),
    (200, 222), (200, 223), (200, 224), (200, 225), (200, 226), (200, 227), (200, 228), (200,
    229), (200, 230), (200, 231), (200, 232), (200, 233)]

/-- The flag-pair coordinate page beginning at representative 9728. -/
def points9728 : Array (ℕ × ℕ) := #[(200, 234), (200, 235), (200, 236), (200, 237), (200, 238),
    (200, 239), (200, 240), (200, 241), (200, 242), (200, 243), (200, 244), (200, 245), (200,
    246), (200, 247), (200, 248), (200, 249), (200, 250), (200, 251), (200, 252), (200, 253),
    (200, 254), (200, 259), (200, 261), (200, 262), (200, 263), (200, 264), (200, 265), (200,
    266), (200, 267), (200, 268), (200, 269), (200, 270)]

/-- The flag-pair coordinate page beginning at representative 9760. -/
def points9760 : Array (ℕ × ℕ) := #[(200, 271), (200, 272), (200, 273), (200, 274), (200, 275),
    (200, 276), (200, 277), (200, 278), (200, 279), (200, 280), (200, 281), (200, 282), (200,
    283), (200, 284), (200, 285), (200, 286), (200, 287), (200, 288), (200, 289), (200, 290),
    (200, 291), (200, 292), (200, 293), (200, 294), (200, 295), (200, 296), (200, 297), (200,
    298), (200, 299), (200, 300), (200, 301), (200, 302)]

/-- The flag-pair coordinate page beginning at representative 9792. -/
def points9792 : Array (ℕ × ℕ) := #[(200, 303), (200, 304), (200, 305), (200, 306), (200, 307),
    (200, 308), (200, 309), (200, 310), (200, 311), (200, 312), (200, 313), (200, 314), (200,
    315), (200, 316), (200, 317), (200, 318), (200, 319), (200, 320), (200, 321), (200, 322),
    (200, 323), (200, 324), (200, 325), (200, 326), (200, 327), (200, 328), (200, 329), (200,
    330), (200, 331), (200, 332), (200, 333), (200, 334)]

/-- The flag-pair coordinate page beginning at representative 9824. -/
def points9824 : Array (ℕ × ℕ) := #[(200, 335), (200, 336), (200, 337), (200, 338), (202, 202),
    (202, 203), (202, 204), (202, 205), (202, 206), (202, 208), (202, 209), (202, 210), (202,
    212), (202, 213), (202, 214), (202, 220), (202, 222), (202, 223), (202, 224), (202, 225),
    (202, 226), (202, 227), (202, 228), (202, 229), (202, 230), (202, 231), (202, 232), (202,
    233), (202, 234), (202, 235), (202, 236), (202, 237)]

/-- The flag-pair coordinate page beginning at representative 9856. -/
def points9856 : Array (ℕ × ℕ) := #[(202, 238), (202, 239), (202, 240), (202, 241), (202, 242),
    (202, 243), (202, 244), (202, 245), (202, 246), (202, 247), (202, 248), (202, 249), (202,
    250), (202, 251), (202, 252), (202, 253), (202, 254), (202, 295), (202, 296), (202, 298),
    (202, 299), (202, 301), (202, 302), (202, 304), (202, 305), (202, 306), (202, 308), (202,
    309), (202, 310), (202, 312), (202, 313), (202, 315)]

/-- The flag-pair coordinate page beginning at representative 9888. -/
def points9888 : Array (ℕ × ℕ) := #[(202, 316), (202, 317), (202, 319), (202, 320), (202, 322),
    (202, 323), (202, 324), (202, 326), (202, 327), (202, 328), (202, 330), (202, 331), (202,
    332), (202, 334), (202, 335), (202, 336), (202, 338), (203, 203), (203, 204), (203, 205),
    (203, 206), (203, 208), (203, 209), (203, 210), (203, 212), (203, 213), (203, 214), (203,
    220), (203, 223), (203, 224), (203, 225), (203, 226)]

/-- The flag-pair coordinate page beginning at representative 9920. -/
def points9920 : Array (ℕ × ℕ) := #[(203, 227), (203, 228), (203, 229), (203, 230), (203, 231),
    (203, 232), (203, 233), (203, 234), (203, 235), (203, 236), (203, 237), (203, 238), (203,
    239), (203, 240), (203, 241), (203, 242), (203, 243), (203, 244), (203, 245), (203, 246),
    (203, 247), (203, 248), (203, 249), (203, 250), (203, 251), (203, 252), (203, 253), (203,
    254), (203, 295), (203, 296), (203, 298), (203, 299)]

/-- The flag-pair coordinate page beginning at representative 9952. -/
def points9952 : Array (ℕ × ℕ) := #[(203, 301), (203, 302), (203, 304), (203, 305), (203, 306),
    (203, 308), (203, 309), (203, 310), (203, 312), (203, 313), (203, 315), (203, 316), (203,
    317), (203, 319), (203, 320), (203, 322), (203, 323), (203, 324), (203, 326), (203, 327),
    (203, 328), (203, 330), (203, 331), (203, 332), (203, 334), (203, 335), (203, 336), (203,
    338), (204, 204), (204, 205), (204, 206), (204, 208)]

/-- The flag-pair coordinate page beginning at representative 9984. -/
def points9984 : Array (ℕ × ℕ) := #[(204, 209), (204, 210), (204, 212), (204, 213), (204, 214),
    (204, 223), (204, 224), (204, 225), (204, 226), (204, 227), (204, 228), (204, 229), (204,
    230), (204, 231), (204, 232), (204, 233), (204, 234), (204, 235), (204, 236), (204, 237),
    (204, 238), (204, 239), (204, 240), (204, 241), (204, 242), (204, 243), (204, 244), (204,
    245), (204, 246), (204, 247), (204, 248), (204, 249)]

/-- The flag-pair coordinate page beginning at representative 10016. -/
def points10016 : Array (ℕ × ℕ) := #[(204, 250), (204, 251), (204, 252), (204, 253), (204, 254),
    (204, 295), (204, 296), (204, 298), (204, 299), (204, 301), (204, 302), (204, 304), (204,
    305), (204, 306), (204, 308), (204, 309), (204, 310), (204, 312), (204, 313), (204, 315),
    (204, 316), (204, 317), (204, 319), (204, 320), (204, 322), (204, 323), (204, 324), (204,
    326), (204, 327), (204, 328), (204, 330), (204, 331)]

/-- The flag-pair coordinate page beginning at representative 10048. -/
def points10048 : Array (ℕ × ℕ) := #[(204, 332), (204, 334), (204, 335), (204, 336), (204, 338),
    (205, 205), (205, 206), (205, 208), (205, 209), (205, 210), (205, 212), (205, 213), (205,
    214), (205, 224), (205, 225), (205, 226), (205, 227), (205, 228), (205, 229), (205, 230),
    (205, 231), (205, 232), (205, 233), (205, 234), (205, 235), (205, 236), (205, 237), (205,
    238), (205, 239), (205, 240), (205, 241), (205, 242)]

/-- The flag-pair coordinate page beginning at representative 10080. -/
def points10080 : Array (ℕ × ℕ) := #[(205, 243), (205, 244), (205, 245), (205, 246), (205, 247),
    (205, 248), (205, 249), (205, 250), (205, 251), (205, 252), (205, 253), (205, 254), (205,
    295), (205, 296), (205, 298), (205, 299), (205, 301), (205, 302), (205, 304), (205, 305),
    (205, 306), (205, 308), (205, 309), (205, 310), (205, 312), (205, 313), (205, 315), (205,
    316), (205, 317), (205, 319), (205, 320), (205, 322)]

/-- The flag-pair coordinate page beginning at representative 10112. -/
def points10112 : Array (ℕ × ℕ) := #[(205, 323), (205, 324), (205, 326), (205, 327), (205, 328),
    (205, 330), (205, 331), (205, 332), (205, 334), (205, 335), (205, 336), (205, 338), (206,
    206), (206, 207), (206, 208), (206, 209), (206, 210), (206, 211), (206, 212), (206, 213),
    (206, 214), (206, 224), (206, 226), (206, 227), (206, 228), (206, 229), (206, 230), (206,
    231), (206, 232), (206, 233), (206, 234), (206, 235)]

/-- The flag-pair coordinate page beginning at representative 10144. -/
def points10144 : Array (ℕ × ℕ) := #[(206, 236), (206, 237), (206, 238), (206, 239), (206, 240),
    (206, 241), (206, 242), (206, 243), (206, 244), (206, 245), (206, 246), (206, 247), (206,
    248), (206, 249), (206, 250), (206, 251), (206, 252), (206, 253), (206, 254), (206, 265),
    (206, 267), (206, 268), (206, 269), (206, 270), (206, 271), (206, 272), (206, 273), (206,
    274), (206, 275), (206, 276), (206, 277), (206, 278)]

/-- The flag-pair coordinate page beginning at representative 10176. -/
def points10176 : Array (ℕ × ℕ) := #[(206, 279), (206, 280), (206, 281), (206, 282), (206, 283),
    (206, 284), (206, 285), (206, 286), (206, 287), (206, 288), (206, 289), (206, 290), (206,
    291), (206, 292), (206, 293), (206, 294), (206, 295), (206, 296), (206, 297), (206, 298),
    (206, 299), (206, 300), (206, 301), (206, 302), (206, 303), (206, 304), (206, 305), (206,
    306), (206, 307), (206, 308), (206, 309), (206, 310)]

/-- The flag-pair coordinate page beginning at representative 10208. -/
def points10208 : Array (ℕ × ℕ) := #[(206, 311), (206, 312), (206, 313), (206, 314), (206, 315),
    (206, 316), (206, 317), (206, 318), (206, 319), (206, 320), (206, 321), (206, 322), (206,
    323), (206, 324), (206, 325), (206, 326), (206, 327), (206, 328), (206, 329), (206, 330),
    (206, 331), (206, 332), (206, 333), (206, 334), (206, 335), (206, 336), (206, 337), (206,
    338), (208, 208), (208, 209), (208, 210), (208, 212)]

/-- The flag-pair coordinate page beginning at representative 10240. -/
def points10240 : Array (ℕ × ℕ) := #[(208, 213), (208, 214), (208, 227), (208, 228), (208, 229),
    (208, 230), (208, 231), (208, 232), (208, 233), (208, 234), (208, 235), (208, 236), (208,
    237), (208, 238), (208, 239), (208, 240), (208, 241), (208, 242), (208, 243), (208, 244),
    (208, 245), (208, 246), (208, 247), (208, 248), (208, 249), (208, 250), (208, 251), (208,
    252), (208, 253), (208, 254), (208, 295), (208, 296)]

/-- The flag-pair coordinate page beginning at representative 10272. -/
def points10272 : Array (ℕ × ℕ) := #[(208, 298), (208, 299), (208, 301), (208, 302), (208, 304),
    (208, 305), (208, 306), (208, 308), (208, 309), (208, 310), (208, 312), (208, 313), (208,
    315), (208, 316), (208, 317), (208, 319), (208, 320), (208, 322), (208, 323), (208, 324),
    (208, 326), (208, 327), (208, 328), (208, 330), (208, 331), (208, 332), (208, 334), (208,
    335), (208, 336), (208, 338), (209, 209), (209, 210)]

/-- The flag-pair coordinate page beginning at representative 10304. -/
def points10304 : Array (ℕ × ℕ) := #[(209, 212), (209, 213), (209, 214), (209, 228), (209, 229),
    (209, 230), (209, 231), (209, 232), (209, 233), (209, 234), (209, 235), (209, 236), (209,
    237), (209, 238), (209, 239), (209, 240), (209, 241), (209, 242), (209, 243), (209, 244),
    (209, 245), (209, 246), (209, 247), (209, 248), (209, 249), (209, 250), (209, 251), (209,
    252), (209, 253), (209, 254), (209, 295), (209, 296)]

/-- The flag-pair coordinate page beginning at representative 10336. -/
def points10336 : Array (ℕ × ℕ) := #[(209, 298), (209, 299), (209, 301), (209, 302), (209, 304),
    (209, 305), (209, 306), (209, 308), (209, 309), (209, 310), (209, 312), (209, 313), (209,
    315), (209, 316), (209, 317), (209, 319), (209, 320), (209, 322), (209, 323), (209, 324),
    (209, 326), (209, 327), (209, 328), (209, 330), (209, 331), (209, 332), (209, 334), (209,
    335), (209, 336), (209, 338), (210, 210), (210, 211)]

/-- The flag-pair coordinate page beginning at representative 10368. -/
def points10368 : Array (ℕ × ℕ) := #[(210, 212), (210, 213), (210, 214), (210, 229), (210, 230),
    (210, 231), (210, 232), (210, 233), (210, 234), (210, 235), (210, 236), (210, 237), (210,
    238), (210, 239), (210, 240), (210, 241), (210, 242), (210, 243), (210, 244), (210, 245),
    (210, 246), (210, 247), (210, 248), (210, 249), (210, 250), (210, 251), (210, 252), (210,
    253), (210, 254), (210, 269), (210, 271), (210, 272)]

/-- The flag-pair coordinate page beginning at representative 10400. -/
def points10400 : Array (ℕ × ℕ) := #[(210, 273), (210, 274), (210, 275), (210, 276), (210, 277),
    (210, 278), (210, 279), (210, 280), (210, 281), (210, 282), (210, 283), (210, 284), (210,
    285), (210, 286), (210, 287), (210, 288), (210, 289), (210, 290), (210, 291), (210, 292),
    (210, 293), (210, 294), (210, 295), (210, 296), (210, 297), (210, 298), (210, 299), (210,
    300), (210, 301), (210, 302), (210, 303), (210, 304)]

/-- The flag-pair coordinate page beginning at representative 10432. -/
def points10432 : Array (ℕ × ℕ) := #[(210, 305), (210, 306), (210, 307), (210, 308), (210, 309),
    (210, 310), (210, 311), (210, 312), (210, 313), (210, 314), (210, 315), (210, 316), (210,
    317), (210, 318), (210, 319), (210, 320), (210, 321), (210, 322), (210, 323), (210, 324),
    (210, 325), (210, 326), (210, 327), (210, 328), (210, 329), (210, 330), (210, 331), (210,
    332), (210, 333), (210, 334), (210, 335), (210, 336)]

/-- The flag-pair coordinate page beginning at representative 10464. -/
def points10464 : Array (ℕ × ℕ) := #[(210, 337), (210, 338), (212, 212), (212, 213), (212, 214),
    (212, 230), (212, 232), (212, 233), (212, 234), (212, 235), (212, 236), (212, 237), (212,
    238), (212, 239), (212, 240), (212, 241), (212, 242), (212, 243), (212, 244), (212, 245),
    (212, 246), (212, 247), (212, 248), (212, 249), (212, 250), (212, 251), (212, 252), (212,
    253), (212, 254), (212, 295), (212, 296), (212, 298)]

/-- The flag-pair coordinate page beginning at representative 10496. -/
def points10496 : Array (ℕ × ℕ) := #[(212, 299), (212, 301), (212, 302), (212, 304), (212, 305),
    (212, 306), (212, 308), (212, 309), (212, 310), (212, 312), (212, 313), (212, 315), (212,
    316), (212, 317), (212, 319), (212, 320), (212, 322), (212, 323), (212, 324), (212, 326),
    (212, 327), (212, 328), (212, 330), (212, 331), (212, 332), (212, 334), (212, 335), (212,
    336), (212, 338), (213, 213), (213, 214), (213, 230)]

/-- The flag-pair coordinate page beginning at representative 10528. -/
def points10528 : Array (ℕ × ℕ) := #[(213, 233), (213, 234), (213, 235), (213, 236), (213, 237),
    (213, 238), (213, 239), (213, 240), (213, 241), (213, 242), (213, 243), (213, 244), (213,
    245), (213, 246), (213, 247), (213, 248), (213, 249), (213, 250), (213, 251), (213, 252),
    (213, 253), (213, 254), (213, 295), (213, 296), (213, 298), (213, 299), (213, 301), (213,
    302), (213, 304), (213, 305), (213, 306), (213, 308)]

/-- The flag-pair coordinate page beginning at representative 10560. -/
def points10560 : Array (ℕ × ℕ) := #[(213, 309), (213, 310), (213, 312), (213, 313), (213, 315),
    (213, 316), (213, 317), (213, 319), (213, 320), (213, 322), (213, 323), (213, 324), (213,
    326), (213, 327), (213, 328), (213, 330), (213, 331), (213, 332), (213, 334), (213, 335),
    (213, 336), (213, 338), (214, 214), (214, 233), (214, 234), (214, 235), (214, 236), (214,
    237), (214, 238), (214, 239), (214, 240), (214, 241)]

/-- The flag-pair coordinate page beginning at representative 10592. -/
def points10592 : Array (ℕ × ℕ) := #[(214, 242), (214, 243), (214, 244), (214, 245), (214, 246),
    (214, 247), (214, 248), (214, 249), (214, 250), (214, 251), (214, 252), (214, 253), (214,
    254), (214, 295), (214, 296), (214, 298), (214, 299), (214, 301), (214, 302), (214, 304),
    (214, 305), (214, 306), (214, 308), (214, 309), (214, 310), (214, 312), (214, 313), (214,
    315), (214, 316), (214, 317), (214, 319), (214, 320)]

/-- The flag-pair coordinate page beginning at representative 10624. -/
def points10624 : Array (ℕ × ℕ) := #[(214, 322), (214, 323), (214, 324), (214, 326), (214, 327),
    (214, 328), (214, 330), (214, 331), (214, 332), (214, 334), (214, 335), (214, 336), (214,
    338), (234, 234), (234, 235), (234, 236), (234, 237), (234, 238), (234, 239), (234, 240),
    (234, 241), (234, 242), (234, 243), (234, 244), (234, 245), (234, 246), (234, 247), (234,
    248), (234, 249), (234, 250), (234, 251), (234, 252)]

/-- The flag-pair coordinate page beginning at representative 10656. -/
def points10656 : Array (ℕ × ℕ) := #[(234, 253), (234, 254), (234, 274), (234, 275), (234, 276),
    (234, 277), (234, 278), (234, 279), (234, 280), (234, 281), (234, 282), (234, 283), (234,
    284), (234, 285), (234, 286), (234, 287), (234, 288), (234, 289), (234, 290), (234, 291),
    (234, 292), (234, 293), (234, 294), (234, 295), (234, 297), (234, 298), (234, 299), (234,
    300), (234, 301), (234, 302), (234, 303), (234, 304)]

/-- The flag-pair coordinate page beginning at representative 10688. -/
def points10688 : Array (ℕ × ℕ) := #[(234, 305), (234, 306), (234, 307), (234, 308), (234, 309),
    (234, 310), (234, 311), (234, 312), (234, 313), (234, 314), (234, 315), (234, 316), (234,
    317), (234, 318), (234, 319), (234, 320), (234, 321), (234, 322), (234, 323), (234, 324),
    (234, 325), (234, 326), (234, 327), (234, 328), (234, 329), (234, 330), (234, 331), (234,
    332), (234, 333), (234, 334), (234, 335), (234, 336)]

/-- The flag-pair coordinate page beginning at representative 10720. -/
def points10720 : Array (ℕ × ℕ) := #[(234, 337), (234, 338), (236, 236), (236, 237), (236, 238),
    (236, 239), (236, 240), (236, 243), (236, 244), (236, 246), (236, 247), (236, 248), (236,
    249), (236, 250), (236, 251), (236, 254), (236, 275), (236, 277), (236, 278), (236, 279),
    (236, 280), (236, 281), (236, 282), (236, 283), (236, 284), (236, 285), (236, 286), (236,
    287), (236, 288), (236, 289), (236, 290), (236, 291)]

/-- The flag-pair coordinate page beginning at representative 10752. -/
def points10752 : Array (ℕ × ℕ) := #[(236, 292), (236, 293), (236, 294), (236, 316), (236, 318),
    (236, 319), (236, 320), (236, 321), (236, 322), (236, 325), (236, 326), (236, 327), (236,
    329), (236, 330), (236, 331), (236, 332), (236, 333), (236, 334), (236, 337), (236, 338),
    (237, 237), (237, 238), (237, 239), (237, 240), (237, 243), (237, 244), (237, 246), (237,
    247), (237, 248), (237, 249), (237, 250), (237, 251)]

/-- The flag-pair coordinate page beginning at representative 10784. -/
def points10784 : Array (ℕ × ℕ) := #[(237, 254), (237, 277), (237, 278), (237, 279), (237, 280),
    (237, 281), (237, 282), (237, 283), (237, 284), (237, 285), (237, 286), (237, 287), (237,
    288), (237, 289), (237, 290), (237, 291), (237, 292), (237, 293), (237, 294), (237, 316),
    (237, 318), (237, 319), (237, 320), (237, 321), (237, 322), (237, 325), (237, 326), (237,
    327), (237, 329), (237, 330), (237, 331), (237, 332)]

/-- The flag-pair coordinate page beginning at representative 10816. -/
def points10816 : Array (ℕ × ℕ) := #[(237, 333), (237, 334), (237, 337), (237, 338), (238, 238),
    (238, 239), (238, 240), (238, 243), (238, 244), (238, 246), (238, 247), (238, 248), (238,
    249), (238, 250), (238, 251), (238, 254), (238, 278), (238, 279), (238, 280), (238, 281),
    (238, 282), (238, 283), (238, 284), (238, 285), (238, 286), (238, 287), (238, 288), (238,
    289), (238, 290), (238, 291), (238, 292), (238, 293)]

/-- The flag-pair coordinate page beginning at representative 10848. -/
def points10848 : Array (ℕ × ℕ) := #[(238, 294), (238, 316), (238, 318), (238, 319), (238, 320),
    (238, 321), (238, 322), (238, 325), (238, 326), (238, 327), (238, 329), (238, 330), (238,
    331), (238, 332), (238, 333), (238, 334), (238, 337), (238, 338), (239, 239), (239, 240),
    (239, 241), (239, 242), (239, 243), (239, 244), (239, 245), (239, 246), (239, 247), (239,
    248), (239, 249), (239, 250), (239, 251), (239, 252)]

/-- The flag-pair coordinate page beginning at representative 10880. -/
def points10880 : Array (ℕ × ℕ) := #[(239, 253), (239, 254), (239, 278), (239, 280), (239, 281),
    (239, 282), (239, 283), (239, 284), (239, 285), (239, 286), (239, 287), (239, 288), (239,
    289), (239, 290), (239, 291), (239, 292), (239, 293), (239, 294), (239, 300), (239, 302),
    (239, 303), (239, 304), (239, 305), (239, 306), (239, 307), (239, 308), (239, 309), (239,
    310), (239, 311), (239, 312), (239, 313), (239, 314)]

/-- The flag-pair coordinate page beginning at representative 10912. -/
def points10912 : Array (ℕ × ℕ) := #[(239, 315), (239, 316), (239, 317), (239, 318), (239, 319),
    (239, 320), (239, 321), (239, 322), (239, 323), (239, 324), (239, 325), (239, 326), (239,
    327), (239, 328), (239, 329), (239, 330), (239, 331), (239, 332), (239, 333), (239, 334),
    (239, 335), (239, 336), (239, 337), (239, 338), (240, 240), (240, 242), (240, 243), (240,
    244), (240, 245), (240, 246), (240, 247), (240, 248)]

/-- The flag-pair coordinate page beginning at representative 10944. -/
def points10944 : Array (ℕ × ℕ) := #[(240, 249), (240, 250), (240, 251), (240, 252), (240, 253),
    (240, 254), (240, 280), (240, 282), (240, 283), (240, 284), (240, 285), (240, 286), (240,
    287), (240, 288), (240, 289), (240, 290), (240, 291), (240, 292), (240, 293), (240, 294),
    (240, 303), (240, 304), (240, 305), (240, 306), (240, 307), (240, 308), (240, 309), (240,
    310), (240, 311), (240, 312), (240, 313), (240, 314)]

/-- The flag-pair coordinate page beginning at representative 10976. -/
def points10976 : Array (ℕ × ℕ) := #[(240, 315), (240, 316), (240, 317), (240, 318), (240, 319),
    (240, 320), (240, 321), (240, 322), (240, 323), (240, 324), (240, 325), (240, 326), (240,
    327), (240, 328), (240, 329), (240, 330), (240, 331), (240, 332), (240, 333), (240, 334),
    (240, 335), (240, 336), (240, 337), (240, 338), (243, 243), (243, 244), (243, 246), (243,
    247), (243, 248), (243, 249), (243, 250), (243, 251)]

/-- The flag-pair coordinate page beginning at representative 11008. -/
def points11008 : Array (ℕ × ℕ) := #[(243, 254), (243, 283), (243, 284), (243, 285), (243, 286),
    (243, 287), (243, 288), (243, 289), (243, 290), (243, 291), (243, 292), (243, 293), (243,
    294), (243, 316), (243, 318), (243, 319), (243, 320), (243, 321), (243, 322), (243, 325),
    (243, 326), (243, 327), (243, 329), (243, 330), (243, 331), (243, 332), (243, 333), (243,
    334), (243, 337), (243, 338), (244, 244), (244, 245)]

/-- The flag-pair coordinate page beginning at representative 11040. -/
def points11040 : Array (ℕ × ℕ) := #[(244, 246), (244, 247), (244, 248), (244, 249), (244, 250),
    (244, 251), (244, 252), (244, 253), (244, 254), (244, 284), (244, 285), (244, 286), (244,
    287), (244, 288), (244, 289), (244, 290), (244, 291), (244, 292), (244, 293), (244, 294),
    (244, 305), (244, 307), (244, 308), (244, 309), (244, 310), (244, 311), (244, 312), (244,
    313), (244, 314), (244, 315), (244, 316), (244, 317)]

/-- The flag-pair coordinate page beginning at representative 11072. -/
def points11072 : Array (ℕ × ℕ) := #[(244, 318), (244, 319), (244, 320), (244, 321), (244, 322),
    (244, 323), (244, 324), (244, 325), (244, 326), (244, 327), (244, 328), (244, 329), (244,
    330), (244, 331), (244, 332), (244, 333), (244, 334), (244, 335), (244, 336), (244, 337),
    (244, 338), (246, 246), (246, 247), (246, 248), (246, 249), (246, 250), (246, 251), (246,
    254), (246, 285), (246, 287), (246, 288), (246, 289)]

/-- The flag-pair coordinate page beginning at representative 11104. -/
def points11104 : Array (ℕ × ℕ) := #[(246, 290), (246, 291), (246, 292), (246, 293), (246, 294),
    (246, 316), (246, 318), (246, 319), (246, 320), (246, 321), (246, 322), (246, 325), (246,
    326), (246, 327), (246, 329), (246, 330), (246, 331), (246, 332), (246, 333), (246, 334),
    (246, 337), (246, 338), (247, 247), (247, 248), (247, 249), (247, 250), (247, 251), (247,
    254), (247, 287), (247, 288), (247, 289), (247, 290)]

/-- The flag-pair coordinate page beginning at representative 11136. -/
def points11136 : Array (ℕ × ℕ) := #[(247, 291), (247, 292), (247, 293), (247, 294), (247, 316),
    (247, 318), (247, 319), (247, 320), (247, 321), (247, 322), (247, 325), (247, 326), (247,
    327), (247, 329), (247, 330), (247, 331), (247, 332), (247, 333), (247, 334), (247, 337),
    (247, 338), (248, 248), (248, 249), (248, 250), (248, 251), (248, 254), (248, 288), (248,
    289), (248, 290), (248, 291), (248, 292), (248, 293)]

/-- The flag-pair coordinate page beginning at representative 11168. -/
def points11168 : Array (ℕ × ℕ) := #[(248, 294), (248, 316), (248, 318), (248, 319), (248, 320),
    (248, 321), (248, 322), (248, 325), (248, 326), (248, 327), (248, 329), (248, 330), (248,
    331), (248, 332), (248, 333), (248, 334), (248, 337), (248, 338), (249, 249), (249, 250),
    (249, 251), (249, 254), (249, 289), (249, 290), (249, 291), (249, 292), (249, 293), (249,
    294), (249, 316), (249, 318), (249, 319), (249, 320)]

/-- The flag-pair coordinate page beginning at representative 11200. -/
def points11200 : Array (ℕ × ℕ) := #[(249, 321), (249, 322), (249, 325), (249, 326), (249, 327),
    (249, 329), (249, 330), (249, 331), (249, 332), (249, 333), (249, 334), (249, 337), (249,
    338), (250, 250), (250, 251), (250, 252), (250, 253), (250, 254), (250, 289), (250, 291),
    (250, 292), (250, 293), (250, 294), (250, 311), (250, 313), (250, 314), (250, 315), (250,
    316), (250, 317), (250, 318), (250, 319), (250, 320)]

/-- The flag-pair coordinate page beginning at representative 11232. -/
def points11232 : Array (ℕ × ℕ) := #[(250, 321), (250, 322), (250, 323), (250, 324), (250, 325),
    (250, 326), (250, 327), (250, 328), (250, 329), (250, 330), (250, 331), (250, 332), (250,
    333), (250, 334), (250, 335), (250, 336), (250, 337), (250, 338), (251, 251), (251, 253),
    (251, 254), (251, 291), (251, 293), (251, 294), (251, 314), (251, 315), (251, 316), (251,
    317), (251, 318), (251, 319), (251, 320), (251, 321)]

/-- The flag-pair coordinate page beginning at representative 11264. -/
def points11264 : Array (ℕ × ℕ) := #[(251, 322), (251, 323), (251, 324), (251, 325), (251, 326),
    (251, 327), (251, 328), (251, 329), (251, 330), (251, 331), (251, 332), (251, 333), (251,
    334), (251, 335), (251, 336), (251, 337), (251, 338), (254, 254), (254, 294), (254, 316),
    (254, 318), (254, 319), (254, 320), (254, 321), (254, 322), (254, 325), (254, 326), (254,
    327), (254, 329), (254, 330), (254, 331), (254, 332)]

/-- The flag-pair coordinate page beginning at representative 11296. -/
def points11296 : Array (ℕ × ℕ) := #[(254, 333), (254, 334), (254, 337), (254, 338), (316, 316),
    (316, 317), (316, 319), (316, 320), (316, 322), (316, 323), (316, 324), (316, 326), (316,
    327), (316, 328), (316, 330), (316, 331), (316, 332), (316, 334), (316, 335), (316, 336),
    (316, 338), (319, 319), (319, 320), (319, 322), (319, 326), (319, 327), (319, 330), (319,
    331), (319, 332), (319, 334), (319, 338), (320, 320)]

/-- The flag-pair coordinate page beginning at representative 11328. -/
def points11328 : Array (ℕ × ℕ) := #[(320, 321), (320, 322), (320, 325), (320, 326), (320, 327),
    (320, 329), (320, 330), (320, 331), (320, 332), (320, 333), (320, 334), (320, 337), (320,
    338), (322, 322), (322, 324), (322, 326), (322, 327), (322, 328), (322, 330), (322, 331),
    (322, 332), (322, 334), (322, 335), (322, 336), (322, 338), (326, 326), (326, 327), (326,
    330), (326, 331), (326, 332), (326, 334), (326, 338)]

/-- The flag-pair coordinate page beginning at representative 11360. -/
def points11360 : Array (ℕ × ℕ) := #[(327, 327), (327, 328), (327, 330), (327, 331), (327, 332),
    (327, 334), (327, 335), (327, 336), (327, 338), (330, 330), (330, 331), (330, 332), (330,
    334), (330, 338), (331, 331), (331, 332), (331, 334), (331, 338), (332, 332), (332, 333),
    (332, 334), (332, 337), (332, 338), (334, 334), (334, 336), (334, 338), (338, 338)]


/-- The flag-pair coordinates stored as pages of natural-number pairs. -/
def numericPages : Array (Array (ℕ × ℕ)) := #[points0000, points0032, points0064, points0096,
    points0128, points0160, points0192, points0224, points0256, points0288, points0320,
    points0352, points0384, points0416, points0448, points0480, points0512, points0544,
    points0576, points0608, points0640, points0672, points0704, points0736, points0768,
    points0800, points0832, points0864, points0896, points0928, points0960, points0992,
    points1024, points1056, points1088, points1120, points1152, points1184, points1216,
    points1248, points1280, points1312, points1344, points1376, points1408, points1440,
    points1472, points1504, points1536, points1568, points1600, points1632, points1664,
    points1696, points1728, points1760, points1792, points1824, points1856, points1888,
    points1920, points1952, points1984, points2016, points2048, points2080, points2112,
    points2144, points2176, points2208, points2240, points2272, points2304, points2336,
    points2368, points2400, points2432, points2464, points2496, points2528, points2560,
    points2592, points2624, points2656, points2688, points2720, points2752, points2784,
    points2816, points2848, points2880, points2912, points2944, points2976, points3008,
    points3040, points3072, points3104, points3136, points3168, points3200, points3232,
    points3264, points3296, points3328, points3360, points3392, points3424, points3456,
    points3488, points3520, points3552, points3584, points3616, points3648, points3680,
    points3712, points3744, points3776, points3808, points3840, points3872, points3904,
    points3936, points3968, points4000, points4032, points4064, points4096, points4128,
    points4160, points4192, points4224, points4256, points4288, points4320, points4352,
    points4384, points4416, points4448, points4480, points4512, points4544, points4576,
    points4608, points4640, points4672, points4704, points4736, points4768, points4800,
    points4832, points4864, points4896, points4928, points4960, points4992, points5024,
    points5056, points5088, points5120, points5152, points5184, points5216, points5248,
    points5280, points5312, points5344, points5376, points5408, points5440, points5472,
    points5504, points5536, points5568, points5600, points5632, points5664, points5696,
    points5728, points5760, points5792, points5824, points5856, points5888, points5920,
    points5952, points5984, points6016, points6048, points6080, points6112, points6144,
    points6176, points6208, points6240, points6272, points6304, points6336, points6368,
    points6400, points6432, points6464, points6496, points6528, points6560, points6592,
    points6624, points6656, points6688, points6720, points6752, points6784, points6816,
    points6848, points6880, points6912, points6944, points6976, points7008, points7040,
    points7072, points7104, points7136, points7168, points7200, points7232, points7264,
    points7296, points7328, points7360, points7392, points7424, points7456, points7488,
    points7520, points7552, points7584, points7616, points7648, points7680, points7712,
    points7744, points7776, points7808, points7840, points7872, points7904, points7936,
    points7968, points8000, points8032, points8064, points8096, points8128, points8160,
    points8192, points8224, points8256, points8288, points8320, points8352, points8384,
    points8416, points8448, points8480, points8512, points8544, points8576, points8608,
    points8640, points8672, points8704, points8736, points8768, points8800, points8832,
    points8864, points8896, points8928, points8960, points8992, points9024, points9056,
    points9088, points9120, points9152, points9184, points9216, points9248, points9280,
    points9312, points9344, points9376, points9408, points9440, points9472, points9504,
    points9536, points9568, points9600, points9632, points9664, points9696, points9728,
    points9760, points9792, points9824, points9856, points9888, points9920, points9952,
    points9984, points10016, points10048, points10080, points10112, points10144, points10176,
    points10208, points10240, points10272, points10304, points10336, points10368, points10400,
    points10432, points10464, points10496, points10528, points10560, points10592, points10624,
    points10656, points10688, points10720, points10752, points10784, points10816, points10848,
    points10880, points10912, points10944, points10976, points11008, points11040, points11072,
    points11104, points11136, points11168, points11200, points11232, points11264, points11296,
    points11328, points11360]


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 178 then (if q < 89 then (if q < 44 then (if q < 22 then (if q < 11 then (if q < 5
    then (if q < 2 then (if q < 1 then points0000 else points0032) else (if q < 3 then
    points0064 else (if q < 4 then points0096 else points0128))) else (if q < 8 then (if q < 6
    then points0160 else (if q < 7 then points0192 else points0224)) else (if q < 9 then
    points0256 else (if q < 10 then points0288 else points0320)))) else (if q < 16 then (if q <
    13 then (if q < 12 then points0352 else points0384) else (if q < 14 then points0416 else (if
    q < 15 then points0448 else points0480))) else (if q < 19 then (if q < 17 then points0512
    else (if q < 18 then points0544 else points0576)) else (if q < 20 then points0608 else (if q
    < 21 then points0640 else points0672))))) else (if q < 33 then (if q < 27 then (if q < 24
    then (if q < 23 then points0704 else points0736) else (if q < 25 then points0768 else (if q
    < 26 then points0800 else points0832))) else (if q < 30 then (if q < 28 then points0864 else
    (if q < 29 then points0896 else points0928)) else (if q < 31 then points0960 else (if q < 32
    then points0992 else points1024)))) else (if q < 38 then (if q < 35 then (if q < 34 then
    points1056 else points1088) else (if q < 36 then points1120 else (if q < 37 then points1152
    else points1184))) else (if q < 41 then (if q < 39 then points1216 else (if q < 40 then
    points1248 else points1280)) else (if q < 42 then points1312 else (if q < 43 then points1344
    else points1376)))))) else (if q < 66 then (if q < 55 then (if q < 49 then (if q < 46 then
    (if q < 45 then points1408 else points1440) else (if q < 47 then points1472 else (if q < 48
    then points1504 else points1536))) else (if q < 52 then (if q < 50 then points1568 else (if
    q < 51 then points1600 else points1632)) else (if q < 53 then points1664 else (if q < 54
    then points1696 else points1728)))) else (if q < 60 then (if q < 57 then (if q < 56 then
    points1760 else points1792) else (if q < 58 then points1824 else (if q < 59 then points1856
    else points1888))) else (if q < 63 then (if q < 61 then points1920 else (if q < 62 then
    points1952 else points1984)) else (if q < 64 then points2016 else (if q < 65 then points2048
    else points2080))))) else (if q < 77 then (if q < 71 then (if q < 68 then (if q < 67 then
    points2112 else points2144) else (if q < 69 then points2176 else (if q < 70 then points2208
    else points2240))) else (if q < 74 then (if q < 72 then points2272 else (if q < 73 then
    points2304 else points2336)) else (if q < 75 then points2368 else (if q < 76 then points2400
    else points2432)))) else (if q < 83 then (if q < 80 then (if q < 78 then points2464 else (if
    q < 79 then points2496 else points2528)) else (if q < 81 then points2560 else (if q < 82
    then points2592 else points2624))) else (if q < 86 then (if q < 84 then points2656 else (if
    q < 85 then points2688 else points2720)) else (if q < 87 then points2752 else (if q < 88
    then points2784 else points2816))))))) else (if q < 133 then (if q < 111 then (if q < 100
    then (if q < 94 then (if q < 91 then (if q < 90 then points2848 else points2880) else (if q
    < 92 then points2912 else (if q < 93 then points2944 else points2976))) else (if q < 97 then
    (if q < 95 then points3008 else (if q < 96 then points3040 else points3072)) else (if q < 98
    then points3104 else (if q < 99 then points3136 else points3168)))) else (if q < 105 then
    (if q < 102 then (if q < 101 then points3200 else points3232) else (if q < 103 then
    points3264 else (if q < 104 then points3296 else points3328))) else (if q < 108 then (if q <
    106 then points3360 else (if q < 107 then points3392 else points3424)) else (if q < 109 then
    points3456 else (if q < 110 then points3488 else points3520))))) else (if q < 122 then (if q
    < 116 then (if q < 113 then (if q < 112 then points3552 else points3584) else (if q < 114
    then points3616 else (if q < 115 then points3648 else points3680))) else (if q < 119 then
    (if q < 117 then points3712 else (if q < 118 then points3744 else points3776)) else (if q <
    120 then points3808 else (if q < 121 then points3840 else points3872)))) else (if q < 127
    then (if q < 124 then (if q < 123 then points3904 else points3936) else (if q < 125 then
    points3968 else (if q < 126 then points4000 else points4032))) else (if q < 130 then (if q <
    128 then points4064 else (if q < 129 then points4096 else points4128)) else (if q < 131 then
    points4160 else (if q < 132 then points4192 else points4224)))))) else (if q < 155 then (if
    q < 144 then (if q < 138 then (if q < 135 then (if q < 134 then points4256 else points4288)
    else (if q < 136 then points4320 else (if q < 137 then points4352 else points4384))) else
    (if q < 141 then (if q < 139 then points4416 else (if q < 140 then points4448 else
    points4480)) else (if q < 142 then points4512 else (if q < 143 then points4544 else
    points4576)))) else (if q < 149 then (if q < 146 then (if q < 145 then points4608 else
    points4640) else (if q < 147 then points4672 else (if q < 148 then points4704 else
    points4736))) else (if q < 152 then (if q < 150 then points4768 else (if q < 151 then
    points4800 else points4832)) else (if q < 153 then points4864 else (if q < 154 then
    points4896 else points4928))))) else (if q < 166 then (if q < 160 then (if q < 157 then (if
    q < 156 then points4960 else points4992) else (if q < 158 then points5024 else (if q < 159
    then points5056 else points5088))) else (if q < 163 then (if q < 161 then points5120 else
    (if q < 162 then points5152 else points5184)) else (if q < 164 then points5216 else (if q <
    165 then points5248 else points5280)))) else (if q < 172 then (if q < 169 then (if q < 167
    then points5312 else (if q < 168 then points5344 else points5376)) else (if q < 170 then
    points5408 else (if q < 171 then points5440 else points5472))) else (if q < 175 then (if q <
    173 then points5504 else (if q < 174 then points5536 else points5568)) else (if q < 176 then
    points5600 else (if q < 177 then points5632 else points5664)))))))) else (if q < 267 then
    (if q < 222 then (if q < 200 then (if q < 189 then (if q < 183 then (if q < 180 then (if q <
    179 then points5696 else points5728) else (if q < 181 then points5760 else (if q < 182 then
    points5792 else points5824))) else (if q < 186 then (if q < 184 then points5856 else (if q <
    185 then points5888 else points5920)) else (if q < 187 then points5952 else (if q < 188 then
    points5984 else points6016)))) else (if q < 194 then (if q < 191 then (if q < 190 then
    points6048 else points6080) else (if q < 192 then points6112 else (if q < 193 then
    points6144 else points6176))) else (if q < 197 then (if q < 195 then points6208 else (if q <
    196 then points6240 else points6272)) else (if q < 198 then points6304 else (if q < 199 then
    points6336 else points6368))))) else (if q < 211 then (if q < 205 then (if q < 202 then (if
    q < 201 then points6400 else points6432) else (if q < 203 then points6464 else (if q < 204
    then points6496 else points6528))) else (if q < 208 then (if q < 206 then points6560 else
    (if q < 207 then points6592 else points6624)) else (if q < 209 then points6656 else (if q <
    210 then points6688 else points6720)))) else (if q < 216 then (if q < 213 then (if q < 212
    then points6752 else points6784) else (if q < 214 then points6816 else (if q < 215 then
    points6848 else points6880))) else (if q < 219 then (if q < 217 then points6912 else (if q <
    218 then points6944 else points6976)) else (if q < 220 then points7008 else (if q < 221 then
    points7040 else points7072)))))) else (if q < 244 then (if q < 233 then (if q < 227 then (if
    q < 224 then (if q < 223 then points7104 else points7136) else (if q < 225 then points7168
    else (if q < 226 then points7200 else points7232))) else (if q < 230 then (if q < 228 then
    points7264 else (if q < 229 then points7296 else points7328)) else (if q < 231 then
    points7360 else (if q < 232 then points7392 else points7424)))) else (if q < 238 then (if q
    < 235 then (if q < 234 then points7456 else points7488) else (if q < 236 then points7520
    else (if q < 237 then points7552 else points7584))) else (if q < 241 then (if q < 239 then
    points7616 else (if q < 240 then points7648 else points7680)) else (if q < 242 then
    points7712 else (if q < 243 then points7744 else points7776))))) else (if q < 255 then (if q
    < 249 then (if q < 246 then (if q < 245 then points7808 else points7840) else (if q < 247
    then points7872 else (if q < 248 then points7904 else points7936))) else (if q < 252 then
    (if q < 250 then points7968 else (if q < 251 then points8000 else points8032)) else (if q <
    253 then points8064 else (if q < 254 then points8096 else points8128)))) else (if q < 261
    then (if q < 258 then (if q < 256 then points8160 else (if q < 257 then points8192 else
    points8224)) else (if q < 259 then points8256 else (if q < 260 then points8288 else
    points8320))) else (if q < 264 then (if q < 262 then points8352 else (if q < 263 then
    points8384 else points8416)) else (if q < 265 then points8448 else (if q < 266 then
    points8480 else points8512))))))) else (if q < 311 then (if q < 289 then (if q < 278 then
    (if q < 272 then (if q < 269 then (if q < 268 then points8544 else points8576) else (if q <
    270 then points8608 else (if q < 271 then points8640 else points8672))) else (if q < 275
    then (if q < 273 then points8704 else (if q < 274 then points8736 else points8768)) else (if
    q < 276 then points8800 else (if q < 277 then points8832 else points8864)))) else (if q <
    283 then (if q < 280 then (if q < 279 then points8896 else points8928) else (if q < 281 then
    points8960 else (if q < 282 then points8992 else points9024))) else (if q < 286 then (if q <
    284 then points9056 else (if q < 285 then points9088 else points9120)) else (if q < 287 then
    points9152 else (if q < 288 then points9184 else points9216))))) else (if q < 300 then (if q
    < 294 then (if q < 291 then (if q < 290 then points9248 else points9280) else (if q < 292
    then points9312 else (if q < 293 then points9344 else points9376))) else (if q < 297 then
    (if q < 295 then points9408 else (if q < 296 then points9440 else points9472)) else (if q <
    298 then points9504 else (if q < 299 then points9536 else points9568)))) else (if q < 305
    then (if q < 302 then (if q < 301 then points9600 else points9632) else (if q < 303 then
    points9664 else (if q < 304 then points9696 else points9728))) else (if q < 308 then (if q <
    306 then points9760 else (if q < 307 then points9792 else points9824)) else (if q < 309 then
    points9856 else (if q < 310 then points9888 else points9920)))))) else (if q < 333 then (if
    q < 322 then (if q < 316 then (if q < 313 then (if q < 312 then points9952 else points9984)
    else (if q < 314 then points10016 else (if q < 315 then points10048 else points10080))) else
    (if q < 319 then (if q < 317 then points10112 else (if q < 318 then points10144 else
    points10176)) else (if q < 320 then points10208 else (if q < 321 then points10240 else
    points10272)))) else (if q < 327 then (if q < 324 then (if q < 323 then points10304 else
    points10336) else (if q < 325 then points10368 else (if q < 326 then points10400 else
    points10432))) else (if q < 330 then (if q < 328 then points10464 else (if q < 329 then
    points10496 else points10528)) else (if q < 331 then points10560 else (if q < 332 then
    points10592 else points10624))))) else (if q < 344 then (if q < 338 then (if q < 335 then
    (if q < 334 then points10656 else points10688) else (if q < 336 then points10720 else (if q
    < 337 then points10752 else points10784))) else (if q < 341 then (if q < 339 then
    points10816 else (if q < 340 then points10848 else points10880)) else (if q < 342 then
    points10912 else (if q < 343 then points10944 else points10976)))) else (if q < 350 then (if
    q < 347 then (if q < 345 then points11008 else (if q < 346 then points11040 else
    points11072)) else (if q < 348 then points11104 else (if q < 349 then points11136 else
    points11168))) else (if q < 353 then (if q < 351 then points11200 else (if q < 352 then
    points11232 else points11264)) else (if q < 354 then points11296 else (if q < 355 then
    points11328 else points11360)))))))))

theorem coordinatePage_table : (List.range 356).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 356 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 356
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block341
end
end
