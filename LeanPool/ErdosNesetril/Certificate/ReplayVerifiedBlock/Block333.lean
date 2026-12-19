/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block333.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock333.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock333.B0007
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan326337
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block333Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions

/-! Check gluing witnesses and assemble the verified table for block 333. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block333.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[4, 5, 3, 1, 2, 0, 27, 28, 29, 30, 25, 26, 31, 21, 22, 23, 24,
    19, 20, 15, 16, 17, 18, 13, 14, 8, 9, 10, 11, 6, 7, 12, 37, 38, 36, 39, 33, 34, 32, 35, 86,
    87, 88, 89, 84, 85, 80, 81, 82, 83, 78, 79, 90, 103, 104, 102, 105, 100, 101, 99, 106, 96,
    97, 95, 92, 93, 91, 94, 98, 112, 113, 111, 114, 108, 109, 107, 110, 115, 160, 161, 162, 163,
    158, 159, 154, 155, 156, 157, 152, 153, 164, 177, 178, 176, 179, 174, 175, 173, 180, 170,
    171, 169, 166, 167, 165, 168, 172, 186, 187, 185, 188, 182, 183, 181, 184, 189, 230, 231,
    229, 227, 228, 226, 232, 233, 247, 248, 246, 249, 244, 245, 243, 250, 251, 239, 240, 238,
    235, 236, 234, 237, 241, 242, 257, 258, 256, 259, 253, 254, 252, 255, 260, 261, 48, 49, 50,
    51, 46, 47, 42, 43, 44, 45, 40, 41, 52, 65, 66, 64, 67, 62, 63, 61, 68, 58, 59, 57, 54, 55,
    53, 56, 60, 74, 75, 73, 76, 70, 71, 69, 72, 77, 120, 121, 119, 117, 118, 116, 123, 122, 137,
    138, 136, 139, 134, 135, 133, 141, 140, 129, 130, 128, 125, 126, 124, 127, 132, 131, 147,
    148, 146, 149, 143, 144, 142, 145, 151, 150, 194, 195, 193, 191, 192, 190, 197, 196, 211,
    212, 210, 213, 208, 209, 207, 215, 214, 203, 204, 202, 199, 200, 198, 201, 206, 205, 221,
    222, 220, 223, 217, 218, 216, 219, 225, 224, 266, 267, 265, 263, 264, 262, 269, 270, 268,
    285, 286, 284, 287, 282, 283, 281, 289, 290, 288, 276, 277, 275, 272, 273, 271, 274, 279,
    280, 278, 296, 297, 295, 298, 292, 293, 291, 294, 300, 301, 299]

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
def action1Images : Array ℕ := #[0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13, 14, 17, 18, 15,
    16, 19, 20, 23, 24, 21, 22, 25, 26, 29, 30, 27, 28, 31, 32, 34, 33, 35, 36, 38, 37, 39, 40,
    41, 44, 45, 42, 43, 46, 47, 50, 51, 48, 49, 52, 53, 55, 54, 56, 57, 59, 58, 60, 61, 63, 62,
    64, 66, 65, 67, 68, 69, 71, 70, 72, 73, 75, 74, 76, 77, 152, 153, 156, 157, 154, 155, 158,
    159, 162, 163, 160, 161, 164, 165, 167, 166, 168, 169, 171, 170, 172, 173, 175, 174, 176,
    178, 177, 179, 180, 181, 183, 182, 184, 185, 187, 186, 188, 189, 190, 192, 191, 193, 195,
    194, 196, 197, 198, 200, 199, 201, 202, 204, 203, 205, 206, 207, 209, 208, 210, 212, 211,
    213, 214, 215, 216, 218, 217, 219, 220, 222, 221, 223, 224, 225, 78, 79, 82, 83, 80, 81, 84,
    85, 88, 89, 86, 87, 90, 91, 93, 92, 94, 95, 97, 96, 98, 99, 101, 100, 102, 104, 103, 105,
    106, 107, 109, 108, 110, 111, 113, 112, 114, 115, 116, 118, 117, 119, 121, 120, 122, 123,
    124, 126, 125, 127, 128, 130, 129, 131, 132, 133, 135, 134, 136, 138, 137, 139, 140, 141,
    142, 144, 143, 145, 146, 148, 147, 149, 150, 151, 226, 228, 227, 229, 231, 230, 233, 232,
    234, 236, 235, 237, 238, 240, 239, 242, 241, 243, 245, 244, 246, 248, 247, 249, 251, 250,
    252, 254, 253, 255, 256, 258, 257, 259, 261, 260, 262, 264, 263, 265, 267, 266, 268, 270,
    269, 271, 273, 272, 274, 275, 277, 276, 278, 280, 279, 281, 283, 282, 284, 286, 285, 287,
    288, 290, 289, 291, 293, 292, 294, 295, 297, 296, 298, 299, 301, 300]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block333
end

/- ENReplay.Batches.FlagBlock333Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part0 (i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part1 (i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part2 (i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part3 (i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part4 (i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part5 (i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part6 (i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part7 (i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part8 (i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part9 (i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part10 (i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (10 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (10 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part11 (i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (11 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (11 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part12 (i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (12 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (12 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part13 (i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (13 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (13 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part14 (i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (14 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (14 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part15 (i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (15 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (15 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part16 (i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (16 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (16 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part17 (i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (17 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (17 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action0Part18 (i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16)))) :
    action0Check ((indexFromSlice (18 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16))),
      action0Check ((indexFromSlice (18 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part0 (i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part1 (i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part2 (i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part3 (i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part4 (i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part5 (i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part6 (i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part7 (i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part8 (i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part9 (i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part10 (i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (10 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (10 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part11 (i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (11 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (11 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part12 (i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (12 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (12 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part13 (i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (13 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (13 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part14 (i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (14 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (14 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part15 (i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (15 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (15 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part16 (i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (16 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (16 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part17 (i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (17 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (17 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

theorem action1Part18 (i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16)))) :
    action1Check ((indexFromSlice (18 : Fin ((302 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16))),
      action1Check ((indexFromSlice (18 : Fin ((302 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

/- EN.Certificate.ReplayFlagActions.Block333.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block333.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333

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

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block333
end

/- EN.Certificate.ReplayFlagActions.Block333.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block333



open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (0,
    9), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 19), (0, 20), (0, 21), (0, 22), (0,
    25), (0, 26), (0, 27), (0, 28), (0, 31), (0, 32), (0, 33), (0, 35), (0, 36), (0, 37), (0,
    39), (0, 40), (0, 41), (0, 42), (0, 43)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 46), (0, 47), (0, 48), (0, 49), (0, 52), (0, 53), (0,
    54), (0, 56), (0, 57), (0, 58), (0, 60), (0, 61), (0, 62), (0, 64), (0, 65), (0, 67), (0,
    68), (0, 69), (0, 70), (0, 72), (0, 73), (0, 74), (0, 76), (0, 77), (0, 78), (0, 79), (0,
    80), (0, 81), (0, 82), (0, 83), (0, 84), (0, 85)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(0, 86), (0, 87), (0, 88), (0, 89), (0, 90), (0, 91), (0,
    92), (0, 93), (0, 94), (0, 95), (0, 96), (0, 97), (0, 98), (0, 99), (0, 100), (0, 101), (0,
    102), (0, 103), (0, 104), (0, 105), (0, 106), (0, 107), (0, 108), (0, 109), (0, 110), (0,
    111), (0, 112), (0, 113), (0, 114), (0, 115), (0, 116), (0, 117)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(0, 118), (0, 119), (0, 120), (0, 121), (0, 122), (0, 123),
    (0, 124), (0, 125), (0, 126), (0, 127), (0, 128), (0, 129), (0, 130), (0, 131), (0, 132),
    (0, 133), (0, 134), (0, 135), (0, 136), (0, 137), (0, 138), (0, 139), (0, 140), (0, 141),
    (0, 142), (0, 143), (0, 144), (0, 145), (0, 146), (0, 147), (0, 148), (0, 149)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(0, 150), (0, 151), (0, 226), (0, 227), (0, 229), (0, 230),
    (0, 232), (0, 234), (0, 235), (0, 237), (0, 238), (0, 239), (0, 241), (0, 243), (0, 244),
    (0, 246), (0, 247), (0, 249), (0, 250), (0, 252), (0, 253), (0, 255), (0, 256), (0, 257),
    (0, 259), (0, 260), (0, 262), (0, 263), (0, 265), (0, 266), (0, 268), (0, 269)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(0, 271), (0, 272), (0, 274), (0, 275), (0, 276), (0, 278),
    (0, 279), (0, 281), (0, 282), (0, 284), (0, 285), (0, 287), (0, 288), (0, 289), (0, 291),
    (0, 292), (0, 294), (0, 295), (0, 296), (0, 298), (0, 299), (0, 300), (6, 6), (6, 7), (6,
    8), (6, 9), (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (6, 19)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(6, 20), (6, 21), (6, 22), (6, 25), (6, 26), (6, 27), (6,
    28), (6, 31), (6, 32), (6, 33), (6, 35), (6, 36), (6, 37), (6, 39), (6, 40), (6, 41), (6,
    42), (6, 43), (6, 46), (6, 47), (6, 48), (6, 49), (6, 52), (6, 53), (6, 54), (6, 56), (6,
    57), (6, 58), (6, 60), (6, 61), (6, 62), (6, 64)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(6, 65), (6, 67), (6, 68), (6, 69), (6, 70), (6, 72), (6,
    73), (6, 74), (6, 76), (6, 77), (6, 78), (6, 79), (6, 80), (6, 81), (6, 82), (6, 83), (6,
    84), (6, 85), (6, 86), (6, 87), (6, 88), (6, 89), (6, 90), (6, 91), (6, 92), (6, 93), (6,
    94), (6, 95), (6, 96), (6, 97), (6, 98), (6, 99)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(6, 100), (6, 101), (6, 102), (6, 103), (6, 104), (6, 105),
    (6, 106), (6, 107), (6, 108), (6, 109), (6, 110), (6, 111), (6, 112), (6, 113), (6, 114),
    (6, 115), (6, 116), (6, 117), (6, 118), (6, 119), (6, 120), (6, 121), (6, 122), (6, 123),
    (6, 124), (6, 125), (6, 126), (6, 127), (6, 128), (6, 129), (6, 130), (6, 131)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(6, 132), (6, 133), (6, 134), (6, 135), (6, 136), (6, 137),
    (6, 138), (6, 139), (6, 140), (6, 141), (6, 142), (6, 143), (6, 144), (6, 145), (6, 146),
    (6, 147), (6, 148), (6, 149), (6, 150), (6, 151), (6, 226), (6, 227), (6, 229), (6, 230),
    (6, 232), (6, 234), (6, 235), (6, 237), (6, 238), (6, 239), (6, 241), (6, 243)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(6, 244), (6, 246), (6, 247), (6, 249), (6, 250), (6, 252),
    (6, 253), (6, 255), (6, 256), (6, 257), (6, 259), (6, 260), (6, 262), (6, 263), (6, 265),
    (6, 266), (6, 268), (6, 269), (6, 271), (6, 272), (6, 274), (6, 275), (6, 276), (6, 278),
    (6, 279), (6, 281), (6, 282), (6, 284), (6, 285), (6, 287), (6, 288), (6, 289)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(6, 291), (6, 292), (6, 294), (6, 295), (6, 296), (6, 298),
    (6, 299), (6, 300), (7, 7), (7, 9), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16), (7, 19),
    (7, 20), (7, 21), (7, 22), (7, 26), (7, 28), (7, 31), (7, 32), (7, 33), (7, 35), (7, 36),
    (7, 37), (7, 39), (7, 40), (7, 41), (7, 42), (7, 43)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(7, 46), (7, 47), (7, 48), (7, 49), (7, 52), (7, 53), (7,
    54), (7, 56), (7, 57), (7, 58), (7, 60), (7, 61), (7, 62), (7, 64), (7, 65), (7, 67), (7,
    68), (7, 69), (7, 70), (7, 72), (7, 73), (7, 74), (7, 76), (7, 77), (7, 78), (7, 79), (7,
    80), (7, 81), (7, 82), (7, 83), (7, 84), (7, 85)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(7, 86), (7, 87), (7, 88), (7, 89), (7, 90), (7, 91), (7,
    92), (7, 93), (7, 94), (7, 95), (7, 96), (7, 97), (7, 98), (7, 99), (7, 100), (7, 101), (7,
    102), (7, 103), (7, 104), (7, 105), (7, 106), (7, 107), (7, 108), (7, 109), (7, 110), (7,
    111), (7, 112), (7, 113), (7, 114), (7, 115), (7, 116), (7, 117)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(7, 118), (7, 119), (7, 120), (7, 121), (7, 122), (7, 123),
    (7, 124), (7, 125), (7, 126), (7, 127), (7, 128), (7, 129), (7, 130), (7, 131), (7, 132),
    (7, 133), (7, 134), (7, 135), (7, 136), (7, 137), (7, 138), (7, 139), (7, 140), (7, 141),
    (7, 142), (7, 143), (7, 144), (7, 145), (7, 146), (7, 147), (7, 148), (7, 149)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(7, 150), (7, 151), (7, 226), (7, 227), (7, 229), (7, 230),
    (7, 232), (7, 234), (7, 235), (7, 237), (7, 238), (7, 239), (7, 241), (7, 243), (7, 244),
    (7, 246), (7, 247), (7, 249), (7, 250), (7, 252), (7, 253), (7, 255), (7, 256), (7, 257),
    (7, 259), (7, 260), (7, 262), (7, 263), (7, 265), (7, 266), (7, 268), (7, 269)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(7, 271), (7, 272), (7, 274), (7, 275), (7, 276), (7, 278),
    (7, 279), (7, 281), (7, 282), (7, 284), (7, 285), (7, 287), (7, 288), (7, 289), (7, 291),
    (7, 292), (7, 294), (7, 295), (7, 296), (7, 298), (7, 299), (7, 300), (12, 12), (12, 13),
    (12, 14), (12, 19), (12, 20), (12, 31), (12, 32), (12, 35), (12, 36), (12, 39)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(12, 40), (12, 41), (12, 42), (12, 43), (12, 46), (12, 47),
    (12, 48), (12, 49), (12, 52), (12, 53), (12, 54), (12, 56), (12, 57), (12, 58), (12, 60),
    (12, 61), (12, 62), (12, 64), (12, 65), (12, 67), (12, 68), (12, 69), (12, 70), (12, 72),
    (12, 73), (12, 74), (12, 76), (12, 77), (12, 116), (12, 118), (12, 119), (12, 121)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(12, 122), (12, 124), (12, 126), (12, 127), (12, 128), (12,
    130), (12, 131), (12, 133), (12, 135), (12, 136), (12, 138), (12, 139), (12, 140), (12,
    142), (12, 144), (12, 145), (12, 146), (12, 148), (12, 149), (12, 150), (12, 262), (12,
    265), (12, 268), (12, 271), (12, 274), (12, 275), (12, 278), (12, 281), (12, 284), (12,
    287), (12, 288), (12, 291)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(12, 294), (12, 295), (12, 298), (12, 299), (13, 13), (13,
    14), (13, 15), (13, 16), (13, 19), (13, 20), (13, 21), (13, 22), (13, 32), (13, 33), (13,
    35), (13, 36), (13, 37), (13, 39), (13, 40), (13, 41), (13, 42), (13, 43), (13, 46), (13,
    47), (13, 48), (13, 49), (13, 52), (13, 53), (13, 54), (13, 56), (13, 57), (13, 58)]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(13, 60), (13, 61), (13, 62), (13, 64), (13, 65), (13, 67),
    (13, 68), (13, 69), (13, 70), (13, 72), (13, 73), (13, 74), (13, 76), (13, 77), (13, 78),
    (13, 79), (13, 80), (13, 81), (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87),
    (13, 88), (13, 89), (13, 90), (13, 91), (13, 92), (13, 93), (13, 94), (13, 95)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(13, 96), (13, 97), (13, 98), (13, 99), (13, 100), (13,
    101), (13, 102), (13, 103), (13, 104), (13, 105), (13, 106), (13, 107), (13, 108), (13,
    109), (13, 110), (13, 111), (13, 112), (13, 113), (13, 114), (13, 115), (13, 116), (13,
    117), (13, 118), (13, 119), (13, 120), (13, 121), (13, 122), (13, 123), (13, 124), (13,
    125), (13, 126), (13, 127)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(13, 128), (13, 129), (13, 130), (13, 131), (13, 132), (13,
    133), (13, 134), (13, 135), (13, 136), (13, 137), (13, 138), (13, 139), (13, 140), (13,
    141), (13, 142), (13, 143), (13, 144), (13, 145), (13, 146), (13, 147), (13, 148), (13,
    149), (13, 150), (13, 151), (13, 226), (13, 227), (13, 229), (13, 230), (13, 232), (13,
    234), (13, 235), (13, 237)]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(13, 238), (13, 239), (13, 241), (13, 243), (13, 244), (13,
    246), (13, 247), (13, 249), (13, 250), (13, 252), (13, 253), (13, 255), (13, 256), (13,
    257), (13, 259), (13, 260), (13, 262), (13, 263), (13, 265), (13, 266), (13, 268), (13,
    269), (13, 271), (13, 272), (13, 274), (13, 275), (13, 276), (13, 278), (13, 279), (13,
    281), (13, 282), (13, 284)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(13, 285), (13, 287), (13, 288), (13, 289), (13, 291), (13,
    292), (13, 294), (13, 295), (13, 296), (13, 298), (13, 299), (13, 300), (14, 14), (14, 16),
    (14, 20), (14, 22), (14, 32), (14, 33), (14, 35), (14, 36), (14, 37), (14, 39), (14, 40),
    (14, 41), (14, 42), (14, 43), (14, 46), (14, 47), (14, 48), (14, 49), (14, 52), (14, 53)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(14, 54), (14, 56), (14, 57), (14, 58), (14, 60), (14, 61),
    (14, 62), (14, 64), (14, 65), (14, 67), (14, 68), (14, 69), (14, 70), (14, 72), (14, 73),
    (14, 74), (14, 76), (14, 77), (14, 78), (14, 79), (14, 80), (14, 81), (14, 82), (14, 83),
    (14, 84), (14, 85), (14, 86), (14, 87), (14, 88), (14, 89), (14, 90), (14, 91)]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(14, 92), (14, 93), (14, 94), (14, 95), (14, 96), (14, 97),
    (14, 98), (14, 99), (14, 100), (14, 101), (14, 102), (14, 103), (14, 104), (14, 105), (14,
    106), (14, 107), (14, 108), (14, 109), (14, 110), (14, 111), (14, 112), (14, 113), (14,
    114), (14, 115), (14, 116), (14, 117), (14, 118), (14, 119), (14, 120), (14, 121), (14,
    122), (14, 123)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(14, 124), (14, 125), (14, 126), (14, 127), (14, 128), (14,
    129), (14, 130), (14, 131), (14, 132), (14, 133), (14, 134), (14, 135), (14, 136), (14,
    137), (14, 138), (14, 139), (14, 140), (14, 141), (14, 142), (14, 143), (14, 144), (14,
    145), (14, 146), (14, 147), (14, 148), (14, 149), (14, 150), (14, 151), (14, 226), (14,
    227), (14, 229), (14, 230)]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(14, 232), (14, 234), (14, 235), (14, 237), (14, 238), (14,
    239), (14, 241), (14, 243), (14, 244), (14, 246), (14, 247), (14, 249), (14, 250), (14,
    252), (14, 253), (14, 255), (14, 256), (14, 257), (14, 259), (14, 260), (14, 262), (14,
    263), (14, 265), (14, 266), (14, 268), (14, 269), (14, 271), (14, 272), (14, 274), (14,
    275), (14, 276), (14, 278)]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(14, 279), (14, 281), (14, 282), (14, 284), (14, 285), (14,
    287), (14, 288), (14, 289), (14, 291), (14, 292), (14, 294), (14, 295), (14, 296), (14,
    298), (14, 299), (14, 300), (32, 32), (32, 33), (32, 35), (32, 36), (32, 37), (32, 39), (32,
    40), (32, 41), (32, 42), (32, 43), (32, 46), (32, 47), (32, 48), (32, 49), (32, 52), (32,
    53)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(32, 54), (32, 56), (32, 57), (32, 58), (32, 60), (32, 61),
    (32, 62), (32, 64), (32, 65), (32, 67), (32, 68), (32, 69), (32, 70), (32, 72), (32, 73),
    (32, 74), (32, 76), (32, 77), (32, 78), (32, 79), (32, 80), (32, 81), (32, 82), (32, 83),
    (32, 84), (32, 85), (32, 86), (32, 87), (32, 88), (32, 89), (32, 90), (32, 91)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(32, 92), (32, 93), (32, 94), (32, 95), (32, 96), (32, 97),
    (32, 98), (32, 99), (32, 100), (32, 101), (32, 102), (32, 103), (32, 104), (32, 105), (32,
    106), (32, 107), (32, 108), (32, 109), (32, 110), (32, 111), (32, 112), (32, 113), (32,
    114), (32, 115), (32, 116), (32, 117), (32, 118), (32, 119), (32, 120), (32, 121), (32,
    122), (32, 123)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(32, 124), (32, 125), (32, 126), (32, 127), (32, 128), (32,
    129), (32, 130), (32, 131), (32, 132), (32, 133), (32, 134), (32, 135), (32, 136), (32,
    137), (32, 138), (32, 139), (32, 140), (32, 141), (32, 142), (32, 143), (32, 144), (32,
    145), (32, 146), (32, 147), (32, 148), (32, 149), (32, 150), (32, 151), (32, 226), (32,
    227), (32, 229), (32, 230)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(32, 232), (32, 234), (32, 235), (32, 237), (32, 238), (32,
    239), (32, 241), (32, 243), (32, 244), (32, 246), (32, 247), (32, 249), (32, 250), (32,
    252), (32, 253), (32, 255), (32, 256), (32, 257), (32, 259), (32, 260), (32, 262), (32,
    263), (32, 265), (32, 266), (32, 268), (32, 269), (32, 271), (32, 272), (32, 274), (32,
    275), (32, 276), (32, 278)]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(32, 279), (32, 281), (32, 282), (32, 284), (32, 285), (32,
    287), (32, 288), (32, 289), (32, 291), (32, 292), (32, 294), (32, 295), (32, 296), (32,
    298), (32, 299), (32, 300), (35, 35), (35, 39), (35, 40), (35, 41), (35, 42), (35, 43), (35,
    46), (35, 47), (35, 48), (35, 49), (35, 52), (35, 53), (35, 54), (35, 56), (35, 57), (35,
    58)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(35, 60), (35, 61), (35, 62), (35, 64), (35, 65), (35, 67),
    (35, 68), (35, 69), (35, 70), (35, 72), (35, 73), (35, 74), (35, 76), (35, 77), (35, 116),
    (35, 118), (35, 119), (35, 121), (35, 122), (35, 124), (35, 126), (35, 127), (35, 128), (35,
    130), (35, 131), (35, 133), (35, 135), (35, 136), (35, 138), (35, 139), (35, 140), (35, 142)
    ]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(35, 144), (35, 145), (35, 146), (35, 148), (35, 149), (35,
    150), (35, 262), (35, 265), (35, 268), (35, 271), (35, 274), (35, 275), (35, 278), (35,
    281), (35, 284), (35, 287), (35, 288), (35, 291), (35, 294), (35, 295), (35, 298), (35,
    299), (40, 40), (40, 41), (40, 42), (40, 43), (40, 46), (40, 47), (40, 48), (40, 49), (40,
    52), (40, 53)]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(40, 54), (40, 56), (40, 57), (40, 58), (40, 60), (40, 61),
    (40, 62), (40, 64), (40, 65), (40, 67), (40, 68), (40, 69), (40, 70), (40, 72), (40, 73),
    (40, 74), (40, 76), (40, 77), (40, 78), (40, 79), (40, 80), (40, 81), (40, 82), (40, 83),
    (40, 84), (40, 85), (40, 86), (40, 87), (40, 88), (40, 89), (40, 90), (40, 91)]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(40, 92), (40, 93), (40, 94), (40, 95), (40, 96), (40, 97),
    (40, 98), (40, 99), (40, 100), (40, 101), (40, 102), (40, 103), (40, 104), (40, 105), (40,
    106), (40, 107), (40, 108), (40, 109), (40, 110), (40, 111), (40, 112), (40, 113), (40,
    114), (40, 115), (40, 116), (40, 117), (40, 118), (40, 119), (40, 120), (40, 121), (40,
    122), (40, 123)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(40, 124), (40, 125), (40, 126), (40, 127), (40, 128), (40,
    129), (40, 130), (40, 131), (40, 132), (40, 133), (40, 134), (40, 135), (40, 136), (40,
    137), (40, 138), (40, 139), (40, 140), (40, 141), (40, 142), (40, 143), (40, 144), (40,
    145), (40, 146), (40, 147), (40, 148), (40, 149), (40, 150), (40, 151), (40, 226), (40,
    227), (40, 229), (40, 230)]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(40, 232), (40, 234), (40, 235), (40, 237), (40, 238), (40,
    239), (40, 241), (40, 243), (40, 244), (40, 246), (40, 247), (40, 249), (40, 250), (40,
    252), (40, 253), (40, 255), (40, 256), (40, 257), (40, 259), (40, 260), (40, 262), (40,
    263), (40, 265), (40, 266), (40, 268), (40, 269), (40, 271), (40, 272), (40, 274), (40,
    275), (40, 276), (40, 278)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(40, 279), (40, 281), (40, 282), (40, 284), (40, 285), (40,
    287), (40, 288), (40, 289), (40, 291), (40, 292), (40, 294), (40, 295), (40, 296), (40,
    298), (40, 299), (40, 300), (41, 41), (41, 42), (41, 43), (41, 47), (41, 48), (41, 49), (41,
    52), (41, 53), (41, 54), (41, 56), (41, 57), (41, 58), (41, 60), (41, 61), (41, 62), (41,
    64)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(41, 65), (41, 67), (41, 68), (41, 69), (41, 70), (41, 72),
    (41, 73), (41, 74), (41, 76), (41, 77), (41, 78), (41, 79), (41, 81), (41, 82), (41, 83),
    (41, 84), (41, 85), (41, 87), (41, 88), (41, 89), (41, 90), (41, 91), (41, 92), (41, 93),
    (41, 94), (41, 95), (41, 96), (41, 97), (41, 98), (41, 99), (41, 100), (41, 101)]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(41, 102), (41, 103), (41, 104), (41, 105), (41, 106), (41,
    107), (41, 108), (41, 109), (41, 110), (41, 111), (41, 112), (41, 113), (41, 114), (41,
    115), (41, 116), (41, 117), (41, 118), (41, 119), (41, 120), (41, 121), (41, 122), (41,
    123), (41, 124), (41, 125), (41, 126), (41, 127), (41, 128), (41, 129), (41, 130), (41,
    131), (41, 132), (41, 133)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(41, 134), (41, 135), (41, 136), (41, 137), (41, 138), (41,
    139), (41, 140), (41, 141), (41, 142), (41, 143), (41, 144), (41, 145), (41, 146), (41,
    147), (41, 148), (41, 149), (41, 150), (41, 151), (41, 226), (41, 227), (41, 229), (41,
    230), (41, 232), (41, 234), (41, 235), (41, 237), (41, 238), (41, 239), (41, 241), (41,
    243), (41, 244), (41, 246)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(41, 247), (41, 249), (41, 250), (41, 252), (41, 253), (41,
    255), (41, 256), (41, 257), (41, 259), (41, 260), (41, 262), (41, 263), (41, 265), (41,
    266), (41, 268), (41, 269), (41, 271), (41, 272), (41, 274), (41, 275), (41, 276), (41,
    278), (41, 279), (41, 281), (41, 282), (41, 284), (41, 285), (41, 287), (41, 288), (41,
    289), (41, 291), (41, 292)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(41, 294), (41, 295), (41, 296), (41, 298), (41, 299), (41,
    300), (42, 42), (42, 43), (42, 44), (42, 45), (42, 48), (42, 49), (42, 50), (42, 51), (42,
    52), (42, 53), (42, 54), (42, 55), (42, 56), (42, 57), (42, 58), (42, 59), (42, 60), (42,
    61), (42, 62), (42, 63), (42, 64), (42, 65), (42, 66), (42, 67), (42, 68), (42, 69)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(42, 70), (42, 71), (42, 72), (42, 73), (42, 74), (42, 75),
    (42, 76), (42, 77), (42, 78), (42, 79), (42, 82), (42, 83), (42, 84), (42, 85), (42, 88),
    (42, 89), (42, 90), (42, 91), (42, 92), (42, 93), (42, 94), (42, 95), (42, 96), (42, 97),
    (42, 98), (42, 99), (42, 100), (42, 101), (42, 102), (42, 103), (42, 104), (42, 105)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(42, 106), (42, 107), (42, 108), (42, 109), (42, 110), (42,
    111), (42, 112), (42, 113), (42, 114), (42, 115), (42, 116), (42, 117), (42, 118), (42,
    119), (42, 120), (42, 121), (42, 122), (42, 123), (42, 124), (42, 125), (42, 126), (42,
    127), (42, 128), (42, 129), (42, 130), (42, 131), (42, 132), (42, 133), (42, 134), (42,
    135), (42, 136), (42, 137)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(42, 138), (42, 139), (42, 140), (42, 141), (42, 142), (42,
    143), (42, 144), (42, 145), (42, 146), (42, 147), (42, 148), (42, 149), (42, 150), (42,
    151), (42, 153), (42, 154), (42, 155), (42, 159), (42, 160), (42, 161), (42, 164), (42,
    165), (42, 166), (42, 167), (42, 168), (42, 169), (42, 170), (42, 171), (42, 172), (42,
    173), (42, 174), (42, 175)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(42, 176), (42, 177), (42, 178), (42, 179), (42, 180), (42,
    181), (42, 182), (42, 183), (42, 184), (42, 185), (42, 186), (42, 187), (42, 188), (42,
    189), (42, 190), (42, 191), (42, 192), (42, 193), (42, 194), (42, 195), (42, 196), (42,
    197), (42, 198), (42, 199), (42, 200), (42, 201), (42, 202), (42, 203), (42, 204), (42,
    205), (42, 206), (42, 207)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(42, 208), (42, 209), (42, 210), (42, 211), (42, 212), (42,
    213), (42, 214), (42, 215), (42, 216), (42, 217), (42, 218), (42, 219), (42, 220), (42,
    221), (42, 222), (42, 223), (42, 224), (42, 225), (42, 226), (42, 227), (42, 228), (42,
    229), (42, 230), (42, 231), (42, 232), (42, 233), (42, 234), (42, 235), (42, 236), (42,
    237), (42, 238), (42, 239)]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(42, 240), (42, 241), (42, 242), (42, 243), (42, 244), (42,
    245), (42, 246), (42, 247), (42, 248), (42, 249), (42, 250), (42, 251), (42, 252), (42,
    253), (42, 254), (42, 255), (42, 256), (42, 257), (42, 258), (42, 259), (42, 260), (42,
    261), (42, 262), (42, 263), (42, 264), (42, 265), (42, 266), (42, 267), (42, 268), (42,
    269), (42, 270), (42, 271)]

/-- The flag-pair coordinate page beginning at representative 1696. -/
def points1696 : Array (ℕ × ℕ) := #[(42, 272), (42, 273), (42, 274), (42, 275), (42, 276), (42,
    277), (42, 278), (42, 279), (42, 280), (42, 281), (42, 282), (42, 283), (42, 284), (42,
    285), (42, 286), (42, 287), (42, 288), (42, 289), (42, 290), (42, 291), (42, 292), (42,
    293), (42, 294), (42, 295), (42, 296), (42, 297), (42, 298), (42, 299), (42, 300), (42,
    301), (43, 43), (43, 45)]

/-- The flag-pair coordinate page beginning at representative 1728. -/
def points1728 : Array (ℕ × ℕ) := #[(43, 49), (43, 51), (43, 52), (43, 53), (43, 54), (43, 55),
    (43, 56), (43, 57), (43, 58), (43, 59), (43, 60), (43, 61), (43, 62), (43, 63), (43, 64),
    (43, 65), (43, 66), (43, 67), (43, 68), (43, 69), (43, 70), (43, 71), (43, 72), (43, 73),
    (43, 74), (43, 75), (43, 76), (43, 77), (43, 79), (43, 83), (43, 85), (43, 89)]

/-- The flag-pair coordinate page beginning at representative 1760. -/
def points1760 : Array (ℕ × ℕ) := #[(43, 90), (43, 91), (43, 92), (43, 93), (43, 94), (43, 95),
    (43, 96), (43, 97), (43, 98), (43, 99), (43, 100), (43, 101), (43, 102), (43, 103), (43,
    104), (43, 105), (43, 106), (43, 107), (43, 108), (43, 109), (43, 110), (43, 111), (43,
    112), (43, 113), (43, 114), (43, 115), (43, 116), (43, 117), (43, 118), (43, 119), (43,
    120), (43, 121)]

/-- The flag-pair coordinate page beginning at representative 1792. -/
def points1792 : Array (ℕ × ℕ) := #[(43, 122), (43, 123), (43, 124), (43, 125), (43, 126), (43,
    127), (43, 128), (43, 129), (43, 130), (43, 131), (43, 132), (43, 133), (43, 134), (43,
    135), (43, 136), (43, 137), (43, 138), (43, 139), (43, 140), (43, 141), (43, 142), (43,
    143), (43, 144), (43, 145), (43, 146), (43, 147), (43, 148), (43, 149), (43, 150), (43,
    151), (43, 155), (43, 161)]

/-- The flag-pair coordinate page beginning at representative 1824. -/
def points1824 : Array (ℕ × ℕ) := #[(43, 164), (43, 165), (43, 166), (43, 167), (43, 168), (43,
    169), (43, 170), (43, 171), (43, 172), (43, 173), (43, 174), (43, 175), (43, 176), (43,
    177), (43, 178), (43, 179), (43, 180), (43, 181), (43, 182), (43, 183), (43, 184), (43,
    185), (43, 186), (43, 187), (43, 188), (43, 189), (43, 190), (43, 191), (43, 192), (43,
    193), (43, 194), (43, 195)]

/-- The flag-pair coordinate page beginning at representative 1856. -/
def points1856 : Array (ℕ × ℕ) := #[(43, 196), (43, 197), (43, 198), (43, 199), (43, 200), (43,
    201), (43, 202), (43, 203), (43, 204), (43, 205), (43, 206), (43, 207), (43, 208), (43,
    209), (43, 210), (43, 211), (43, 212), (43, 213), (43, 214), (43, 215), (43, 216), (43,
    217), (43, 218), (43, 219), (43, 220), (43, 221), (43, 222), (43, 223), (43, 224), (43,
    225), (43, 226), (43, 227)]

/-- The flag-pair coordinate page beginning at representative 1888. -/
def points1888 : Array (ℕ × ℕ) := #[(43, 228), (43, 229), (43, 230), (43, 231), (43, 232), (43,
    233), (43, 234), (43, 235), (43, 236), (43, 237), (43, 238), (43, 239), (43, 240), (43,
    241), (43, 242), (43, 243), (43, 244), (43, 245), (43, 246), (43, 247), (43, 248), (43,
    249), (43, 250), (43, 251), (43, 252), (43, 253), (43, 254), (43, 255), (43, 256), (43,
    257), (43, 258), (43, 259)]

/-- The flag-pair coordinate page beginning at representative 1920. -/
def points1920 : Array (ℕ × ℕ) := #[(43, 260), (43, 261), (43, 262), (43, 263), (43, 264), (43,
    265), (43, 266), (43, 267), (43, 268), (43, 269), (43, 270), (43, 271), (43, 272), (43,
    273), (43, 274), (43, 275), (43, 276), (43, 277), (43, 278), (43, 279), (43, 280), (43,
    281), (43, 282), (43, 283), (43, 284), (43, 285), (43, 286), (43, 287), (43, 288), (43,
    289), (43, 290), (43, 291)]

/-- The flag-pair coordinate page beginning at representative 1952. -/
def points1952 : Array (ℕ × ℕ) := #[(43, 292), (43, 293), (43, 294), (43, 295), (43, 296), (43,
    297), (43, 298), (43, 299), (43, 300), (43, 301), (52, 52), (52, 53), (52, 54), (52, 56),
    (52, 57), (52, 58), (52, 60), (52, 69), (52, 70), (52, 72), (52, 77), (52, 90), (52, 91),
    (52, 92), (52, 93), (52, 94), (52, 95), (52, 96), (52, 97), (52, 98), (52, 107), (52, 108)]

/-- The flag-pair coordinate page beginning at representative 1984. -/
def points1984 : Array (ℕ × ℕ) := #[(52, 109), (52, 110), (52, 115), (52, 116), (52, 117), (52,
    118), (52, 122), (52, 123), (52, 124), (52, 125), (52, 126), (52, 127), (52, 128), (52,
    129), (52, 130), (52, 131), (52, 132), (52, 142), (52, 143), (52, 144), (52, 145), (52,
    150), (52, 151), (52, 226), (52, 227), (52, 232), (52, 234), (52, 235), (52, 237), (52,
    238), (52, 239), (52, 241)]

/-- The flag-pair coordinate page beginning at representative 2016. -/
def points2016 : Array (ℕ × ℕ) := #[(52, 252), (52, 253), (52, 255), (52, 260), (52, 262), (52,
    263), (52, 268), (52, 269), (52, 271), (52, 272), (52, 274), (52, 275), (52, 276), (52,
    278), (52, 279), (52, 291), (52, 292), (52, 294), (52, 299), (52, 300), (53, 53), (53, 54),
    (53, 56), (53, 57), (53, 58), (53, 60), (53, 61), (53, 62), (53, 64), (53, 65), (53, 67),
    (53, 68)]

/-- The flag-pair coordinate page beginning at representative 2048. -/
def points2048 : Array (ℕ × ℕ) := #[(53, 69), (53, 70), (53, 72), (53, 73), (53, 74), (53, 76),
    (53, 77), (53, 91), (53, 92), (53, 93), (53, 94), (53, 95), (53, 96), (53, 97), (53, 98),
    (53, 99), (53, 100), (53, 101), (53, 102), (53, 103), (53, 104), (53, 105), (53, 106), (53,
    107), (53, 108), (53, 109), (53, 110), (53, 111), (53, 112), (53, 113), (53, 114), (53, 115)
    ]

/-- The flag-pair coordinate page beginning at representative 2080. -/
def points2080 : Array (ℕ × ℕ) := #[(53, 116), (53, 117), (53, 118), (53, 119), (53, 120), (53,
    121), (53, 122), (53, 123), (53, 124), (53, 125), (53, 126), (53, 127), (53, 128), (53,
    129), (53, 130), (53, 131), (53, 132), (53, 133), (53, 134), (53, 135), (53, 136), (53,
    137), (53, 138), (53, 139), (53, 140), (53, 141), (53, 142), (53, 143), (53, 144), (53,
    145), (53, 146), (53, 147)]

/-- The flag-pair coordinate page beginning at representative 2112. -/
def points2112 : Array (ℕ × ℕ) := #[(53, 148), (53, 149), (53, 150), (53, 151), (53, 226), (53,
    227), (53, 229), (53, 230), (53, 232), (53, 234), (53, 235), (53, 237), (53, 238), (53,
    239), (53, 241), (53, 243), (53, 244), (53, 246), (53, 247), (53, 249), (53, 250), (53,
    252), (53, 253), (53, 255), (53, 256), (53, 257), (53, 259), (53, 260), (53, 262), (53,
    263), (53, 265), (53, 266)]

/-- The flag-pair coordinate page beginning at representative 2144. -/
def points2144 : Array (ℕ × ℕ) := #[(53, 268), (53, 269), (53, 271), (53, 272), (53, 274), (53,
    275), (53, 276), (53, 278), (53, 279), (53, 281), (53, 282), (53, 284), (53, 285), (53,
    287), (53, 288), (53, 289), (53, 291), (53, 292), (53, 294), (53, 295), (53, 296), (53,
    298), (53, 299), (53, 300), (54, 54), (54, 55), (54, 56), (54, 57), (54, 58), (54, 59), (54,
    60), (54, 61)]

/-- The flag-pair coordinate page beginning at representative 2176. -/
def points2176 : Array (ℕ × ℕ) := #[(54, 62), (54, 63), (54, 65), (54, 66), (54, 67), (54, 68),
    (54, 69), (54, 70), (54, 71), (54, 72), (54, 73), (54, 74), (54, 75), (54, 76), (54, 77),
    (54, 91), (54, 93), (54, 94), (54, 95), (54, 96), (54, 97), (54, 98), (54, 99), (54, 100),
    (54, 101), (54, 102), (54, 104), (54, 105), (54, 106), (54, 107), (54, 108), (54, 109)]

/-- The flag-pair coordinate page beginning at representative 2208. -/
def points2208 : Array (ℕ × ℕ) := #[(54, 110), (54, 111), (54, 112), (54, 113), (54, 114), (54,
    115), (54, 116), (54, 117), (54, 118), (54, 119), (54, 120), (54, 121), (54, 122), (54,
    123), (54, 124), (54, 125), (54, 126), (54, 127), (54, 128), (54, 129), (54, 130), (54,
    131), (54, 132), (54, 133), (54, 134), (54, 135), (54, 136), (54, 137), (54, 138), (54,
    139), (54, 140), (54, 141)]

/-- The flag-pair coordinate page beginning at representative 2240. -/
def points2240 : Array (ℕ × ℕ) := #[(54, 142), (54, 143), (54, 144), (54, 145), (54, 146), (54,
    147), (54, 148), (54, 149), (54, 150), (54, 151), (54, 166), (54, 168), (54, 169), (54,
    170), (54, 171), (54, 172), (54, 173), (54, 174), (54, 175), (54, 177), (54, 179), (54,
    180), (54, 181), (54, 182), (54, 183), (54, 184), (54, 185), (54, 186), (54, 187), (54,
    188), (54, 189), (54, 190)]

/-- The flag-pair coordinate page beginning at representative 2272. -/
def points2272 : Array (ℕ × ℕ) := #[(54, 191), (54, 192), (54, 193), (54, 194), (54, 195), (54,
    196), (54, 197), (54, 198), (54, 199), (54, 200), (54, 201), (54, 202), (54, 203), (54,
    204), (54, 205), (54, 206), (54, 207), (54, 208), (54, 209), (54, 210), (54, 211), (54,
    212), (54, 213), (54, 214), (54, 215), (54, 216), (54, 217), (54, 218), (54, 219), (54,
    220), (54, 221), (54, 222)]

/-- The flag-pair coordinate page beginning at representative 2304. -/
def points2304 : Array (ℕ × ℕ) := #[(54, 223), (54, 224), (54, 225), (54, 226), (54, 227), (54,
    228), (54, 229), (54, 230), (54, 231), (54, 232), (54, 233), (54, 234), (54, 235), (54,
    236), (54, 237), (54, 238), (54, 239), (54, 240), (54, 241), (54, 242), (54, 243), (54,
    244), (54, 245), (54, 246), (54, 247), (54, 248), (54, 249), (54, 250), (54, 251), (54,
    252), (54, 253), (54, 254)]

/-- The flag-pair coordinate page beginning at representative 2336. -/
def points2336 : Array (ℕ × ℕ) := #[(54, 255), (54, 256), (54, 257), (54, 258), (54, 259), (54,
    260), (54, 261), (54, 262), (54, 263), (54, 264), (54, 265), (54, 266), (54, 267), (54,
    268), (54, 269), (54, 270), (54, 271), (54, 272), (54, 273), (54, 274), (54, 275), (54,
    276), (54, 277), (54, 278), (54, 279), (54, 280), (54, 281), (54, 282), (54, 283), (54,
    284), (54, 285), (54, 286)]

/-- The flag-pair coordinate page beginning at representative 2368. -/
def points2368 : Array (ℕ × ℕ) := #[(54, 287), (54, 288), (54, 289), (54, 290), (54, 291), (54,
    292), (54, 293), (54, 294), (54, 295), (54, 296), (54, 297), (54, 298), (54, 299), (54,
    300), (54, 301), (56, 56), (56, 57), (56, 58), (56, 60), (56, 61), (56, 62), (56, 67), (56,
    68), (56, 69), (56, 70), (56, 72), (56, 73), (56, 74), (56, 76), (56, 77), (56, 94), (56,
    95)]

/-- The flag-pair coordinate page beginning at representative 2400. -/
def points2400 : Array (ℕ × ℕ) := #[(56, 96), (56, 97), (56, 98), (56, 99), (56, 100), (56,
    101), (56, 105), (56, 106), (56, 107), (56, 108), (56, 109), (56, 110), (56, 111), (56,
    112), (56, 113), (56, 114), (56, 115), (56, 116), (56, 117), (56, 118), (56, 119), (56,
    120), (56, 121), (56, 122), (56, 123), (56, 124), (56, 125), (56, 126), (56, 127), (56,
    128), (56, 129), (56, 130)]

/-- The flag-pair coordinate page beginning at representative 2432. -/
def points2432 : Array (ℕ × ℕ) := #[(56, 131), (56, 132), (56, 133), (56, 134), (56, 135), (56,
    136), (56, 137), (56, 138), (56, 139), (56, 140), (56, 141), (56, 142), (56, 143), (56,
    144), (56, 145), (56, 146), (56, 147), (56, 148), (56, 149), (56, 150), (56, 151), (56,
    226), (56, 227), (56, 229), (56, 230), (56, 232), (56, 234), (56, 235), (56, 237), (56,
    238), (56, 239), (56, 241)]

/-- The flag-pair coordinate page beginning at representative 2464. -/
def points2464 : Array (ℕ × ℕ) := #[(56, 243), (56, 244), (56, 246), (56, 247), (56, 249), (56,
    250), (56, 252), (56, 253), (56, 255), (56, 256), (56, 257), (56, 259), (56, 260), (56,
    262), (56, 263), (56, 265), (56, 266), (56, 268), (56, 269), (56, 271), (56, 272), (56,
    274), (56, 275), (56, 276), (56, 278), (56, 279), (56, 281), (56, 282), (56, 284), (56,
    285), (56, 287), (56, 288)]

/-- The flag-pair coordinate page beginning at representative 2496. -/
def points2496 : Array (ℕ × ℕ) := #[(56, 289), (56, 291), (56, 292), (56, 294), (56, 295), (56,
    296), (56, 298), (56, 299), (56, 300), (57, 57), (57, 58), (57, 60), (57, 61), (57, 62),
    (57, 68), (57, 69), (57, 70), (57, 72), (57, 73), (57, 74), (57, 76), (57, 77), (57, 95),
    (57, 96), (57, 97), (57, 98), (57, 99), (57, 100), (57, 101), (57, 106), (57, 107), (57,
    108)]

/-- The flag-pair coordinate page beginning at representative 2528. -/
def points2528 : Array (ℕ × ℕ) := #[(57, 109), (57, 110), (57, 111), (57, 112), (57, 113), (57,
    114), (57, 115), (57, 116), (57, 117), (57, 118), (57, 119), (57, 120), (57, 121), (57,
    122), (57, 123), (57, 124), (57, 125), (57, 126), (57, 127), (57, 128), (57, 129), (57,
    130), (57, 131), (57, 132), (57, 133), (57, 134), (57, 135), (57, 136), (57, 137), (57,
    138), (57, 139), (57, 140)]

/-- The flag-pair coordinate page beginning at representative 2560. -/
def points2560 : Array (ℕ × ℕ) := #[(57, 141), (57, 142), (57, 143), (57, 144), (57, 145), (57,
    146), (57, 147), (57, 148), (57, 149), (57, 150), (57, 151), (57, 226), (57, 227), (57,
    229), (57, 230), (57, 232), (57, 234), (57, 235), (57, 237), (57, 238), (57, 239), (57,
    241), (57, 243), (57, 244), (57, 246), (57, 247), (57, 249), (57, 250), (57, 252), (57,
    253), (57, 255), (57, 256)]

/-- The flag-pair coordinate page beginning at representative 2592. -/
def points2592 : Array (ℕ × ℕ) := #[(57, 257), (57, 259), (57, 260), (57, 262), (57, 263), (57,
    265), (57, 266), (57, 268), (57, 269), (57, 271), (57, 272), (57, 274), (57, 275), (57,
    276), (57, 278), (57, 279), (57, 281), (57, 282), (57, 284), (57, 285), (57, 287), (57,
    288), (57, 289), (57, 291), (57, 292), (57, 294), (57, 295), (57, 296), (57, 298), (57,
    299), (57, 300), (58, 58)]

/-- The flag-pair coordinate page beginning at representative 2624. -/
def points2624 : Array (ℕ × ℕ) := #[(58, 59), (58, 60), (58, 62), (58, 63), (58, 68), (58, 69),
    (58, 70), (58, 71), (58, 72), (58, 73), (58, 74), (58, 75), (58, 76), (58, 77), (58, 95),
    (58, 97), (58, 98), (58, 99), (58, 101), (58, 106), (58, 107), (58, 108), (58, 109), (58,
    110), (58, 111), (58, 112), (58, 113), (58, 114), (58, 115), (58, 116), (58, 117), (58, 118)
    ]

/-- The flag-pair coordinate page beginning at representative 2656. -/
def points2656 : Array (ℕ × ℕ) := #[(58, 119), (58, 120), (58, 121), (58, 122), (58, 123), (58,
    124), (58, 125), (58, 126), (58, 127), (58, 128), (58, 129), (58, 130), (58, 131), (58,
    132), (58, 133), (58, 134), (58, 135), (58, 136), (58, 137), (58, 138), (58, 139), (58,
    140), (58, 141), (58, 142), (58, 143), (58, 144), (58, 145), (58, 146), (58, 147), (58,
    148), (58, 149), (58, 150)]

/-- The flag-pair coordinate page beginning at representative 2688. -/
def points2688 : Array (ℕ × ℕ) := #[(58, 151), (58, 170), (58, 172), (58, 174), (58, 180), (58,
    181), (58, 182), (58, 183), (58, 184), (58, 185), (58, 186), (58, 187), (58, 188), (58,
    189), (58, 190), (58, 191), (58, 192), (58, 193), (58, 194), (58, 195), (58, 196), (58,
    197), (58, 198), (58, 199), (58, 200), (58, 201), (58, 202), (58, 203), (58, 204), (58,
    205), (58, 206), (58, 207)]

/-- The flag-pair coordinate page beginning at representative 2720. -/
def points2720 : Array (ℕ × ℕ) := #[(58, 208), (58, 209), (58, 210), (58, 211), (58, 212), (58,
    213), (58, 214), (58, 215), (58, 216), (58, 217), (58, 218), (58, 219), (58, 220), (58,
    221), (58, 222), (58, 223), (58, 224), (58, 225), (58, 226), (58, 227), (58, 228), (58,
    229), (58, 230), (58, 231), (58, 232), (58, 233), (58, 234), (58, 235), (58, 236), (58,
    237), (58, 238), (58, 239)]

/-- The flag-pair coordinate page beginning at representative 2752. -/
def points2752 : Array (ℕ × ℕ) := #[(58, 240), (58, 241), (58, 242), (58, 243), (58, 244), (58,
    245), (58, 246), (58, 247), (58, 248), (58, 249), (58, 250), (58, 251), (58, 252), (58,
    253), (58, 254), (58, 255), (58, 256), (58, 257), (58, 258), (58, 259), (58, 260), (58,
    261), (58, 262), (58, 263), (58, 264), (58, 265), (58, 266), (58, 267), (58, 268), (58,
    269), (58, 270), (58, 271)]

/-- The flag-pair coordinate page beginning at representative 2784. -/
def points2784 : Array (ℕ × ℕ) := #[(58, 272), (58, 273), (58, 274), (58, 275), (58, 276), (58,
    277), (58, 278), (58, 279), (58, 280), (58, 281), (58, 282), (58, 283), (58, 284), (58,
    285), (58, 286), (58, 287), (58, 288), (58, 289), (58, 290), (58, 291), (58, 292), (58,
    293), (58, 294), (58, 295), (58, 296), (58, 297), (58, 298), (58, 299), (58, 300), (58,
    301), (60, 60), (60, 68)]

/-- The flag-pair coordinate page beginning at representative 2816. -/
def points2816 : Array (ℕ × ℕ) := #[(60, 69), (60, 70), (60, 72), (60, 73), (60, 74), (60, 76),
    (60, 77), (60, 98), (60, 106), (60, 107), (60, 108), (60, 109), (60, 110), (60, 111), (60,
    112), (60, 113), (60, 114), (60, 115), (60, 116), (60, 117), (60, 118), (60, 119), (60,
    120), (60, 121), (60, 122), (60, 123), (60, 124), (60, 125), (60, 126), (60, 127), (60,
    128), (60, 129)]

/-- The flag-pair coordinate page beginning at representative 2848. -/
def points2848 : Array (ℕ × ℕ) := #[(60, 130), (60, 131), (60, 132), (60, 133), (60, 134), (60,
    135), (60, 136), (60, 137), (60, 138), (60, 139), (60, 140), (60, 141), (60, 142), (60,
    143), (60, 144), (60, 145), (60, 146), (60, 147), (60, 148), (60, 149), (60, 150), (60,
    151), (60, 226), (60, 227), (60, 229), (60, 230), (60, 232), (60, 234), (60, 235), (60,
    237), (60, 238), (60, 239)]

/-- The flag-pair coordinate page beginning at representative 2880. -/
def points2880 : Array (ℕ × ℕ) := #[(60, 241), (60, 243), (60, 244), (60, 246), (60, 247), (60,
    249), (60, 250), (60, 252), (60, 253), (60, 255), (60, 256), (60, 257), (60, 259), (60,
    260), (60, 262), (60, 263), (60, 265), (60, 266), (60, 268), (60, 269), (60, 271), (60,
    272), (60, 274), (60, 275), (60, 276), (60, 278), (60, 279), (60, 281), (60, 282), (60,
    284), (60, 285), (60, 287)]

/-- The flag-pair coordinate page beginning at representative 2912. -/
def points2912 : Array (ℕ × ℕ) := #[(60, 288), (60, 289), (60, 291), (60, 292), (60, 294), (60,
    295), (60, 296), (60, 298), (60, 299), (60, 300), (69, 69), (69, 70), (69, 72), (69, 73),
    (69, 74), (69, 76), (69, 77), (69, 107), (69, 108), (69, 109), (69, 110), (69, 111), (69,
    112), (69, 113), (69, 114), (69, 115), (69, 116), (69, 117), (69, 118), (69, 119), (69,
    120), (69, 121)]

/-- The flag-pair coordinate page beginning at representative 2944. -/
def points2944 : Array (ℕ × ℕ) := #[(69, 122), (69, 123), (69, 124), (69, 125), (69, 126), (69,
    127), (69, 128), (69, 129), (69, 130), (69, 131), (69, 132), (69, 133), (69, 134), (69,
    135), (69, 136), (69, 137), (69, 138), (69, 139), (69, 140), (69, 141), (69, 142), (69,
    143), (69, 144), (69, 145), (69, 146), (69, 147), (69, 148), (69, 149), (69, 150), (69,
    151), (69, 226), (69, 227)]

/-- The flag-pair coordinate page beginning at representative 2976. -/
def points2976 : Array (ℕ × ℕ) := #[(69, 229), (69, 230), (69, 232), (69, 234), (69, 235), (69,
    237), (69, 238), (69, 239), (69, 241), (69, 243), (69, 244), (69, 246), (69, 247), (69,
    249), (69, 250), (69, 252), (69, 253), (69, 255), (69, 256), (69, 257), (69, 259), (69,
    260), (69, 262), (69, 263), (69, 265), (69, 266), (69, 268), (69, 269), (69, 271), (69,
    272), (69, 274), (69, 275)]

/-- The flag-pair coordinate page beginning at representative 3008. -/
def points3008 : Array (ℕ × ℕ) := #[(69, 276), (69, 278), (69, 279), (69, 281), (69, 282), (69,
    284), (69, 285), (69, 287), (69, 288), (69, 289), (69, 291), (69, 292), (69, 294), (69,
    295), (69, 296), (69, 298), (69, 299), (69, 300), (70, 70), (70, 71), (70, 72), (70, 74),
    (70, 75), (70, 76), (70, 77), (70, 107), (70, 109), (70, 110), (70, 111), (70, 113), (70,
    114), (70, 115)]

/-- The flag-pair coordinate page beginning at representative 3040. -/
def points3040 : Array (ℕ × ℕ) := #[(70, 116), (70, 117), (70, 118), (70, 119), (70, 120), (70,
    121), (70, 122), (70, 123), (70, 124), (70, 125), (70, 126), (70, 127), (70, 128), (70,
    129), (70, 130), (70, 131), (70, 132), (70, 133), (70, 134), (70, 135), (70, 136), (70,
    137), (70, 138), (70, 139), (70, 140), (70, 141), (70, 142), (70, 143), (70, 144), (70,
    145), (70, 146), (70, 147)]

/-- The flag-pair coordinate page beginning at representative 3072. -/
def points3072 : Array (ℕ × ℕ) := #[(70, 148), (70, 149), (70, 150), (70, 151), (70, 182), (70,
    184), (70, 186), (70, 188), (70, 189), (70, 190), (70, 191), (70, 192), (70, 193), (70,
    194), (70, 195), (70, 196), (70, 197), (70, 198), (70, 199), (70, 200), (70, 201), (70,
    202), (70, 203), (70, 204), (70, 205), (70, 206), (70, 207), (70, 208), (70, 209), (70,
    210), (70, 211), (70, 212)]

/-- The flag-pair coordinate page beginning at representative 3104. -/
def points3104 : Array (ℕ × ℕ) := #[(70, 213), (70, 214), (70, 215), (70, 216), (70, 217), (70,
    218), (70, 219), (70, 220), (70, 221), (70, 222), (70, 223), (70, 224), (70, 225), (70,
    226), (70, 227), (70, 228), (70, 229), (70, 230), (70, 231), (70, 232), (70, 233), (70,
    234), (70, 235), (70, 236), (70, 237), (70, 238), (70, 239), (70, 240), (70, 241), (70,
    242), (70, 243), (70, 244)]

/-- The flag-pair coordinate page beginning at representative 3136. -/
def points3136 : Array (ℕ × ℕ) := #[(70, 245), (70, 246), (70, 247), (70, 248), (70, 249), (70,
    250), (70, 251), (70, 252), (70, 253), (70, 254), (70, 255), (70, 256), (70, 257), (70,
    258), (70, 259), (70, 260), (70, 261), (70, 262), (70, 263), (70, 264), (70, 265), (70,
    266), (70, 267), (70, 268), (70, 269), (70, 270), (70, 271), (70, 272), (70, 273), (70,
    274), (70, 275), (70, 276)]

/-- The flag-pair coordinate page beginning at representative 3168. -/
def points3168 : Array (ℕ × ℕ) := #[(70, 277), (70, 278), (70, 279), (70, 280), (70, 281), (70,
    282), (70, 283), (70, 284), (70, 285), (70, 286), (70, 287), (70, 288), (70, 289), (70,
    290), (70, 291), (70, 292), (70, 293), (70, 294), (70, 295), (70, 296), (70, 297), (70,
    298), (70, 299), (70, 300), (70, 301), (72, 72), (72, 76), (72, 77), (72, 110), (72, 114),
    (72, 115), (72, 116)]

/-- The flag-pair coordinate page beginning at representative 3200. -/
def points3200 : Array (ℕ × ℕ) := #[(72, 117), (72, 118), (72, 119), (72, 120), (72, 121), (72,
    122), (72, 123), (72, 124), (72, 125), (72, 126), (72, 127), (72, 128), (72, 129), (72,
    130), (72, 131), (72, 132), (72, 133), (72, 134), (72, 135), (72, 136), (72, 137), (72,
    138), (72, 139), (72, 140), (72, 141), (72, 142), (72, 143), (72, 144), (72, 145), (72,
    146), (72, 147), (72, 148)]

/-- The flag-pair coordinate page beginning at representative 3232. -/
def points3232 : Array (ℕ × ℕ) := #[(72, 149), (72, 150), (72, 151), (72, 226), (72, 227), (72,
    229), (72, 230), (72, 232), (72, 234), (72, 235), (72, 237), (72, 238), (72, 239), (72,
    241), (72, 243), (72, 244), (72, 246), (72, 247), (72, 249), (72, 250), (72, 252), (72,
    253), (72, 255), (72, 256), (72, 257), (72, 259), (72, 260), (72, 262), (72, 263), (72,
    265), (72, 266), (72, 268)]

/-- The flag-pair coordinate page beginning at representative 3264. -/
def points3264 : Array (ℕ × ℕ) := #[(72, 269), (72, 271), (72, 272), (72, 274), (72, 275), (72,
    276), (72, 278), (72, 279), (72, 281), (72, 282), (72, 284), (72, 285), (72, 287), (72,
    288), (72, 289), (72, 291), (72, 292), (72, 294), (72, 295), (72, 296), (72, 298), (72,
    299), (72, 300), (77, 77), (77, 115), (77, 116), (77, 117), (77, 118), (77, 122), (77, 123),
    (77, 124), (77, 125)]

/-- The flag-pair coordinate page beginning at representative 3296. -/
def points3296 : Array (ℕ × ℕ) := #[(77, 126), (77, 127), (77, 128), (77, 129), (77, 130), (77,
    131), (77, 132), (77, 142), (77, 143), (77, 144), (77, 145), (77, 150), (77, 151), (77,
    226), (77, 227), (77, 232), (77, 234), (77, 235), (77, 237), (77, 238), (77, 239), (77,
    241), (77, 252), (77, 253), (77, 255), (77, 260), (77, 262), (77, 263), (77, 268), (77,
    269), (77, 271), (77, 272)]

/-- The flag-pair coordinate page beginning at representative 3328. -/
def points3328 : Array (ℕ × ℕ) := #[(77, 274), (77, 275), (77, 276), (77, 278), (77, 279), (77,
    291), (77, 292), (77, 294), (77, 299), (77, 300), (116, 116), (116, 117), (116, 118), (116,
    119), (116, 120), (116, 121), (116, 122), (116, 123), (116, 124), (116, 125), (116, 126),
    (116, 127), (116, 128), (116, 129), (116, 130), (116, 131), (116, 132), (116, 133), (116,
    134), (116, 135), (116, 136), (116, 137)]

/-- The flag-pair coordinate page beginning at representative 3360. -/
def points3360 : Array (ℕ × ℕ) := #[(116, 138), (116, 139), (116, 140), (116, 141), (116, 142),
    (116, 143), (116, 144), (116, 145), (116, 146), (116, 147), (116, 148), (116, 149), (116,
    150), (116, 151), (116, 190), (116, 191), (116, 192), (116, 193), (116, 194), (116, 195),
    (116, 196), (116, 197), (116, 198), (116, 199), (116, 200), (116, 201), (116, 202), (116,
    203), (116, 204), (116, 205), (116, 206), (116, 207)]

/-- The flag-pair coordinate page beginning at representative 3392. -/
def points3392 : Array (ℕ × ℕ) := #[(116, 208), (116, 209), (116, 210), (116, 211), (116, 212),
    (116, 213), (116, 214), (116, 215), (116, 216), (116, 217), (116, 218), (116, 219), (116,
    220), (116, 221), (116, 222), (116, 223), (116, 224), (116, 225), (116, 226), (116, 228),
    (116, 229), (116, 231), (116, 232), (116, 233), (116, 234), (116, 235), (116, 236), (116,
    237), (116, 238), (116, 239), (116, 240), (116, 241)]

/-- The flag-pair coordinate page beginning at representative 3424. -/
def points3424 : Array (ℕ × ℕ) := #[(116, 242), (116, 243), (116, 244), (116, 245), (116, 246),
    (116, 247), (116, 248), (116, 249), (116, 250), (116, 251), (116, 252), (116, 253), (116,
    254), (116, 255), (116, 256), (116, 257), (116, 258), (116, 259), (116, 260), (116, 261),
    (116, 262), (116, 263), (116, 264), (116, 265), (116, 266), (116, 267), (116, 268), (116,
    269), (116, 270), (116, 271), (116, 272), (116, 273)]

/-- The flag-pair coordinate page beginning at representative 3456. -/
def points3456 : Array (ℕ × ℕ) := #[(116, 274), (116, 275), (116, 276), (116, 277), (116, 278),
    (116, 279), (116, 280), (116, 281), (116, 282), (116, 283), (116, 284), (116, 285), (116,
    286), (116, 287), (116, 288), (116, 289), (116, 290), (116, 291), (116, 292), (116, 293),
    (116, 294), (116, 295), (116, 296), (116, 297), (116, 298), (116, 299), (116, 300), (116,
    301), (118, 118), (118, 121), (118, 122), (118, 124)]

/-- The flag-pair coordinate page beginning at representative 3488. -/
def points3488 : Array (ℕ × ℕ) := #[(118, 126), (118, 127), (118, 128), (118, 130), (118, 131),
    (118, 133), (118, 135), (118, 136), (118, 138), (118, 139), (118, 140), (118, 142), (118,
    144), (118, 145), (118, 146), (118, 148), (118, 149), (118, 150), (118, 191), (118, 194),
    (118, 196), (118, 197), (118, 198), (118, 199), (118, 200), (118, 201), (118, 202), (118,
    203), (118, 204), (118, 205), (118, 206), (118, 207)]

/-- The flag-pair coordinate page beginning at representative 3520. -/
def points3520 : Array (ℕ × ℕ) := #[(118, 208), (118, 209), (118, 210), (118, 211), (118, 212),
    (118, 213), (118, 214), (118, 215), (118, 216), (118, 217), (118, 218), (118, 219), (118,
    220), (118, 221), (118, 222), (118, 223), (118, 224), (118, 225), (118, 262), (118, 264),
    (118, 265), (118, 267), (118, 268), (118, 270), (118, 271), (118, 273), (118, 274), (118,
    275), (118, 277), (118, 278), (118, 280), (118, 281)]

/-- The flag-pair coordinate page beginning at representative 3552. -/
def points3552 : Array (ℕ × ℕ) := #[(118, 283), (118, 284), (118, 286), (118, 287), (118, 288),
    (118, 290), (118, 291), (118, 293), (118, 294), (118, 295), (118, 297), (118, 298), (118,
    299), (118, 301), (122, 122), (122, 123), (122, 124), (122, 125), (122, 126), (122, 127),
    (122, 128), (122, 129), (122, 130), (122, 131), (122, 132), (122, 142), (122, 143), (122,
    144), (122, 145), (122, 150), (122, 151), (122, 196)]

/-- The flag-pair coordinate page beginning at representative 3584. -/
def points3584 : Array (ℕ × ℕ) := #[(122, 197), (122, 198), (122, 199), (122, 200), (122, 201),
    (122, 202), (122, 203), (122, 204), (122, 205), (122, 206), (122, 216), (122, 217), (122,
    218), (122, 219), (122, 224), (122, 225), (122, 233), (122, 234), (122, 235), (122, 236),
    (122, 237), (122, 238), (122, 239), (122, 240), (122, 241), (122, 242), (122, 252), (122,
    253), (122, 254), (122, 255), (122, 260), (122, 261)]

/-- The flag-pair coordinate page beginning at representative 3616. -/
def points3616 : Array (ℕ × ℕ) := #[(122, 262), (122, 263), (122, 264), (122, 268), (122, 269),
    (122, 270), (122, 271), (122, 272), (122, 273), (122, 274), (122, 275), (122, 276), (122,
    277), (122, 278), (122, 279), (122, 280), (122, 291), (122, 292), (122, 293), (122, 294),
    (122, 299), (122, 300), (122, 301), (124, 124), (124, 125), (124, 126), (124, 127), (124,
    128), (124, 129), (124, 130), (124, 131), (124, 132)]

/-- The flag-pair coordinate page beginning at representative 3648. -/
def points3648 : Array (ℕ × ℕ) := #[(124, 133), (124, 134), (124, 135), (124, 136), (124, 137),
    (124, 138), (124, 139), (124, 140), (124, 141), (124, 142), (124, 143), (124, 144), (124,
    145), (124, 146), (124, 147), (124, 148), (124, 149), (124, 150), (124, 151), (124, 198),
    (124, 199), (124, 200), (124, 201), (124, 202), (124, 203), (124, 204), (124, 205), (124,
    206), (124, 207), (124, 208), (124, 209), (124, 210)]

/-- The flag-pair coordinate page beginning at representative 3680. -/
def points3680 : Array (ℕ × ℕ) := #[(124, 211), (124, 212), (124, 213), (124, 214), (124, 215),
    (124, 216), (124, 217), (124, 218), (124, 219), (124, 220), (124, 221), (124, 222), (124,
    223), (124, 224), (124, 225), (124, 234), (124, 236), (124, 237), (124, 238), (124, 239),
    (124, 240), (124, 241), (124, 242), (124, 243), (124, 244), (124, 245), (124, 246), (124,
    248), (124, 249), (124, 250), (124, 251), (124, 252)]

/-- The flag-pair coordinate page beginning at representative 3712. -/
def points3712 : Array (ℕ × ℕ) := #[(124, 253), (124, 254), (124, 255), (124, 256), (124, 257),
    (124, 258), (124, 259), (124, 260), (124, 261), (124, 262), (124, 263), (124, 264), (124,
    265), (124, 266), (124, 267), (124, 268), (124, 269), (124, 270), (124, 271), (124, 272),
    (124, 273), (124, 274), (124, 275), (124, 276), (124, 277), (124, 278), (124, 279), (124,
    280), (124, 281), (124, 282), (124, 283), (124, 284)]

/-- The flag-pair coordinate page beginning at representative 3744. -/
def points3744 : Array (ℕ × ℕ) := #[(124, 285), (124, 286), (124, 287), (124, 288), (124, 289),
    (124, 290), (124, 291), (124, 292), (124, 293), (124, 294), (124, 295), (124, 296), (124,
    297), (124, 298), (124, 299), (124, 300), (124, 301), (126, 126), (126, 127), (126, 128),
    (126, 130), (126, 131), (126, 133), (126, 135), (126, 138), (126, 139), (126, 140), (126,
    142), (126, 144), (126, 145), (126, 146), (126, 148)]

/-- The flag-pair coordinate page beginning at representative 3776. -/
def points3776 : Array (ℕ × ℕ) := #[(126, 149), (126, 150), (126, 199), (126, 201), (126, 202),
    (126, 203), (126, 204), (126, 205), (126, 206), (126, 207), (126, 208), (126, 209), (126,
    211), (126, 213), (126, 214), (126, 215), (126, 216), (126, 217), (126, 218), (126, 219),
    (126, 220), (126, 221), (126, 222), (126, 223), (126, 224), (126, 225), (126, 262), (126,
    264), (126, 265), (126, 267), (126, 268), (126, 270)]

/-- The flag-pair coordinate page beginning at representative 3808. -/
def points3808 : Array (ℕ × ℕ) := #[(126, 271), (126, 273), (126, 274), (126, 275), (126, 277),
    (126, 278), (126, 280), (126, 281), (126, 283), (126, 284), (126, 286), (126, 287), (126,
    288), (126, 290), (126, 291), (126, 293), (126, 294), (126, 295), (126, 297), (126, 298),
    (126, 299), (126, 301), (127, 127), (127, 128), (127, 130), (127, 131), (127, 133), (127,
    135), (127, 139), (127, 140), (127, 142), (127, 144)]

/-- The flag-pair coordinate page beginning at representative 3840. -/
def points3840 : Array (ℕ × ℕ) := #[(127, 145), (127, 146), (127, 148), (127, 149), (127, 150),
    (127, 201), (127, 202), (127, 203), (127, 204), (127, 205), (127, 206), (127, 207), (127,
    208), (127, 209), (127, 213), (127, 214), (127, 215), (127, 216), (127, 217), (127, 218),
    (127, 219), (127, 220), (127, 221), (127, 222), (127, 223), (127, 224), (127, 225), (127,
    262), (127, 264), (127, 265), (127, 267), (127, 268)]

/-- The flag-pair coordinate page beginning at representative 3872. -/
def points3872 : Array (ℕ × ℕ) := #[(127, 270), (127, 271), (127, 273), (127, 274), (127, 275),
    (127, 277), (127, 278), (127, 280), (127, 281), (127, 283), (127, 284), (127, 286), (127,
    287), (127, 288), (127, 290), (127, 291), (127, 293), (127, 294), (127, 295), (127, 297),
    (127, 298), (127, 299), (127, 301), (128, 128), (128, 129), (128, 130), (128, 131), (128,
    132), (128, 133), (128, 134), (128, 135), (128, 140)]

/-- The flag-pair coordinate page beginning at representative 3904. -/
def points3904 : Array (ℕ × ℕ) := #[(128, 141), (128, 142), (128, 143), (128, 144), (128, 145),
    (128, 146), (128, 147), (128, 148), (128, 149), (128, 150), (128, 151), (128, 202), (128,
    203), (128, 204), (128, 205), (128, 206), (128, 207), (128, 208), (128, 209), (128, 214),
    (128, 215), (128, 216), (128, 217), (128, 218), (128, 219), (128, 220), (128, 221), (128,
    222), (128, 223), (128, 224), (128, 225), (128, 238)]

/-- The flag-pair coordinate page beginning at representative 3936. -/
def points3936 : Array (ℕ × ℕ) := #[(128, 240), (128, 241), (128, 242), (128, 243), (128, 245),
    (128, 250), (128, 251), (128, 252), (128, 253), (128, 254), (128, 255), (128, 256), (128,
    257), (128, 258), (128, 259), (128, 260), (128, 261), (128, 262), (128, 263), (128, 264),
    (128, 265), (128, 266), (128, 267), (128, 268), (128, 269), (128, 270), (128, 271), (128,
    272), (128, 273), (128, 274), (128, 275), (128, 276)]

/-- The flag-pair coordinate page beginning at representative 3968. -/
def points3968 : Array (ℕ × ℕ) := #[(128, 277), (128, 278), (128, 279), (128, 280), (128, 281),
    (128, 282), (128, 283), (128, 284), (128, 285), (128, 286), (128, 287), (128, 288), (128,
    289), (128, 290), (128, 291), (128, 292), (128, 293), (128, 294), (128, 295), (128, 296),
    (128, 297), (128, 298), (128, 299), (128, 300), (128, 301), (130, 130), (130, 131), (130,
    135), (130, 140), (130, 142), (130, 144), (130, 145)]

/-- The flag-pair coordinate page beginning at representative 4000. -/
def points4000 : Array (ℕ × ℕ) := #[(130, 146), (130, 148), (130, 149), (130, 150), (130, 203),
    (130, 205), (130, 206), (130, 208), (130, 214), (130, 215), (130, 216), (130, 217), (130,
    218), (130, 219), (130, 220), (130, 221), (130, 222), (130, 223), (130, 224), (130, 225),
    (130, 262), (130, 264), (130, 265), (130, 267), (130, 268), (130, 270), (130, 271), (130,
    273), (130, 274), (130, 275), (130, 277), (130, 278)]

/-- The flag-pair coordinate page beginning at representative 4032. -/
def points4032 : Array (ℕ × ℕ) := #[(130, 280), (130, 281), (130, 283), (130, 284), (130, 286),
    (130, 287), (130, 288), (130, 290), (130, 291), (130, 293), (130, 294), (130, 295), (130,
    297), (130, 298), (130, 299), (130, 301), (131, 131), (131, 132), (131, 140), (131, 141),
    (131, 142), (131, 143), (131, 144), (131, 145), (131, 146), (131, 147), (131, 148), (131,
    149), (131, 150), (131, 151), (131, 205), (131, 206)]

/-- The flag-pair coordinate page beginning at representative 4064. -/
def points4064 : Array (ℕ × ℕ) := #[(131, 214), (131, 215), (131, 216), (131, 217), (131, 218),
    (131, 219), (131, 220), (131, 221), (131, 222), (131, 223), (131, 224), (131, 225), (131,
    242), (131, 251), (131, 252), (131, 253), (131, 254), (131, 255), (131, 256), (131, 257),
    (131, 258), (131, 259), (131, 260), (131, 261), (131, 262), (131, 263), (131, 264), (131,
    265), (131, 266), (131, 267), (131, 268), (131, 269)]

/-- The flag-pair coordinate page beginning at representative 4096. -/
def points4096 : Array (ℕ × ℕ) := #[(131, 270), (131, 271), (131, 272), (131, 273), (131, 274),
    (131, 275), (131, 276), (131, 277), (131, 278), (131, 279), (131, 280), (131, 281), (131,
    282), (131, 283), (131, 284), (131, 285), (131, 286), (131, 287), (131, 288), (131, 289),
    (131, 290), (131, 291), (131, 292), (131, 293), (131, 294), (131, 295), (131, 296), (131,
    297), (131, 298), (131, 299), (131, 300), (131, 301)]

/-- The flag-pair coordinate page beginning at representative 4128. -/
def points4128 : Array (ℕ × ℕ) := #[(142, 142), (142, 143), (142, 144), (142, 145), (142, 146),
    (142, 147), (142, 148), (142, 149), (142, 150), (142, 151), (142, 216), (142, 217), (142,
    218), (142, 219), (142, 220), (142, 221), (142, 222), (142, 223), (142, 224), (142, 225),
    (142, 252), (142, 254), (142, 255), (142, 256), (142, 258), (142, 259), (142, 260), (142,
    261), (142, 262), (142, 263), (142, 264), (142, 265)]

/-- The flag-pair coordinate page beginning at representative 4160. -/
def points4160 : Array (ℕ × ℕ) := #[(142, 266), (142, 267), (142, 268), (142, 269), (142, 270),
    (142, 271), (142, 272), (142, 273), (142, 274), (142, 275), (142, 276), (142, 277), (142,
    278), (142, 279), (142, 280), (142, 281), (142, 282), (142, 283), (142, 284), (142, 285),
    (142, 286), (142, 287), (142, 288), (142, 289), (142, 290), (142, 291), (142, 292), (142,
    293), (142, 294), (142, 295), (142, 296), (142, 297)]

/-- The flag-pair coordinate page beginning at representative 4192. -/
def points4192 : Array (ℕ × ℕ) := #[(142, 298), (142, 299), (142, 300), (142, 301), (144, 144),
    (144, 145), (144, 148), (144, 149), (144, 150), (144, 217), (144, 219), (144, 221), (144,
    223), (144, 224), (144, 225), (144, 262), (144, 264), (144, 265), (144, 267), (144, 268),
    (144, 270), (144, 271), (144, 273), (144, 274), (144, 275), (144, 277), (144, 278), (144,
    280), (144, 281), (144, 283), (144, 284), (144, 286)]

/-- The flag-pair coordinate page beginning at representative 4224. -/
def points4224 : Array (ℕ × ℕ) := #[(144, 287), (144, 288), (144, 290), (144, 291), (144, 293),
    (144, 294), (144, 295), (144, 297), (144, 298), (144, 299), (144, 301), (145, 145), (145,
    149), (145, 150), (145, 219), (145, 223), (145, 224), (145, 225), (145, 262), (145, 264),
    (145, 265), (145, 267), (145, 268), (145, 270), (145, 271), (145, 273), (145, 274), (145,
    275), (145, 277), (145, 278), (145, 280), (145, 281)]

/-- The flag-pair coordinate page beginning at representative 4256. -/
def points4256 : Array (ℕ × ℕ) := #[(145, 283), (145, 284), (145, 286), (145, 287), (145, 288),
    (145, 290), (145, 291), (145, 293), (145, 294), (145, 295), (145, 297), (145, 298), (145,
    299), (145, 301), (150, 150), (150, 151), (150, 224), (150, 225), (150, 261), (150, 262),
    (150, 263), (150, 264), (150, 268), (150, 269), (150, 270), (150, 271), (150, 272), (150,
    273), (150, 274), (150, 275), (150, 276), (150, 277)]

/-- The flag-pair coordinate page beginning at representative 4288. -/
def points4288 : Array (ℕ × ℕ) := #[(150, 278), (150, 279), (150, 280), (150, 291), (150, 292),
    (150, 293), (150, 294), (150, 299), (150, 300), (150, 301), (262, 262), (262, 263), (262,
    265), (262, 266), (262, 268), (262, 269), (262, 271), (262, 272), (262, 274), (262, 275),
    (262, 276), (262, 278), (262, 279), (262, 281), (262, 282), (262, 284), (262, 285), (262,
    287), (262, 288), (262, 289), (262, 291), (262, 292)]

/-- The flag-pair coordinate page beginning at representative 4320. -/
def points4320 : Array (ℕ × ℕ) := #[(262, 294), (262, 295), (262, 296), (262, 298), (262, 299),
    (262, 300), (268, 268), (268, 269), (268, 271), (268, 272), (268, 274), (268, 275), (268,
    276), (268, 278), (268, 279), (268, 291), (268, 292), (268, 294), (268, 299), (268, 300),
    (271, 271), (271, 272), (271, 274), (271, 275), (271, 276), (271, 278), (271, 279), (271,
    281), (271, 282), (271, 284), (271, 285), (271, 287)]

/-- The flag-pair coordinate page beginning at representative 4352. -/
def points4352 : Array (ℕ × ℕ) := #[(271, 288), (271, 289), (271, 291), (271, 292), (271, 294),
    (271, 295), (271, 296), (271, 298), (271, 299), (271, 300), (274, 274), (274, 275), (274,
    278), (274, 281), (274, 287), (274, 288), (274, 291), (274, 294), (274, 295), (274, 298),
    (274, 299), (275, 275), (275, 276), (275, 278), (275, 279), (275, 281), (275, 282), (275,
    288), (275, 289), (275, 291), (275, 292), (275, 294)]

/-- The flag-pair coordinate page beginning at representative 4384. -/
def points4384 : Array (ℕ × ℕ) := #[(275, 295), (275, 296), (275, 298), (275, 299), (275, 300),
    (278, 278), (278, 279), (278, 288), (278, 289), (278, 291), (278, 292), (278, 294), (278,
    295), (278, 296), (278, 298), (278, 299), (278, 300), (291, 291), (291, 292), (291, 294),
    (291, 295), (291, 296), (291, 298), (291, 299), (291, 300), (294, 294), (294, 298), (294,
    299), (299, 299), (299, 300)]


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
    points4384]

end EN.Certificate.ReplayFlagActions.Block333
end
end

/- EN.Certificate.ReplayFlagActions.Block333.Rows -/
section
/- EN.Certificate.ReplayFlagActions.Block333.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block333.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block333



open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (#[Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart,
    Representatives0192.representativesPart, Representatives0224.representativesPart,
    Representatives0256.representativesPart, Representatives0288.representativesPart,
    Representatives0320.representativesPart, Representatives0352.representativesPart,
    Representatives0384.representativesPart, Representatives0416.representativesPart,
    Representatives0448.representativesPart, Representatives0480.representativesPart,
    Representatives0512.representativesPart, Representatives0544.representativesPart,
    Representatives0576.representativesPart, Representatives0608.representativesPart,
    Representatives0640.representativesPart, Representatives0672.representativesPart,
    Representatives0704.representativesPart, Representatives0736.representativesPart,
    Representatives0768.representativesPart, Representatives0800.representativesPart,
    Representatives0832.representativesPart, Representatives0864.representativesPart,
    Representatives0896.representativesPart, Representatives0928.representativesPart,
    Representatives0960.representativesPart, Representatives0992.representativesPart,
    Representatives1024.representativesPart, Representatives1056.representativesPart,
    Representatives1088.representativesPart, Representatives1120.representativesPart,
    Representatives1152.representativesPart, Representatives1184.representativesPart,
    Representatives1216.representativesPart, Representatives1248.representativesPart,
    Representatives1280.representativesPart, Representatives1312.representativesPart,
    Representatives1344.representativesPart, Representatives1376.representativesPart,
    Representatives1408.representativesPart, Representatives1440.representativesPart,
    Representatives1472.representativesPart, Representatives1504.representativesPart,
    Representatives1536.representativesPart, Representatives1568.representativesPart,
    Representatives1600.representativesPart, Representatives1632.representativesPart,
    Representatives1664.representativesPart, Representatives1696.representativesPart,
    Representatives1728.representativesPart, Representatives1760.representativesPart,
    Representatives1792.representativesPart, Representatives1824.representativesPart,
    Representatives1856.representativesPart, Representatives1888.representativesPart,
    Representatives1920.representativesPart, Representatives1952.representativesPart,
    Representatives1984.representativesPart, Representatives2016.representativesPart,
    Representatives2048.representativesPart, Representatives2080.representativesPart,
    Representatives2112.representativesPart, Representatives2144.representativesPart,
    Representatives2176.representativesPart, Representatives2208.representativesPart,
    Representatives2240.representativesPart, Representatives2272.representativesPart,
    Representatives2304.representativesPart, Representatives2336.representativesPart,
    Representatives2368.representativesPart, Representatives2400.representativesPart,
    Representatives2432.representativesPart, Representatives2464.representativesPart,
    Representatives2496.representativesPart, Representatives2528.representativesPart,
    Representatives2560.representativesPart, Representatives2592.representativesPart,
    Representatives2624.representativesPart, Representatives2656.representativesPart,
    Representatives2688.representativesPart, Representatives2720.representativesPart,
    Representatives2752.representativesPart, Representatives2784.representativesPart,
    Representatives2816.representativesPart, Representatives2848.representativesPart,
    Representatives2880.representativesPart, Representatives2912.representativesPart,
    Representatives2944.representativesPart, Representatives2976.representativesPart,
    Representatives3008.representativesPart, Representatives3040.representativesPart,
    Representatives3072.representativesPart, Representatives3104.representativesPart,
    Representatives3136.representativesPart, Representatives3168.representativesPart,
    Representatives3200.representativesPart, Representatives3232.representativesPart,
    Representatives3264.representativesPart, Representatives3296.representativesPart,
    Representatives3328.representativesPart, Representatives3360.representativesPart,
    Representatives3392.representativesPart, Representatives3424.representativesPart,
    Representatives3456.representativesPart, Representatives3488.representativesPart,
    Representatives3520.representativesPart, Representatives3552.representativesPart,
    Representatives3584.representativesPart, Representatives3616.representativesPart,
    Representatives3648.representativesPart, Representatives3680.representativesPart,
    Representatives3712.representativesPart, Representatives3744.representativesPart,
    Representatives3776.representativesPart, Representatives3808.representativesPart,
    Representatives3840.representativesPart, Representatives3872.representativesPart,
    Representatives3904.representativesPart, Representatives3936.representativesPart,
    Representatives3968.representativesPart, Representatives4000.representativesPart,
    Representatives4032.representativesPart, Representatives4064.representativesPart,
    Representatives4096.representativesPart, Representatives4128.representativesPart,
    Representatives4160.representativesPart, Representatives4192.representativesPart,
    Representatives4224.representativesPart, Representatives4256.representativesPart,
    Representatives4288.representativesPart, Representatives4320.representativesPart,
    Representatives4352.representativesPart, Representatives4384.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block333
end
end

/- EN.Certificate.ReplayFlagActions.Block333.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block333



open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction


theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := Representatives0000.representativesPart
  coordinates := points0000
  checked := coordinatesOfList Representatives0000.representativesPart points0000 (by checked_rfl)
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := points0032
  checked := coordinatesOfList Representatives0032.representativesPart points0032 (by checked_rfl)
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := points0064
  checked := coordinatesOfList Representatives0064.representativesPart points0064 (by checked_rfl)
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := points0096
  checked := coordinatesOfList Representatives0096.representativesPart points0096 (by checked_rfl)
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := points0128
  checked := coordinatesOfList Representatives0128.representativesPart points0128 (by checked_rfl)
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := points0160
  checked := coordinatesOfList Representatives0160.representativesPart points0160 (by checked_rfl)
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := points0192
  checked := coordinatesOfList Representatives0192.representativesPart points0192 (by checked_rfl)
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := points0224
  checked := coordinatesOfList Representatives0224.representativesPart points0224 (by checked_rfl)
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := points0256
  checked := coordinatesOfList Representatives0256.representativesPart points0256 (by checked_rfl)
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := points0288
  checked := coordinatesOfList Representatives0288.representativesPart points0288 (by checked_rfl)
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := points0320
  checked := coordinatesOfList Representatives0320.representativesPart points0320 (by checked_rfl)
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := points0352
  checked := coordinatesOfList Representatives0352.representativesPart points0352 (by checked_rfl)
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := points0384
  checked := coordinatesOfList Representatives0384.representativesPart points0384 (by checked_rfl)
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := points0416
  checked := coordinatesOfList Representatives0416.representativesPart points0416 (by checked_rfl)
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := points0448
  checked := coordinatesOfList Representatives0448.representativesPart points0448 (by checked_rfl)
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := points0480
  checked := coordinatesOfList Representatives0480.representativesPart points0480 (by checked_rfl)
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := points0512
  checked := coordinatesOfList Representatives0512.representativesPart points0512 (by checked_rfl)
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := points0544
  checked := coordinatesOfList Representatives0544.representativesPart points0544 (by checked_rfl)
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := points0576
  checked := coordinatesOfList Representatives0576.representativesPart points0576 (by checked_rfl)
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := points0608
  checked := coordinatesOfList Representatives0608.representativesPart points0608 (by checked_rfl)
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := points0640
  checked := coordinatesOfList Representatives0640.representativesPart points0640 (by checked_rfl)
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := points0672
  checked := coordinatesOfList Representatives0672.representativesPart points0672 (by checked_rfl)
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := points0704
  checked := coordinatesOfList Representatives0704.representativesPart points0704 (by checked_rfl)
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := points0736
  checked := coordinatesOfList Representatives0736.representativesPart points0736 (by checked_rfl)
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := points0768
  checked := coordinatesOfList Representatives0768.representativesPart points0768 (by checked_rfl)
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := points0800
  checked := coordinatesOfList Representatives0800.representativesPart points0800 (by checked_rfl)
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := points0832
  checked := coordinatesOfList Representatives0832.representativesPart points0832 (by checked_rfl)
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := points0864
  checked := coordinatesOfList Representatives0864.representativesPart points0864 (by checked_rfl)
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := points0896
  checked := coordinatesOfList Representatives0896.representativesPart points0896 (by checked_rfl)
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := points0928
  checked := coordinatesOfList Representatives0928.representativesPart points0928 (by checked_rfl)
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := points0960
  checked := coordinatesOfList Representatives0960.representativesPart points0960 (by checked_rfl)
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := points0992
  checked := coordinatesOfList Representatives0992.representativesPart points0992 (by checked_rfl)
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := points1024
  checked := coordinatesOfList Representatives1024.representativesPart points1024 (by checked_rfl)
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := points1056
  checked := coordinatesOfList Representatives1056.representativesPart points1056 (by checked_rfl)
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := points1088
  checked := coordinatesOfList Representatives1088.representativesPart points1088 (by checked_rfl)
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := points1120
  checked := coordinatesOfList Representatives1120.representativesPart points1120 (by checked_rfl)
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := points1152
  checked := coordinatesOfList Representatives1152.representativesPart points1152 (by checked_rfl)
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := points1184
  checked := coordinatesOfList Representatives1184.representativesPart points1184 (by checked_rfl)
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := points1216
  checked := coordinatesOfList Representatives1216.representativesPart points1216 (by checked_rfl)
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := points1248
  checked := coordinatesOfList Representatives1248.representativesPart points1248 (by checked_rfl)
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := points1280
  checked := coordinatesOfList Representatives1280.representativesPart points1280 (by checked_rfl)
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := points1312
  checked := coordinatesOfList Representatives1312.representativesPart points1312 (by checked_rfl)
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := points1344
  checked := coordinatesOfList Representatives1344.representativesPart points1344 (by checked_rfl)
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := points1376
  checked := coordinatesOfList Representatives1376.representativesPart points1376 (by checked_rfl)
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := points1408
  checked := coordinatesOfList Representatives1408.representativesPart points1408 (by checked_rfl)
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := points1440
  checked := coordinatesOfList Representatives1440.representativesPart points1440 (by checked_rfl)
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := points1472
  checked := coordinatesOfList Representatives1472.representativesPart points1472 (by checked_rfl)
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := points1504
  checked := coordinatesOfList Representatives1504.representativesPart points1504 (by checked_rfl)
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := points1536
  checked := coordinatesOfList Representatives1536.representativesPart points1536 (by checked_rfl)
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := points1568
  checked := coordinatesOfList Representatives1568.representativesPart points1568 (by checked_rfl)
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := points1600
  checked := coordinatesOfList Representatives1600.representativesPart points1600 (by checked_rfl)
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := points1632
  checked := coordinatesOfList Representatives1632.representativesPart points1632 (by checked_rfl)
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := points1664
  checked := coordinatesOfList Representatives1664.representativesPart points1664 (by checked_rfl)
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := points1696
  checked := coordinatesOfList Representatives1696.representativesPart points1696 (by checked_rfl)
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := points1728
  checked := coordinatesOfList Representatives1728.representativesPart points1728 (by checked_rfl)
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := points1760
  checked := coordinatesOfList Representatives1760.representativesPart points1760 (by checked_rfl)
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := points1792
  checked := coordinatesOfList Representatives1792.representativesPart points1792 (by checked_rfl)
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := points1824
  checked := coordinatesOfList Representatives1824.representativesPart points1824 (by checked_rfl)
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := points1856
  checked := coordinatesOfList Representatives1856.representativesPart points1856 (by checked_rfl)
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := points1888
  checked := coordinatesOfList Representatives1888.representativesPart points1888 (by checked_rfl)
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := points1920
  checked := coordinatesOfList Representatives1920.representativesPart points1920 (by checked_rfl)
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := points1952
  checked := coordinatesOfList Representatives1952.representativesPart points1952 (by checked_rfl)
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := points1984
  checked := coordinatesOfList Representatives1984.representativesPart points1984 (by checked_rfl)
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := points2016
  checked := coordinatesOfList Representatives2016.representativesPart points2016 (by checked_rfl)
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := points2048
  checked := coordinatesOfList Representatives2048.representativesPart points2048 (by checked_rfl)
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := points2080
  checked := coordinatesOfList Representatives2080.representativesPart points2080 (by checked_rfl)
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := points2112
  checked := coordinatesOfList Representatives2112.representativesPart points2112 (by checked_rfl)
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := points2144
  checked := coordinatesOfList Representatives2144.representativesPart points2144 (by checked_rfl)
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := points2176
  checked := coordinatesOfList Representatives2176.representativesPart points2176 (by checked_rfl)
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := points2208
  checked := coordinatesOfList Representatives2208.representativesPart points2208 (by checked_rfl)
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := points2240
  checked := coordinatesOfList Representatives2240.representativesPart points2240 (by checked_rfl)
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := points2272
  checked := coordinatesOfList Representatives2272.representativesPart points2272 (by checked_rfl)
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := points2304
  checked := coordinatesOfList Representatives2304.representativesPart points2304 (by checked_rfl)
/-- The data at page 2336 of the chunked certificate array. -/
def page2336 : RepresentativePage block root flagsPresent where
  representatives := Representatives2336.representativesPart
  coordinates := points2336
  checked := coordinatesOfList Representatives2336.representativesPart points2336 (by checked_rfl)
/-- The data at page 2368 of the chunked certificate array. -/
def page2368 : RepresentativePage block root flagsPresent where
  representatives := Representatives2368.representativesPart
  coordinates := points2368
  checked := coordinatesOfList Representatives2368.representativesPart points2368 (by checked_rfl)
/-- The data at page 2400 of the chunked certificate array. -/
def page2400 : RepresentativePage block root flagsPresent where
  representatives := Representatives2400.representativesPart
  coordinates := points2400
  checked := coordinatesOfList Representatives2400.representativesPart points2400 (by checked_rfl)
/-- The data at page 2432 of the chunked certificate array. -/
def page2432 : RepresentativePage block root flagsPresent where
  representatives := Representatives2432.representativesPart
  coordinates := points2432
  checked := coordinatesOfList Representatives2432.representativesPart points2432 (by checked_rfl)
/-- The data at page 2464 of the chunked certificate array. -/
def page2464 : RepresentativePage block root flagsPresent where
  representatives := Representatives2464.representativesPart
  coordinates := points2464
  checked := coordinatesOfList Representatives2464.representativesPart points2464 (by checked_rfl)
/-- The data at page 2496 of the chunked certificate array. -/
def page2496 : RepresentativePage block root flagsPresent where
  representatives := Representatives2496.representativesPart
  coordinates := points2496
  checked := coordinatesOfList Representatives2496.representativesPart points2496 (by checked_rfl)
/-- The data at page 2528 of the chunked certificate array. -/
def page2528 : RepresentativePage block root flagsPresent where
  representatives := Representatives2528.representativesPart
  coordinates := points2528
  checked := coordinatesOfList Representatives2528.representativesPart points2528 (by checked_rfl)
/-- The data at page 2560 of the chunked certificate array. -/
def page2560 : RepresentativePage block root flagsPresent where
  representatives := Representatives2560.representativesPart
  coordinates := points2560
  checked := coordinatesOfList Representatives2560.representativesPart points2560 (by checked_rfl)
/-- The data at page 2592 of the chunked certificate array. -/
def page2592 : RepresentativePage block root flagsPresent where
  representatives := Representatives2592.representativesPart
  coordinates := points2592
  checked := coordinatesOfList Representatives2592.representativesPart points2592 (by checked_rfl)
/-- The data at page 2624 of the chunked certificate array. -/
def page2624 : RepresentativePage block root flagsPresent where
  representatives := Representatives2624.representativesPart
  coordinates := points2624
  checked := coordinatesOfList Representatives2624.representativesPart points2624 (by checked_rfl)
/-- The data at page 2656 of the chunked certificate array. -/
def page2656 : RepresentativePage block root flagsPresent where
  representatives := Representatives2656.representativesPart
  coordinates := points2656
  checked := coordinatesOfList Representatives2656.representativesPart points2656 (by checked_rfl)
/-- The data at page 2688 of the chunked certificate array. -/
def page2688 : RepresentativePage block root flagsPresent where
  representatives := Representatives2688.representativesPart
  coordinates := points2688
  checked := coordinatesOfList Representatives2688.representativesPart points2688 (by checked_rfl)
/-- The data at page 2720 of the chunked certificate array. -/
def page2720 : RepresentativePage block root flagsPresent where
  representatives := Representatives2720.representativesPart
  coordinates := points2720
  checked := coordinatesOfList Representatives2720.representativesPart points2720 (by checked_rfl)
/-- The data at page 2752 of the chunked certificate array. -/
def page2752 : RepresentativePage block root flagsPresent where
  representatives := Representatives2752.representativesPart
  coordinates := points2752
  checked := coordinatesOfList Representatives2752.representativesPart points2752 (by checked_rfl)
/-- The data at page 2784 of the chunked certificate array. -/
def page2784 : RepresentativePage block root flagsPresent where
  representatives := Representatives2784.representativesPart
  coordinates := points2784
  checked := coordinatesOfList Representatives2784.representativesPart points2784 (by checked_rfl)
/-- The data at page 2816 of the chunked certificate array. -/
def page2816 : RepresentativePage block root flagsPresent where
  representatives := Representatives2816.representativesPart
  coordinates := points2816
  checked := coordinatesOfList Representatives2816.representativesPart points2816 (by checked_rfl)
/-- The data at page 2848 of the chunked certificate array. -/
def page2848 : RepresentativePage block root flagsPresent where
  representatives := Representatives2848.representativesPart
  coordinates := points2848
  checked := coordinatesOfList Representatives2848.representativesPart points2848 (by checked_rfl)
/-- The data at page 2880 of the chunked certificate array. -/
def page2880 : RepresentativePage block root flagsPresent where
  representatives := Representatives2880.representativesPart
  coordinates := points2880
  checked := coordinatesOfList Representatives2880.representativesPart points2880 (by checked_rfl)
/-- The data at page 2912 of the chunked certificate array. -/
def page2912 : RepresentativePage block root flagsPresent where
  representatives := Representatives2912.representativesPart
  coordinates := points2912
  checked := coordinatesOfList Representatives2912.representativesPart points2912 (by checked_rfl)
/-- The data at page 2944 of the chunked certificate array. -/
def page2944 : RepresentativePage block root flagsPresent where
  representatives := Representatives2944.representativesPart
  coordinates := points2944
  checked := coordinatesOfList Representatives2944.representativesPart points2944 (by checked_rfl)
/-- The data at page 2976 of the chunked certificate array. -/
def page2976 : RepresentativePage block root flagsPresent where
  representatives := Representatives2976.representativesPart
  coordinates := points2976
  checked := coordinatesOfList Representatives2976.representativesPart points2976 (by checked_rfl)
/-- The data at page 3008 of the chunked certificate array. -/
def page3008 : RepresentativePage block root flagsPresent where
  representatives := Representatives3008.representativesPart
  coordinates := points3008
  checked := coordinatesOfList Representatives3008.representativesPart points3008 (by checked_rfl)
/-- The data at page 3040 of the chunked certificate array. -/
def page3040 : RepresentativePage block root flagsPresent where
  representatives := Representatives3040.representativesPart
  coordinates := points3040
  checked := coordinatesOfList Representatives3040.representativesPart points3040 (by checked_rfl)
/-- The data at page 3072 of the chunked certificate array. -/
def page3072 : RepresentativePage block root flagsPresent where
  representatives := Representatives3072.representativesPart
  coordinates := points3072
  checked := coordinatesOfList Representatives3072.representativesPart points3072 (by checked_rfl)
/-- The data at page 3104 of the chunked certificate array. -/
def page3104 : RepresentativePage block root flagsPresent where
  representatives := Representatives3104.representativesPart
  coordinates := points3104
  checked := coordinatesOfList Representatives3104.representativesPart points3104 (by checked_rfl)
/-- The data at page 3136 of the chunked certificate array. -/
def page3136 : RepresentativePage block root flagsPresent where
  representatives := Representatives3136.representativesPart
  coordinates := points3136
  checked := coordinatesOfList Representatives3136.representativesPart points3136 (by checked_rfl)
/-- The data at page 3168 of the chunked certificate array. -/
def page3168 : RepresentativePage block root flagsPresent where
  representatives := Representatives3168.representativesPart
  coordinates := points3168
  checked := coordinatesOfList Representatives3168.representativesPart points3168 (by checked_rfl)
/-- The data at page 3200 of the chunked certificate array. -/
def page3200 : RepresentativePage block root flagsPresent where
  representatives := Representatives3200.representativesPart
  coordinates := points3200
  checked := coordinatesOfList Representatives3200.representativesPart points3200 (by checked_rfl)
/-- The data at page 3232 of the chunked certificate array. -/
def page3232 : RepresentativePage block root flagsPresent where
  representatives := Representatives3232.representativesPart
  coordinates := points3232
  checked := coordinatesOfList Representatives3232.representativesPart points3232 (by checked_rfl)
/-- The data at page 3264 of the chunked certificate array. -/
def page3264 : RepresentativePage block root flagsPresent where
  representatives := Representatives3264.representativesPart
  coordinates := points3264
  checked := coordinatesOfList Representatives3264.representativesPart points3264 (by checked_rfl)
/-- The data at page 3296 of the chunked certificate array. -/
def page3296 : RepresentativePage block root flagsPresent where
  representatives := Representatives3296.representativesPart
  coordinates := points3296
  checked := coordinatesOfList Representatives3296.representativesPart points3296 (by checked_rfl)
/-- The data at page 3328 of the chunked certificate array. -/
def page3328 : RepresentativePage block root flagsPresent where
  representatives := Representatives3328.representativesPart
  coordinates := points3328
  checked := coordinatesOfList Representatives3328.representativesPart points3328 (by checked_rfl)
/-- The data at page 3360 of the chunked certificate array. -/
def page3360 : RepresentativePage block root flagsPresent where
  representatives := Representatives3360.representativesPart
  coordinates := points3360
  checked := coordinatesOfList Representatives3360.representativesPart points3360 (by checked_rfl)
/-- The data at page 3392 of the chunked certificate array. -/
def page3392 : RepresentativePage block root flagsPresent where
  representatives := Representatives3392.representativesPart
  coordinates := points3392
  checked := coordinatesOfList Representatives3392.representativesPart points3392 (by checked_rfl)
/-- The data at page 3424 of the chunked certificate array. -/
def page3424 : RepresentativePage block root flagsPresent where
  representatives := Representatives3424.representativesPart
  coordinates := points3424
  checked := coordinatesOfList Representatives3424.representativesPart points3424 (by checked_rfl)
/-- The data at page 3456 of the chunked certificate array. -/
def page3456 : RepresentativePage block root flagsPresent where
  representatives := Representatives3456.representativesPart
  coordinates := points3456
  checked := coordinatesOfList Representatives3456.representativesPart points3456 (by checked_rfl)
/-- The data at page 3488 of the chunked certificate array. -/
def page3488 : RepresentativePage block root flagsPresent where
  representatives := Representatives3488.representativesPart
  coordinates := points3488
  checked := coordinatesOfList Representatives3488.representativesPart points3488 (by checked_rfl)
/-- The data at page 3520 of the chunked certificate array. -/
def page3520 : RepresentativePage block root flagsPresent where
  representatives := Representatives3520.representativesPart
  coordinates := points3520
  checked := coordinatesOfList Representatives3520.representativesPart points3520 (by checked_rfl)
/-- The data at page 3552 of the chunked certificate array. -/
def page3552 : RepresentativePage block root flagsPresent where
  representatives := Representatives3552.representativesPart
  coordinates := points3552
  checked := coordinatesOfList Representatives3552.representativesPart points3552 (by checked_rfl)
/-- The data at page 3584 of the chunked certificate array. -/
def page3584 : RepresentativePage block root flagsPresent where
  representatives := Representatives3584.representativesPart
  coordinates := points3584
  checked := coordinatesOfList Representatives3584.representativesPart points3584 (by checked_rfl)
/-- The data at page 3616 of the chunked certificate array. -/
def page3616 : RepresentativePage block root flagsPresent where
  representatives := Representatives3616.representativesPart
  coordinates := points3616
  checked := coordinatesOfList Representatives3616.representativesPart points3616 (by checked_rfl)
/-- The data at page 3648 of the chunked certificate array. -/
def page3648 : RepresentativePage block root flagsPresent where
  representatives := Representatives3648.representativesPart
  coordinates := points3648
  checked := coordinatesOfList Representatives3648.representativesPart points3648 (by checked_rfl)
/-- The data at page 3680 of the chunked certificate array. -/
def page3680 : RepresentativePage block root flagsPresent where
  representatives := Representatives3680.representativesPart
  coordinates := points3680
  checked := coordinatesOfList Representatives3680.representativesPart points3680 (by checked_rfl)
/-- The data at page 3712 of the chunked certificate array. -/
def page3712 : RepresentativePage block root flagsPresent where
  representatives := Representatives3712.representativesPart
  coordinates := points3712
  checked := coordinatesOfList Representatives3712.representativesPart points3712 (by checked_rfl)
/-- The data at page 3744 of the chunked certificate array. -/
def page3744 : RepresentativePage block root flagsPresent where
  representatives := Representatives3744.representativesPart
  coordinates := points3744
  checked := coordinatesOfList Representatives3744.representativesPart points3744 (by checked_rfl)
/-- The data at page 3776 of the chunked certificate array. -/
def page3776 : RepresentativePage block root flagsPresent where
  representatives := Representatives3776.representativesPart
  coordinates := points3776
  checked := coordinatesOfList Representatives3776.representativesPart points3776 (by checked_rfl)
/-- The data at page 3808 of the chunked certificate array. -/
def page3808 : RepresentativePage block root flagsPresent where
  representatives := Representatives3808.representativesPart
  coordinates := points3808
  checked := coordinatesOfList Representatives3808.representativesPart points3808 (by checked_rfl)
/-- The data at page 3840 of the chunked certificate array. -/
def page3840 : RepresentativePage block root flagsPresent where
  representatives := Representatives3840.representativesPart
  coordinates := points3840
  checked := coordinatesOfList Representatives3840.representativesPart points3840 (by checked_rfl)
/-- The data at page 3872 of the chunked certificate array. -/
def page3872 : RepresentativePage block root flagsPresent where
  representatives := Representatives3872.representativesPart
  coordinates := points3872
  checked := coordinatesOfList Representatives3872.representativesPart points3872 (by checked_rfl)
/-- The data at page 3904 of the chunked certificate array. -/
def page3904 : RepresentativePage block root flagsPresent where
  representatives := Representatives3904.representativesPart
  coordinates := points3904
  checked := coordinatesOfList Representatives3904.representativesPart points3904 (by checked_rfl)
/-- The data at page 3936 of the chunked certificate array. -/
def page3936 : RepresentativePage block root flagsPresent where
  representatives := Representatives3936.representativesPart
  coordinates := points3936
  checked := coordinatesOfList Representatives3936.representativesPart points3936 (by checked_rfl)
/-- The data at page 3968 of the chunked certificate array. -/
def page3968 : RepresentativePage block root flagsPresent where
  representatives := Representatives3968.representativesPart
  coordinates := points3968
  checked := coordinatesOfList Representatives3968.representativesPart points3968 (by checked_rfl)
/-- The data at page 4000 of the chunked certificate array. -/
def page4000 : RepresentativePage block root flagsPresent where
  representatives := Representatives4000.representativesPart
  coordinates := points4000
  checked := coordinatesOfList Representatives4000.representativesPart points4000 (by checked_rfl)
/-- The data at page 4032 of the chunked certificate array. -/
def page4032 : RepresentativePage block root flagsPresent where
  representatives := Representatives4032.representativesPart
  coordinates := points4032
  checked := coordinatesOfList Representatives4032.representativesPart points4032 (by checked_rfl)
/-- The data at page 4064 of the chunked certificate array. -/
def page4064 : RepresentativePage block root flagsPresent where
  representatives := Representatives4064.representativesPart
  coordinates := points4064
  checked := coordinatesOfList Representatives4064.representativesPart points4064 (by checked_rfl)
/-- The data at page 4096 of the chunked certificate array. -/
def page4096 : RepresentativePage block root flagsPresent where
  representatives := Representatives4096.representativesPart
  coordinates := points4096
  checked := coordinatesOfList Representatives4096.representativesPart points4096 (by checked_rfl)
/-- The data at page 4128 of the chunked certificate array. -/
def page4128 : RepresentativePage block root flagsPresent where
  representatives := Representatives4128.representativesPart
  coordinates := points4128
  checked := coordinatesOfList Representatives4128.representativesPart points4128 (by checked_rfl)
/-- The data at page 4160 of the chunked certificate array. -/
def page4160 : RepresentativePage block root flagsPresent where
  representatives := Representatives4160.representativesPart
  coordinates := points4160
  checked := coordinatesOfList Representatives4160.representativesPart points4160 (by checked_rfl)
/-- The data at page 4192 of the chunked certificate array. -/
def page4192 : RepresentativePage block root flagsPresent where
  representatives := Representatives4192.representativesPart
  coordinates := points4192
  checked := coordinatesOfList Representatives4192.representativesPart points4192 (by checked_rfl)
/-- The data at page 4224 of the chunked certificate array. -/
def page4224 : RepresentativePage block root flagsPresent where
  representatives := Representatives4224.representativesPart
  coordinates := points4224
  checked := coordinatesOfList Representatives4224.representativesPart points4224 (by checked_rfl)
/-- The data at page 4256 of the chunked certificate array. -/
def page4256 : RepresentativePage block root flagsPresent where
  representatives := Representatives4256.representativesPart
  coordinates := points4256
  checked := coordinatesOfList Representatives4256.representativesPart points4256 (by checked_rfl)
/-- The data at page 4288 of the chunked certificate array. -/
def page4288 : RepresentativePage block root flagsPresent where
  representatives := Representatives4288.representativesPart
  coordinates := points4288
  checked := coordinatesOfList Representatives4288.representativesPart points4288 (by checked_rfl)
/-- The data at page 4320 of the chunked certificate array. -/
def page4320 : RepresentativePage block root flagsPresent where
  representatives := Representatives4320.representativesPart
  coordinates := points4320
  checked := coordinatesOfList Representatives4320.representativesPart points4320 (by checked_rfl)
/-- The data at page 4352 of the chunked certificate array. -/
def page4352 : RepresentativePage block root flagsPresent where
  representatives := Representatives4352.representativesPart
  coordinates := points4352
  checked := coordinatesOfList Representatives4352.representativesPart points4352 (by checked_rfl)
/-- The data at page 4384 of the chunked certificate array. -/
def page4384 : RepresentativePage block root flagsPresent where
  representatives := Representatives4384.representativesPart
  coordinates := points4384
  checked := coordinatesOfList Representatives4384.representativesPart points4384 (by checked_rfl)

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152, page1184, page1216, page1248, page1280, page1312, page1344, page1376, page1408,
    page1440, page1472, page1504, page1536, page1568, page1600, page1632, page1664, page1696,
    page1728, page1760, page1792, page1824, page1856, page1888, page1920, page1952, page1984,
    page2016, page2048, page2080, page2112, page2144, page2176, page2208, page2240, page2272,
    page2304, page2336, page2368, page2400, page2432, page2464, page2496, page2528, page2560,
    page2592, page2624, page2656, page2688, page2720, page2752, page2784, page2816, page2848,
    page2880, page2912, page2944, page2976, page3008, page3040, page3072, page3104, page3136,
    page3168, page3200, page3232, page3264, page3296, page3328, page3360, page3392, page3424,
    page3456, page3488, page3520, page3552, page3584, page3616, page3648, page3680, page3712,
    page3744, page3776, page3808, page3840, page3872, page3904, page3936, page3968, page4000,
    page4032, page4064, page4096, page4128, page4160, page4192, page4224, page4256, page4288,
    page4320, page4352, page4384]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

/- EN.Certificate.ReplayFlagActions.Block333.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block333



open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "926369336241934904640457181555646804550398406232214622301300860331349\
    0669318940258584062072914622965252462892781790222518058012111380798406236630331002783189\
    6751742775337605567114066700802545006535188130838801859965432552029924449796986554541195\
    9445767230683910008934006379740275823755416288070073672892603955535758103570712714800602\
    4679446206400690201364441889487759082645643740096037925983827453209763202529774354493096\
    4777207484096774725042052577655496298281043978532093468291256902209664877425093420802925\
    9544585854643648274648203969111577966669001273835312944747060544420910455620462541607968\
    3253373035301938231924363747602369172129653630020998386490625591106722791403261890931057\
    0420816542094925470866688480215063137821261865643284557674810192634976108383405539755535\
    362896772241417546179593371541684441274124804")
    ,
    (certificateNumeral% "929461458165578793538601328401546967320275523443834935324160477409215\
    1627883613628734355415014446558825960264355200470827949095866965171686026503125909968286\
    3113309920617176420121081282635593630459993355553395700198070306810735099736864763464051\
    3526064051084022136662826323744492647913325475287224118275138324756259133632423621041936\
    1372266792570294759621717644856804880576948119120079085642838812909024740119798991834541\
    1531737647329791659126599081502497891684161802113402419875065089174022315082364648727790\
    8999154192873728795534278888228040221131350665177851224476051442770971097310206406351368\
    8038292162612004821741326447940633621380579426243516928627388300974356132635709899796146\
    1238662185169687286880359853550808240003026917261427518806767429038633981748103568623893\
    159950681591459806047820735277914395813086208")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart17 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (17 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart18 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (18 : Fin ((302 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 302,
    packedImage 9 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g
  · exact packedPart3 g
  · exact packedPart4 g
  · exact packedPart5 g
  · exact packedPart6 g
  · exact packedPart7 g
  · exact packedPart8 g
  · exact packedPart9 g
  · exact packedPart10 g
  · exact packedPart11 g
  · exact packedPart12 g
  · exact packedPart13 g
  · exact packedPart14 g
  · exact packedPart15 g
  · exact packedPart16 g
  · exact packedPart17 g
  · exact packedPart18 g

end EN.Certificate.ReplayFlagActions.Block333
end

/- EN.Certificate.ReplayFlagActions.Block333.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block333


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 69 then (if q < 34 then (if q < 17 then (if q < 8 then (if q < 4 then (if q < 2 then
    (if q < 1 then points0000 else points0032) else (if q < 3 then points0064 else points0096))
    else (if q < 6 then (if q < 5 then points0128 else points0160) else (if q < 7 then
    points0192 else points0224))) else (if q < 12 then (if q < 10 then (if q < 9 then points0256
    else points0288) else (if q < 11 then points0320 else points0352)) else (if q < 14 then (if
    q < 13 then points0384 else points0416) else (if q < 15 then points0448 else (if q < 16 then
    points0480 else points0512))))) else (if q < 25 then (if q < 21 then (if q < 19 then (if q <
    18 then points0544 else points0576) else (if q < 20 then points0608 else points0640)) else
    (if q < 23 then (if q < 22 then points0672 else points0704) else (if q < 24 then points0736
    else points0768))) else (if q < 29 then (if q < 27 then (if q < 26 then points0800 else
    points0832) else (if q < 28 then points0864 else points0896)) else (if q < 31 then (if q <
    30 then points0928 else points0960) else (if q < 32 then points0992 else (if q < 33 then
    points1024 else points1056)))))) else (if q < 51 then (if q < 42 then (if q < 38 then (if q
    < 36 then (if q < 35 then points1088 else points1120) else (if q < 37 then points1152 else
    points1184)) else (if q < 40 then (if q < 39 then points1216 else points1248) else (if q <
    41 then points1280 else points1312))) else (if q < 46 then (if q < 44 then (if q < 43 then
    points1344 else points1376) else (if q < 45 then points1408 else points1440)) else (if q <
    48 then (if q < 47 then points1472 else points1504) else (if q < 49 then points1536 else (if
    q < 50 then points1568 else points1600))))) else (if q < 60 then (if q < 55 then (if q < 53
    then (if q < 52 then points1632 else points1664) else (if q < 54 then points1696 else
    points1728)) else (if q < 57 then (if q < 56 then points1760 else points1792) else (if q <
    58 then points1824 else (if q < 59 then points1856 else points1888)))) else (if q < 64 then
    (if q < 62 then (if q < 61 then points1920 else points1952) else (if q < 63 then points1984
    else points2016)) else (if q < 66 then (if q < 65 then points2048 else points2080) else (if
    q < 67 then points2112 else (if q < 68 then points2144 else points2176))))))) else (if q <
    103 then (if q < 86 then (if q < 77 then (if q < 73 then (if q < 71 then (if q < 70 then
    points2208 else points2240) else (if q < 72 then points2272 else points2304)) else (if q <
    75 then (if q < 74 then points2336 else points2368) else (if q < 76 then points2400 else
    points2432))) else (if q < 81 then (if q < 79 then (if q < 78 then points2464 else
    points2496) else (if q < 80 then points2528 else points2560)) else (if q < 83 then (if q <
    82 then points2592 else points2624) else (if q < 84 then points2656 else (if q < 85 then
    points2688 else points2720))))) else (if q < 94 then (if q < 90 then (if q < 88 then (if q <
    87 then points2752 else points2784) else (if q < 89 then points2816 else points2848)) else
    (if q < 92 then (if q < 91 then points2880 else points2912) else (if q < 93 then points2944
    else points2976))) else (if q < 98 then (if q < 96 then (if q < 95 then points3008 else
    points3040) else (if q < 97 then points3072 else points3104)) else (if q < 100 then (if q <
    99 then points3136 else points3168) else (if q < 101 then points3200 else (if q < 102 then
    points3232 else points3264)))))) else (if q < 120 then (if q < 111 then (if q < 107 then (if
    q < 105 then (if q < 104 then points3296 else points3328) else (if q < 106 then points3360
    else points3392)) else (if q < 109 then (if q < 108 then points3424 else points3456) else
    (if q < 110 then points3488 else points3520))) else (if q < 115 then (if q < 113 then (if q
    < 112 then points3552 else points3584) else (if q < 114 then points3616 else points3648))
    else (if q < 117 then (if q < 116 then points3680 else points3712) else (if q < 118 then
    points3744 else (if q < 119 then points3776 else points3808))))) else (if q < 129 then (if q
    < 124 then (if q < 122 then (if q < 121 then points3840 else points3872) else (if q < 123
    then points3904 else points3936)) else (if q < 126 then (if q < 125 then points3968 else
    points4000) else (if q < 127 then points4032 else (if q < 128 then points4064 else
    points4096)))) else (if q < 133 then (if q < 131 then (if q < 130 then points4128 else
    points4160) else (if q < 132 then points4192 else points4224)) else (if q < 135 then (if q <
    134 then points4256 else points4288) else (if q < 136 then points4320 else (if q < 137 then
    points4352 else points4384))))))))

theorem coordinatePage_table : (List.range 138).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 138 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 138
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block333

section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:1;2:;3:;3:0;4:;5:;6:;7:;6:1;7:1;8:\
    \x3b9:;10:;11:;12:;11:1;12:1;13:;14:;15:;16:;15:1;16:1;17:;18:;19:;20:;19:1;20:1;21:;22:;2\
    3:;23:1;24:;25:;26:;26:1;27:;28:;29:;30:;31:;30:1;31:1;32:;33:;34:;35:;34:1;35:1;36:;37:;3\
    8:;38:1;39:;40:;41:;41:1;42:;43:;44:;44:1;45:;46:;46:1;47:;48:;49:;50:;50:1;51:;52:;53:;53\
    :1;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:\
    \x3b76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97\
    :;98:;99:;100:;101:;102:;103:;104:;105:;106:;107:;108:;109:;110:;111:;112:;113:;114:;115:;\
    116:;117:;118:;119:;120:;121:;122:;123:;124:;125:;126:;127:;128:;129:;56:1;57:1;60:1;61:1;\
    58:1;59:1;62:1;63:1;66:1;67:1;64:1;65:1;68:1;69:1;71:1;70:1;72:1;73:1;75:1;74:1;76:1;77:1;\
    79:1;78:1;80:1;82:1;81:1;83:1;84:1;85:1;87:1;86:1;88:1;89:1;91:1;90:1;92:1;93:1;94:1;96:1;\
    95:1;97:1;99:1;98:1;100:1;101:1;102:1;104:1;103:1;105:1;106:1;108:1;107:1;109:1;110:1;111:\
    1;113:1;112:1;114:1;116:1;115:1;117:1;118:1;119:1;120:1;122:1;121:1;123:1;124:1;126:1;125:\
    1;127:1;128:1;129:1;130:;131:;131:1;132:;133:;133:1;134:;134:1;135:;136:;136:1;137:;138:;1\
    39:;139:1;140:;140:1;141:;142:;142:1;143:;144:;144:1;145:;146:;146:1;147:;148:;148:1;149:;\
    150:;151:;151:1;152:;153:;153:1;154:;155:;155:1;156:;157:;157:1;158:;159:;159:1;160:;161:;\
    161:1;162:;163:;164:;164:1;165:;166:;166:1;167:;168:;168:1;169:;170:;170:1;171:;172:;173:;\
    173:1;174:;175:;175:1;176:;177:;178:;178:1;179:;180:;181:;181:1"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 32

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 302) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 302, RouteRow000Check j :=
  Scan326337.checkRow (w := 302) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "182:;183:;184:;185:;184:1;185:1;186:;187:;\
    188:;189:;190:;189:1;190:1;191:;192:;193:;194:;193:1;194:1;195:;196:;197:;198:;197:0;198:1\
    \x3b199:;200:;201:;201:1;202:;203:;204:;204:1;205:;206:;207:;208:;209:;208:1;209:1;210:;21\
    1:;212:;213:;212:1;213:1;214:;215:;216:;216:1;217:;218:;219:;219:1;220:;221:;222:;222:1;22\
    3:;224:;224:1;225:;226:;227:;228:;228:1;229:;230:;231:;231:1;232:;233:;234:;235:;236:;237:\
    \x3b238:;239:;240:;241:;242:;243:;244:;245:;246:;247:;248:;249:;250:;251:;252:;253:;254:;2\
    55:;256:;257:;258:;259:;260:;261:;262:;263:;264:;265:;266:;267:;268:;269:;270:;271:;272:;2\
    73:;274:;275:;276:;277:;278:;279:;280:;281:;282:;283:;284:;285:;286:;287:;288:;289:;290:;2\
    91:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301:;302:;303:;304:;305:;306:;307:;234:1;\
    235:1;238:1;239:1;236:1;237:1;240:1;241:1;244:1;245:1;242:1;243:1;246:1;247:1;249:1;248:1;\
    250:1;251:1;253:1;252:1;254:1;255:1;257:1;256:1;258:1;260:1;259:1;261:1;262:1;263:1;265:1;\
    264:1;266:1;267:1;269:1;268:1;270:1;271:1;272:1;274:1;273:1;275:1;277:1;276:1;278:1;279:1;\
    280:1;282:1;281:1;283:1;284:1;286:1;285:1;287:1;288:1;289:1;291:1;290:1;292:1;294:1;293:1;\
    295:1;296:1;297:1;298:1;300:1;299:1;301:1;302:1;304:1;303:1;305:1;306:1;307:1;308:;309:;30\
    9:1;310:;311:;311:1;312:;312:1;313:;314:;314:1;315:;316:;317:;317:1;318:;318:1;319:;320:;3\
    20:1;321:;322:;322:1;323:;324:;324:1;325:;326:;326:1;327:;328:;329:;329:1;330:;331:;331:1;\
    332:;333:;333:1;334:;335:;335:1;336:;337:;337:1;338:;339:;339:1;340:;341:;342:;342:1;343:;\
    344:;344:1;345:;346:;346:1;347:;348:;348:1;349:;350:;351:;351:1;352:;353:;353:1;354:;355:;\
    356:;356:1;357:;358:;359:;359:1"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 8388608

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 296) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 296, RouteRow006Check j :=
  Scan326337.checkRow (w := 296) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 6 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "360:;185:001;361:;185:0000;361:1;362:;363:\
    \x3b364:;365:;366:;365:1;366:1;367:;368:;369:;370:;369:1;370:1;196:000;371:;198:10;372:;19\
    8:0;372:0;373:;374:;375:;375:1;376:;377:;378:;378:1;379:;380:;381:;382:;383:;382:1;383:1;3\
    84:;385:;386:;387:;386:1;387:1;388:;389:;390:;390:1;391:;392:;393:;393:1;394:;395:;396:;39\
    6:1;397:;398:;398:1;399:;400:;401:;402:;402:1;403:;404:;405:;405:1;406:;407:;408:;409:;410\
    :;411:;412:;413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428\
    :;429:;430:;431:;432:;433:;434:;435:;436:;437:;438:;439:;440:;441:;442:;443:;444:;445:;446\
    :;447:;448:;449:;450:;451:;452:;453:;454:;455:;456:;457:;458:;459:;460:;461:;462:;463:;464\
    :;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;477:;478:;479:;480:;481:;408\
    :1;409:1;412:1;413:1;410:1;411:1;414:1;415:1;418:1;419:1;416:1;417:1;420:1;421:1;423:1;422\
    :1;424:1;425:1;427:1;426:1;428:1;429:1;431:1;430:1;432:1;434:1;433:1;435:1;436:1;437:1;439\
    :1;438:1;440:1;441:1;443:1;442:1;444:1;445:1;446:1;448:1;447:1;449:1;451:1;450:1;452:1;453\
    :1;454:1;456:1;455:1;457:1;458:1;460:1;459:1;461:1;462:1;463:1;465:1;464:1;466:1;468:1;467\
    :1;469:1;470:1;471:1;472:1;474:1;473:1;475:1;476:1;478:1;477:1;479:1;480:1;481:1;482:;483:\
    \x3b483:1;484:;485:;485:1;486:;486:1;487:;488:;488:1;489:;490:;491:;491:1;492:;492:1;493:;\
    494:;494:1;495:;496:;496:1;497:;498:;498:1;499:;500:;500:1;501:;502:;503:;503:1;504:;505:;\
    505:1;506:;507:;507:1;508:;509:;509:1;510:;511:;511:1;512:;513:;513:1;514:;515:;516:;516:1\
    \x3b517:;518:;518:1;519:;520:;520:1;521:;522:;522:1;523:;524:;525:;525:1;526:;527:;527:1;5\
    28:;529:;530:;530:1;531:;532:;533:;533:1"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 13893642

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 295) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 295, RouteRow007Check j :=
  Scan326337.checkRow (w := 295) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 7 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "534:;535:;536:;535:00;536:00;535:100;536:1\
    00;537:;538:;537:00;538:00;537:100;538:100;199:000;373:000;199:10;373:10;199:0;373:0;539:;\
    540:;540:00;540:100;541:;542:;542:00;542:100;543:;544:;545:;546:;547:;546:1;547:1;548:;549\
    :;550:;551:;550:1;551:1;552:;553:;554:;554:1;555:;556:;557:;557:1;558:;559:;560:;560:1;561\
    :;562:;562:1;563:;564:;565:;566:;566:1;567:;568:;569:;569:1;570:;571:;546:001;547:001;544:\
    00;545:00;546:00;547:00;550:001;551:001;548:00;549:00;550:00;551:00;552:00;554:001;553:00;\
    554:00;555:00;557:001;556:00;557:00;558:00;560:001;559:00;560:00;562:001;561:00;562:00;563\
    :00;564:00;566:001;565:00;566:00;567:00;569:001;568:00;569:00;570:00;571:00;572:;572:001;5\
    73:;574:;574:001;575:;576:;576:001;577:;577:001;578:;579:;580:;580:001;581:;582:;582:001;5\
    83:;583:001;584:;585:;585:001;586:;587:;588:;588:001;589:;589:001;590:;591:;592:;592:001;5\
    93:;594:;595:;595:001;546:0000;547:0000;546:100;547:100;544:100;545:100;550:0000;551:0000;\
    550:100;551:100;548:100;549:100;552:100;554:0000;554:100;553:100;555:100;557:0000;557:100;\
    556:100;558:100;560:0000;560:100;559:100;562:0000;562:100;561:100;563:100;564:100;566:0000\
    \x3b566:100;565:100;567:100;569:0000;569:100;568:100;570:100;571:100;572:1;573:1;572:0000;\
    574:1;575:1;574:0000;576:1;576:0000;577:1;578:1;577:0000;579:1;580:1;581:1;580:0000;582:1;\
    582:0000;583:1;584:1;583:0000;585:1;586:1;585:0000;587:1;588:1;588:0000;589:1;590:1;589:00\
    00;591:1;592:1;593:1;592:0000;594:1;595:1;595:0000;573:00;572:00;572:100;575:00;574:00;574\
    :100;576:00;576:100;578:00;577:00;577:100;579:00;581:00;580:00;580:100;582:00;582:100;584:\
    00;583:00;583:100;586:00;585:00;585:100;587:00;588:00;588:100;590:00;589:00;589:100;591:00\
    \x3b593:00;592:00;592:100;594:00;595:00;595:100;596:;596:00;596:100;597:;597:00;597:100;59\
    8:;598:00;598:100;599:;599:00;599:100;600:;601:;601:00;601:100;602:;602:00;602:100;603:;60\
    3:00;603:100;604:;604:00;604:100;605:;606:;606:00;606:100;607:;607:00;607:100;608:;609:;60\
    9:00;609:100;610:;611:;611:00;611:100"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 516096

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 290) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 290, RouteRow012Check j :=
  Scan326337.checkRow (w := 290) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 12 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "612:;613:;614:;615:;614:1;615:1;616:;617:;\
    618:;619:;618:0;619:1;191:000;367:000;193:10;369:10;193:0;369:0;537:000;620:;621:;621:1;62\
    2:;623:;624:;624:1;625:;626:;627:;628:;629:;628:1;629:1;630:;631:;632:;633:;632:1;633:1;63\
    4:;635:;636:;636:1;637:;638:;639:;639:1;640:;641:;642:;642:1;643:;644:;644:1;645:;646:;647\
    :;648:;648:1;649:;650:;651:;651:1;652:;653:;654:;655:;656:;657:;658:;659:;660:;661:;662:;6\
    63:;664:;665:;666:;667:;668:;669:;670:;671:;672:;673:;674:;675:;676:;677:;678:;679:;680:;6\
    81:;682:;683:;684:;685:;686:;687:;688:;689:;690:;691:;692:;693:;694:;695:;696:;697:;698:;6\
    99:;700:;701:;702:;703:;704:;705:;706:;707:;708:;709:;710:;711:;712:;713:;714:;715:;716:;7\
    17:;718:;719:;720:;721:;722:;723:;724:;725:;726:;727:;654:1;655:1;658:1;659:1;656:1;657:1;\
    660:1;661:1;664:1;665:1;662:1;663:1;666:1;667:1;669:1;668:1;670:1;671:1;673:1;672:1;674:1;\
    675:1;677:1;676:1;678:1;680:1;679:1;681:1;682:1;683:1;685:1;684:1;686:1;687:1;689:1;688:1;\
    690:1;691:1;692:1;694:1;693:1;695:1;697:1;696:1;698:1;699:1;700:1;702:1;701:1;703:1;704:1;\
    706:1;705:1;707:1;708:1;709:1;711:1;710:1;712:1;714:1;713:1;715:1;716:1;717:1;718:1;720:1;\
    719:1;721:1;722:1;724:1;723:1;725:1;726:1;727:1;728:;729:;729:1;730:;731:;731:1;732:;732:1\
    \x3b733:;734:;734:1;735:;736:;737:;737:1;738:;738:1;739:;740:;740:1;741:;742:;742:1;743:;7\
    44:;744:1;745:;746:;746:1;747:;748:;749:;749:1;750:;751:;751:1;752:;753:;753:1;754:;755:;7\
    55:1;756:;757:;757:1;758:;759:;759:1;760:;761:;762:;762:1;763:;764:;764:1;765:;766:;766:1;\
    767:;768:;768:1;769:;770:;771:;771:1;772:;773:;773:1;774:;775:;776:;776:1;777:;778:;779:;7\
    79:1"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 521216

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 289) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 289, RouteRow013Check j :=
  Scan326337.checkRow (w := 289) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 13 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "780:;615:001;781:;615:0000;781:1;617:000;7\
    82:;619:10;783:;619:0;783:0;192:000;368:000;194:10;370:10;194:0;370:0;538:000;784:;785:;78\
    5:1;786:;787:;788:;788:1;789:;790:;791:;792:;793:;792:1;793:1;794:;795:;796:;797:;796:1;79\
    7:1;798:;799:;800:;800:1;801:;802:;803:;803:1;804:;805:;806:;806:1;807:;808:;808:1;809:;81\
    0:;811:;812:;812:1;813:;814:;815:;815:1;816:;817:;818:;819:;820:;821:;822:;823:;824:;825:;\
    826:;827:;828:;829:;830:;831:;832:;833:;834:;835:;836:;837:;838:;839:;840:;841:;842:;843:;\
    844:;845:;846:;847:;848:;849:;850:;851:;852:;853:;854:;855:;856:;857:;858:;859:;860:;861:;\
    862:;863:;864:;865:;866:;867:;868:;869:;870:;871:;872:;873:;874:;875:;876:;877:;878:;879:;\
    880:;881:;882:;883:;884:;885:;886:;887:;888:;889:;890:;891:;818:1;819:1;822:1;823:1;820:1;\
    821:1;824:1;825:1;828:1;829:1;826:1;827:1;830:1;831:1;833:1;832:1;834:1;835:1;837:1;836:1;\
    838:1;839:1;841:1;840:1;842:1;844:1;843:1;845:1;846:1;847:1;849:1;848:1;850:1;851:1;853:1;\
    852:1;854:1;855:1;856:1;858:1;857:1;859:1;861:1;860:1;862:1;863:1;864:1;866:1;865:1;867:1;\
    868:1;870:1;869:1;871:1;872:1;873:1;875:1;874:1;876:1;878:1;877:1;879:1;880:1;881:1;882:1;\
    884:1;883:1;885:1;886:1;888:1;887:1;889:1;890:1;891:1;892:;893:;893:1;894:;895:;895:1;896:\
    \x3b896:1;897:;898:;898:1;899:;900:;901:;901:1;902:;902:1;903:;904:;904:1;905:;906:;906:1;\
    907:;908:;908:1;909:;910:;910:1;911:;912:;913:;913:1;914:;915:;915:1;916:;917:;917:1;918:;\
    919:;919:1;920:;921:;921:1;922:;923:;923:1;924:;925:;926:;926:1;927:;928:;928:1;929:;930:;\
    930:1;931:;932:;932:1;933:;934:;935:;935:1;936:;937:;937:1;938:;939:;940:;940:1;941:;942:;\
    943:;943:1"
/-- The recorded number of reversed routes for row 014. -/
def RouteRow014Reversals : ℕ := 261802

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 288) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 288, RouteRow014Check j :=
  Scan326337.checkRow (w := 288) RouteRow014 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow014Reversals j == 1)
    (14, 14 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "944:;945:;945:1;946:;947:;948:;948:0;949:;\
    950:;951:;952:;953:;952:1;953:1;954:;955:;956:;957:;956:1;957:1;958:;959:;960:;960:1;961:;\
    962:;963:;963:1;964:;965:;966:;966:1;967:;968:;968:1;969:;970:;971:;972:;972:1;973:;974:;9\
    75:;975:1;976:;977:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;991:;\
    992:;993:;994:;995:;996:;997:;998:;999:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;10\
    08:;1009:;1010:;1011:;1012:;1013:;1014:;1015:;1016:;1017:;1018:;1019:;1020:;1021:;1022:;10\
    23:;1024:;1025:;1026:;1027:;1028:;1029:;1030:;1031:;1032:;1033:;1034:;1035:;1036:;1037:;10\
    38:;1039:;1040:;1041:;1042:;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;978:1;97\
    9:1;982:1;983:1;980:1;981:1;984:1;985:1;988:1;989:1;986:1;987:1;990:1;991:1;993:1;992:1;99\
    4:1;995:1;997:1;996:1;998:1;999:1;1001:1;1000:1;1002:1;1004:1;1003:1;1005:1;1006:1;1007:1;\
    1009:1;1008:1;1010:1;1011:1;1013:1;1012:1;1014:1;1015:1;1016:1;1018:1;1017:1;1019:1;1021:1\
    \x3b1020:1;1022:1;1023:1;1024:1;1026:1;1025:1;1027:1;1028:1;1030:1;1029:1;1031:1;1032:1;10\
    33:1;1035:1;1034:1;1036:1;1038:1;1037:1;1039:1;1040:1;1041:1;1042:1;1044:1;1043:1;1045:1;1\
    046:1;1048:1;1047:1;1049:1;1050:1;1051:1;1052:;1053:;1053:1;1054:;1055:;1055:1;1056:;1056:\
    1;1057:;1058:;1058:1;1059:;1060:;1061:;1061:1;1062:;1062:1;1063:;1064:;1064:1;1065:;1066:;\
    1066:1;1067:;1068:;1068:1;1069:;1070:;1070:1;1071:;1072:;1073:;1073:1;1074:;1075:;1075:1;1\
    076:;1077:;1077:1;1078:;1079:;1079:1;1080:;1081:;1081:1;1082:;1083:;1083:1;1084:;1085:;108\
    6:;1086:1;1087:;1088:;1088:1;1089:;1090:;1090:1;1091:;1092:;1092:1;1093:;1094:;1095:;1095:\
    1;1096:;1097:;1097:1;1098:;1099:;1100:;1100:1;1101:;1102:;1103:;1103:1"
/-- The recorded number of reversed routes for row 032. -/
def RouteRow032Reversals : ℕ := 64

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 270) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow032Reversals j.val == 1)
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 270, RouteRow032Check j :=
  Scan326337.checkRow (w := 270) RouteRow032 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow032Reversals j == 1)
    (32, 32 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "1104:;949:000;949:10;949:0;1105:;1106:;110\
    7:;1108:;1109:;1108:1;1109:1;1110:;1111:;1112:;1113:;1112:1;1113:1;1114:;1115:;1116:;1116:\
    1;1117:;1118:;1119:;1119:1;1120:;1121:;1122:;1122:1;1123:;1124:;1124:1;1125:;1126:;1127:;1\
    128:;1128:1;1129:;1130:;1131:;1131:1;1132:;1133:;1108:001;1109:001;1106:00;1107:00;1108:00\
    \x3b1109:00;1112:001;1113:001;1110:00;1111:00;1112:00;1113:00;1114:00;1116:001;1115:00;111\
    6:00;1117:00;1119:001;1118:00;1119:00;1120:00;1122:001;1121:00;1122:00;1124:001;1123:00;11\
    24:00;1125:00;1126:00;1128:001;1127:00;1128:00;1129:00;1131:001;1130:00;1131:00;1132:00;11\
    33:00;1134:;1134:001;1135:;1136:;1136:001;1137:;1138:;1138:001;1139:;1139:001;1140:;1141:;\
    1142:;1142:001;1143:;1144:;1144:001;1145:;1145:001;1146:;1147:;1147:001;1148:;1149:;1150:;\
    1150:001;1151:;1151:001;1152:;1153:;1154:;1154:001;1155:;1156:;1157:;1157:001;1108:0000;11\
    09:0000;1108:100;1109:100;1106:100;1107:100;1112:0000;1113:0000;1112:100;1113:100;1110:100\
    \x3b1111:100;1114:100;1116:0000;1116:100;1115:100;1117:100;1119:0000;1119:100;1118:100;112\
    0:100;1122:0000;1122:100;1121:100;1124:0000;1124:100;1123:100;1125:100;1126:100;1128:0000;\
    1128:100;1127:100;1129:100;1131:0000;1131:100;1130:100;1132:100;1133:100;1134:1;1135:1;113\
    4:0000;1136:1;1137:1;1136:0000;1138:1;1138:0000;1139:1;1140:1;1139:0000;1141:1;1142:1;1143\
    :1;1142:0000;1144:1;1144:0000;1145:1;1146:1;1145:0000;1147:1;1148:1;1147:0000;1149:1;1150:\
    1;1150:0000;1151:1;1152:1;1151:0000;1153:1;1154:1;1155:1;1154:0000;1156:1;1157:1;1157:0000\
    \x3b1135:00;1134:00;1134:100;1137:00;1136:00;1136:100;1138:00;1138:100;1140:00;1139:00;113\
    9:100;1141:00;1143:00;1142:00;1142:100;1144:00;1144:100;1146:00;1145:00;1145:100;1148:00;1\
    147:00;1147:100;1149:00;1150:00;1150:100;1152:00;1151:00;1151:100;1153:00;1155:00;1154:00;\
    1154:100;1156:00;1157:00;1157:100;1158:;1158:00;1158:100;1159:;1159:00;1159:100;1160:;1160\
    :00;1160:100;1161:;1161:00;1161:100;1162:;1163:;1163:00;1163:100;1164:;1164:00;1164:100;11\
    65:;1165:00;1165:100;1166:;1166:00;1166:100;1167:;1168:;1168:00;1168:100;1169:;1169:00;116\
    9:100;1170:;1171:;1171:00;1171:100;1172:;1173:;1173:00;1173:100"
/-- The recorded number of reversed routes for row 035. -/
def RouteRow035Reversals : ℕ := 14

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 267) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow035Reversals j.val == 1)
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 267, RouteRow035Check j :=
  Scan326337.checkRow (w := 267) RouteRow035 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow035Reversals j == 1)
    (35, 35 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "1174:;1175:;1176:;1177:;1176:1;1177:1;1178\
    :;1179:;1180:;1181:;1180:1;1181:1;1182:;1183:;1184:;1184:1;1185:;1186:;1187:;1187:1;1188:;\
    1189:;1190:;1190:1;1191:;1192:;1192:1;1193:;1194:;1195:;1196:;1196:1;1197:;1198:;1199:;119\
    9:1;1200:;1201:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;12\
    14:;1215:;1216:;1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;1228:;12\
    29:;1230:;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;1241:;1242:;1243:;12\
    44:;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;1255:;1256:;1257:;1258:;12\
    59:;1260:;1261:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;1270:;1271:;1272:;1273:;12\
    74:;1275:;1202:1;1203:1;1206:1;1207:1;1204:1;1205:1;1208:1;1209:1;1212:1;1213:1;1210:0;121\
    1:1;1214:1;1215:1;1217:1;1216:1;1218:1;1219:1;1221:1;1220:1;1222:1;1223:1;1225:1;1224:1;12\
    26:1;1228:1;1227:1;1229:1;1230:1;1231:1;1233:1;1232:1;1234:1;1235:1;1237:1;1236:1;1238:1;1\
    239:1;1240:1;1242:1;1241:1;1243:1;1245:1;1244:1;1246:1;1247:1;1248:1;1250:1;1249:1;1251:1;\
    1252:1;1254:1;1253:1;1255:1;1256:1;1257:1;1259:1;1258:1;1260:1;1262:1;1261:1;1263:1;1264:1\
    \x3b1265:1;1266:1;1268:1;1267:1;1269:1;1270:1;1272:1;1271:1;1273:1;1274:1;1275:1;1276:;127\
    7:;1277:1;1278:;1279:;1279:1;1280:;1280:1;1281:;1282:;1282:1;1283:;1284:;1285:;1285:1;1286\
    :;1286:1;1287:;1288:;1288:1;1289:;1290:;1290:1;1291:;1292:;1292:1;1293:;1294:;1294:1;1295:\
    \x3b1296:;1297:;1297:1;1298:;1299:;1299:1;1300:;1301:;1301:1;1302:;1303:;1303:1;1304:;1305\
    :;1305:1;1306:;1307:;1307:1;1308:;1309:;1310:;1310:1;1311:;1312:;1312:1;1313:;1314:;1314:1\
    \x3b1315:;1316:;1316:1;1317:;1318:;1319:;1319:1;1320:;1321:;1321:1;1322:;1323:;1324:;1324:\
    1;1325:;1326:;1327:;1327:1"
/-- The recorded number of reversed routes for row 040. -/
def RouteRow040Reversals : ℕ := 5316911983139663491615228241121378304

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 262) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow040Reversals j.val == 1)
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 262, RouteRow040Check j :=
  Scan326337.checkRow (w := 262) RouteRow040 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow040Reversals j == 1)
    (40, 40 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "1328:;1329:;1330:;1329:1;1330:1;1179:000;1\
    331:;1332:;1333:;1332:1;1333:1;1334:;1335:;1336:;1336:1;1337:;1338:;1339:;1339:1;1340:;134\
    1:;1342:;1342:1;1343:;1344:;1344:1;1345:;1346:;1347:;1348:;1348:1;1349:;1350:;1351:;1351:1\
    \x3b1352:;1353:;1354:;1355:;1205:001;1356:;1357:;1358:;1359:;1360:;1211:10;1361:;1362:;136\
    3:;1364:;1365:;1366:;1367:;1368:;1369:;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;137\
    8:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1390:;1391:;1392:;139\
    3:;1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;1403:;1404:;1405:;1406:;1407:;140\
    8:;1409:;1410:;1411:;1412:;1413:;1414:;1415:;1416:;1417:;1418:;1419:;1420:;1421:;1422:;142\
    3:;1424:;1425:;1354:1;1355:1;1357:1;1358:1;1205:0000;1356:1;1359:1;1360:1;1362:1;1363:1;12\
    11:0;1361:0;1364:1;1365:1;1367:1;1366:1;1368:1;1369:1;1371:1;1370:1;1372:1;1373:1;1375:1;1\
    374:1;1376:1;1378:1;1377:1;1379:1;1380:1;1381:1;1383:1;1382:1;1384:1;1385:1;1387:1;1386:1;\
    1388:1;1389:1;1390:1;1392:1;1391:1;1393:1;1395:1;1394:1;1396:1;1397:1;1398:1;1400:1;1399:1\
    \x3b1401:1;1402:1;1404:1;1403:1;1405:1;1406:1;1407:1;1409:1;1408:1;1410:1;1412:1;1411:1;14\
    13:1;1414:1;1415:1;1416:1;1418:1;1417:1;1419:1;1420:1;1422:1;1421:1;1423:1;1424:1;1425:1;1\
    426:;1427:;1427:1;1428:;1429:;1429:1;1430:;1430:1;1431:;1432:;1432:1;1433:;1434:;1435:;143\
    5:1;1436:;1436:1;1437:;1438:;1438:1;1439:;1440:;1440:1;1441:;1442:;1442:1;1443:;1444:;1444\
    :1;1445:;1446:;1447:;1447:1;1448:;1449:;1449:1;1450:;1451:;1451:1;1452:;1453:;1453:1;1454:\
    \x3b1455:;1455:1;1456:;1457:;1457:1;1458:;1459:;1460:;1460:1;1461:;1462:;1462:1;1463:;1464\
    :;1464:1;1465:;1466:;1466:1;1467:;1468:;1469:;1469:1;1470:;1471:;1471:1;1472:;1473:;1474:;\
    1474:1;1475:;1476:;1477:;1477:1"
/-- The recorded number of reversed routes for row 041. -/
def RouteRow041Reversals : ℕ := 8016906349577773858451122066443730976

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 261) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow041Reversals j.val == 1)
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 261, RouteRow041Check j :=
  Scan326337.checkRow (w := 261) RouteRow041 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow041Reversals j == 1)
    (41, 41 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 042. -/
def RouteRow042 : Array (Route 2) := doubleRoutes% "1478:;1479:;1480:;1481:;1180:000;1332:000;\
    1482:;1483:;1484:;1485:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;\
    1497:;1498:;1499:;1500:;1501:;1502:;1503:;1504:;1505:;1506:;1507:;1508:;1509:;1510:;1511:;\
    1512:;1513:;1202:001;1354:001;1514:;1515:;1516:;1517:;1208:10;1359:10;1518:;1519:;1520:;15\
    21:;1522:;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;1532:;1533:;1534:;1535:;15\
    36:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;1547:;1548:;1549:;1550:;15\
    51:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;1563:;1564:;1565:;15\
    66:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1579:;1580:;15\
    81:;1514:0000;1582:;1583:;1584:;1206:0000;1357:0000;1518:0;1585:;1586:;1587:;1212:0;1362:0\
    \x3b1588:;1589:;1590:;1591:;1592:;1593:;1594:;1595:;1596:;1597:;1598:;1599:;1600:;1601:;16\
    02:;1603:;1604:;1605:;1606:;1607:;1608:;1609:;1610:;1611:;1612:;1613:;1614:;1615:;1616:;16\
    17:;1618:;1619:;1620:;1621:;1622:;1623:;1624:;1625:;1626:;1627:;1628:;1629:;1630:;1631:;16\
    32:;1633:;1634:;1635:;1636:;1637:;1638:;1639:;1640:;1641:;1642:;1643:;1644:;1645:;1646:;16\
    47:;1648:;1649:;1650:;1651:;1652:;1653:;1654:;1655:;1656:;1657:;1658:;1659:;1660:;1661:;16\
    62:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674:;1675:;1676:;16\
    77:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;1686:;1687:;1688:;1689:;1690:;1691:;16\
    92:;1693:;1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:;1703:;1704:;1705:;1706:;17\
    07:;1708:;1709:;1710:;1711:;1712:;1713:;1714:;1715:;1716:;1717:;1718:;1719:;1720:;1721:;17\
    22:;1723:;1724:;1725:"
/-- The recorded number of reversed routes for row 042. -/
def RouteRow042Reversals : ℕ := 4134366373608356499217461303333355568

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 260) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow042Reversals j.val == 1)
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 260, RouteRow042Check j :=
  Scan326337.checkRow (w := 260) RouteRow042 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow042Reversals j == 1)
    (42, 42 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 2) := doubleRoutes% "1726:;1481:1;1727:;1181:000;1333:000;1483:\
    000;1728:;1485:1000;1729:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739:;1740\
    :;1741:;1742:;1743:;1744:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754:;1755\
    :;1513:001;1756:;1203:001;1355:001;1582:00;1757:;1517:10;1758:;1209:10;1360:10;1585:101;17\
    59:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;1771:;1772:;1773:;17\
    74:;1775:;1776:;1777:;1778:;1779:;1780:;1781:;1782:;1783:;1784:;1785:;1786:;1787:;1788:;17\
    89:;1790:;1791:;1792:;1793:;1794:;1795:;1796:;1797:;1798:;1799:;1800:;1801:;1802:;1803:;18\
    04:;1805:;1806:;1807:;1808:;1809:;1810:;1811:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;18\
    19:;1820:;1821:;1515:0000;1757:0000;1584:100;1822:;1207:0000;1358:0000;1519:0;1759:0;1587:\
    01;1823:;1213:0;1363:0;1824:;1825:;1826:;1827:;1828:;1829:;1830:;1831:;1832:;1833:;1834:;1\
    835:;1836:;1837:;1838:;1839:;1840:;1841:;1842:;1843:;1844:;1845:;1846:;1847:;1848:;1849:;1\
    850:;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;1864:;1\
    865:;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;1879:;1\
    880:;1881:;1882:;1883:;1884:;1885:;1886:;1887:;1888:;1889:;1890:;1891:;1892:;1893:;1894:;1\
    895:;1896:;1897:;1898:;1899:;1900:;1901:;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1\
    910:;1911:;1912:;1913:;1914:;1915:;1916:;1917:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1\
    925:;1926:;1927:;1928:;1929:;1930:;1931:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1939:;1\
    940:;1941:;1942:;1943:;1944:;1945:;1946:;1947:;1948:;1949:;1950:;1951:;1952:;1953:;1954:;1\
    955:;1956:;1957:;1958:;1959:;1960:;1961:"
/-- The recorded number of reversed routes for row 043. -/
def RouteRow043Reversals : ℕ := 2320307658657751096499630315227054266

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 259) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow043Reversals j.val == 1)
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 259, RouteRow043Check j :=
  Scan326337.checkRow (w := 259) RouteRow043 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow043Reversals j == 1)
    (43, 43 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 2) := doubleRoutes% "1962:;1963:;1964:;1964:1;1965:;1966:;1967:\
    \x3b1967:1;1968:;1966:000;1967:000;1967:1000;1963:000;1964:000;1964:1000;1965:000;1968:000\
    \x3b1969:;1970:;1970:1;1971:;1969:000;1970:000;1970:1000;1971:000;1972:;1520:001;1760:001;\
    1214:001;1364:001;1588:00;1824:00;1520:10;1760:10;1214:10;1364:10;1588:101;1824:101;1973:;\
    1974:;1975:;1976:;1977:;1978:;1979:;1980:;1981:;1978:000;1979:000;1980:000;1974:000;1975:0\
    00;1976:000;1977:000;1981:000;1982:;1983:;1984:;1985:;1982:000;1983:000;1984:000;1985:000;\
    1986:;1987:;1988:;1989:;1987:000;1988:000;1989:000;1990:;1991:;1992:;1993:;1994:;1995:;199\
    6:;1997:;1998:;1999:;2000:;1996:000;1997:000;1998:000;1992:000;1993:000;1994:000;1995:000;\
    1999:000;2000:000;2001:;2002:;2003:;2004:;2001:000;2002:000;2003:000;2004:000;2005:;2006:;\
    1520:0000;1760:0000;1588:100;1824:100;1214:0000;1364:0000;1520:0;1760:0;1588:01;1824:01;12\
    14:0;1364:0;1973:0;1974:1;1976:1;1975:1;1977:1;1978:1;1980:1;1979:1;1981:1;1978:1000;1980:\
    1000;1979:1000;1974:1000;1976:1000;1975:1000;1977:1000;1981:1000;1982:1;1984:1;1983:1;1985\
    :1;1982:1000;1984:1000;1983:1000;1985:1000;1986:1;1987:1;1989:1;1988:1;1987:1000;1989:1000\
    \x3b1988:1000;1990:1;1991:1;1992:1;1994:1;1993:1;1995:1;1996:1;1998:1;1997:1;1999:1;2000:1\
    \x3b1996:1000;1998:1000;1997:1000;1992:1000;1994:1000;1993:1000;1995:1000;1999:1000;2000:1\
    000;2001:1;2003:1;2002:1;2004:1;2001:1000;2003:1000;2002:1000;2004:1000;2005:1;2006:1;2007\
    :;2008:;2008:1;2007:000;2008:000;2008:1000;2009:;2009:1;2010:;2011:;2011:1;2012:;2013:;201\
    4:;2014:1;2015:;2015:1;2013:000;2014:000;2014:1000;2010:000;2011:000;2011:1000;2012:000;20\
    15:000;2015:1000;2016:;2017:;2017:1;2018:;2016:000;2017:000;2017:1000;2018:000;2019:;2019:\
    1;2020:;2021:;2021:1;2020:000;2021:000;2021:1000;2022:;2023:;2023:1;2024:;2025:;2025:1;202\
    6:;2027:;2028:;2028:1;2029:;2030:;2030:1;2027:000;2028:000;2028:1000;2024:000;2025:000;202\
    5:1000;2026:000;2029:000;2030:000;2030:1000;2031:;2032:;2032:1;2033:;2031:000;2032:000;203\
    2:1000;2033:000;2034:;2035:;2035:1"
/-- The recorded number of reversed routes for row 052. -/
def RouteRow052Reversals : ℕ := 10383326066469427027659770766032896

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 250) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow052Reversals j.val == 1)
    (52, 52 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 250, RouteRow052Check j :=
  Scan326337.checkRow (w := 250) RouteRow052 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow052Reversals j == 1)
    (52, 52 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 053. -/
def RouteRow053 : Array (Route 2) := doubleRoutes% "2036:;2037:;2037:1;2038:;2039:;2040:;2040:\
    1;2041:;2042:;2043:;2043:1;2044:;2045:;2045:1;2046:;2047:;2048:;2049:;2049:1;2050:;2051:;2\
    052:;2052:1;2053:;2054:;1522:001;1762:001;1216:001;1366:001;1591:00;1827:00;1533:10;1773:1\
    0;1227:10;1377:10;1602:101;1838:101;1975:001;2055:;2056:;2057:;2058:;2059:;2060:;2061:;206\
    2:;2063:;2064:;2065:;2066:;2067:;2068:;2069:;2070:;2071:;2072:;2073:;2074:;2075:;2076:;207\
    7:;2078:;2079:;2080:;2081:;2082:;2083:;2084:;2085:;2086:;2087:;2088:;2089:;2090:;2091:;209\
    2:;2093:;2094:;2095:;2096:;2097:;2098:;2099:;2100:;2101:;2102:;2103:;2104:;2105:;2106:;210\
    7:;2108:;2109:;2110:;2111:;2112:;2113:;2114:;2115:;1522:0000;1762:0000;1591:100;1827:100;1\
    216:0000;1366:0000;1533:0;1773:0;1602:01;1838:01;1227:0;1377:0;1975:0000;2055:1;2057:1;205\
    6:1;2058:1;2059:1;2061:1;2060:1;2062:1;2063:1;2065:1;2064:1;2066:1;2068:1;2067:0;2069:1;20\
    70:1;2071:1;2073:1;2072:1;2074:1;2075:1;2077:1;2076:1;2078:1;2079:1;2080:1;2082:1;2081:1;2\
    083:1;2085:1;2084:1;2086:1;2087:1;2088:1;2090:1;2089:1;2091:1;2092:1;2094:1;2093:1;2095:1;\
    2096:1;2097:1;2099:1;2098:1;2100:1;2102:1;2101:1;2103:1;2104:1;2105:1;2106:1;2108:1;2107:1\
    \x3b2109:1;2110:1;2112:1;2111:1;2113:1;2114:1;2115:1;2116:;2117:;2117:1;2118:;2119:;2119:1\
    \x3b2120:;2120:1;2121:;2122:;2122:1;2123:;2124:;2125:;2125:1;2126:;2126:1;2127:;2128:;2128\
    :1;2129:;2130:;2130:1;2131:;2132:;2132:1;2133:;2134:;2134:1;2135:;2136:;2137:;2137:1;2138:\
    \x3b2139:;2139:1;2140:;2141:;2141:1;2142:;2143:;2143:1;2144:;2145:;2145:1;2146:;2147:;2147\
    :1;2148:;2149:;2150:;2150:1;2151:;2152:;2152:1;2153:;2154:;2154:1;2155:;2156:;2156:1;2157:\
    \x3b2158:;2159:;2159:1;2160:;2161:;2161:1;2162:;2163:;2164:;2164:1;2165:;2166:;2167:;2167:\
    1"
/-- The recorded number of reversed routes for row 053. -/
def RouteRow053Reversals : ℕ := 42540487528150542646435655951792996352

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 249) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow053Reversals j.val == 1)
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 249, RouteRow053Check j :=
  Scan326337.checkRow (w := 249) RouteRow053 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow053Reversals j == 1)
    (53, 53 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 2) := doubleRoutes% "2168:;2169:;2170:;2171:;2172:;2173:;2174:;\
    2175:;2176:;2177:;2045:000;2178:;2179:;2180:;2181:;2182:;2183:;2184:;2185:;2186:;2187:;218\
    8:;2189:;2190:;1521:001;1761:001;1215:001;1365:001;1589:00;1825:00;1532:10;1772:10;1226:10\
    \x3b1376:10;1600:101;1836:101;1974:001;2191:;2055:001;2192:;2193:;2194:;2195:;2196:;2197:;\
    2198:;2199:;2200:;2201:;2066:10;2202:;2203:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;2211\
    :;2212:;2213:;2214:;2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222:;2223:;2224:;2225:;2226\
    :;2227:;2228:;2229:;2230:;2231:;2232:;2233:;2234:;2235:;2236:;2237:;2238:;2239:;2240:;2241\
    :;2242:;2243:;2244:;2245:;2246:;2247:;2248:;2249:;1523:0000;1763:0000;1590:100;1826:100;12\
    17:0000;1367:0000;1534:0;1774:0;1601:01;1837:01;1228:0;1378:0;1976:0000;2192:0000;2250:;20\
    57:0000;2251:;2252:;2253:;2254:;2255:;2256:;2257:;2258:;2202:0;2259:;2068:0;2260:;2261:;22\
    62:;2263:;2264:;2265:;2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;22\
    77:;2278:;2279:;2280:;2281:;2282:;2283:;2284:;2285:;2286:;2287:;2288:;2289:;2290:;2291:;22\
    92:;2293:;2294:;2295:;2296:;2297:;2298:;2299:;2300:;2301:;2302:;2303:;2304:;2305:;2306:;23\
    07:;2308:;2309:;2310:;2311:;2312:;2313:;2314:;2315:;2316:;2317:;2318:;2319:;2320:;2321:;23\
    22:;2323:;2324:;2325:;2326:;2327:;2328:;2329:;2330:;2331:;2332:;2333:;2334:;2335:;2336:;23\
    37:;2338:;2339:;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2347:;2348:;2349:;2350:;2351:;23\
    52:;2353:;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;2362:;2363:;2364:;2365:;2366:;23\
    67:;2368:;2369:;2370:;2371:;2372:;2373:;2374:;2375:;2376:;2377:;2378:;2379:;2380:;2381:;23\
    82:"
/-- The recorded number of reversed routes for row 054. -/
def RouteRow054Reversals : ℕ := 26600136489361271883904945682672256000

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 248) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow054Reversals j.val == 1)
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 248, RouteRow054Check j :=
  Scan326337.checkRow (w := 248) RouteRow054 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow054Reversals j == 1)
    (54, 54 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 2) := doubleRoutes% "2383:;2384:;2385:;2385:1;2386:;2387:;2388:\
    \x3b2388:1;2046:000;2180:000;2180:1000;2389:;2390:;2391:;2392:;2392:1;2393:;2394:;2395:;23\
    95:1;2396:;2397:;1524:001;1764:001;1218:001;1368:001;1592:00;1828:00;1535:10;1775:10;1229:\
    10;1379:10;1603:101;1839:101;1977:001;2193:001;2058:001;2251:00;2398:;2399:;2400:;2401:;24\
    02:;2403:;2404:;2405:;2203:10;2069:10;2260:101;2406:;2407:;2408:;2409:;2410:;2411:;2412:;2\
    413:;2414:;2415:;2416:;2417:;2418:;2419:;2420:;2421:;2422:;2423:;2424:;2425:;2426:;2427:;2\
    428:;2429:;2430:;2431:;2432:;2433:;2434:;2435:;2436:;2437:;2438:;2439:;2440:;2441:;2442:;2\
    443:;2444:;2445:;2446:;2447:;2448:;2449:;2450:;2451:;2452:;1524:0000;1764:0000;1592:100;18\
    28:100;1218:0000;1368:0000;1535:0;1775:0;1603:01;1839:01;1229:0;1379:0;1977:0000;2193:0000\
    \x3b2251:100;2058:0000;2398:1;2399:1;2401:1;2400:1;2402:1;2403:1;2405:1;2404:1;2203:0;2260\
    :01;2069:0;2406:0;2407:1;2408:1;2410:1;2409:1;2411:1;2412:1;2414:1;2413:1;2415:1;2416:1;24\
    17:1;2419:1;2418:1;2420:1;2422:1;2421:1;2423:1;2424:1;2425:1;2427:1;2426:1;2428:1;2429:1;2\
    431:1;2430:1;2432:1;2433:1;2434:1;2436:1;2435:1;2437:1;2439:1;2438:1;2440:1;2441:1;2442:1;\
    2443:1;2445:1;2444:1;2446:1;2447:1;2449:1;2448:1;2450:1;2451:1;2452:1;2453:;2454:;2454:1;2\
    455:;2456:;2456:1;2457:;2457:1;2458:;2459:;2459:1;2460:;2461:;2462:;2462:1;2463:;2463:1;24\
    64:;2465:;2465:1;2466:;2467:;2467:1;2468:;2469:;2469:1;2470:;2471:;2471:1;2472:;2473:;2474\
    :;2474:1;2475:;2476:;2476:1;2477:;2478:;2478:1;2479:;2480:;2480:1;2481:;2482:;2482:1;2483:\
    \x3b2484:;2484:1;2485:;2486:;2487:;2487:1;2488:;2489:;2489:1;2490:;2491:;2491:1;2492:;2493\
    :;2493:1;2494:;2495:;2496:;2496:1;2497:;2498:;2498:1;2499:;2500:;2501:;2501:1;2502:;2503:;\
    2504:;2504:1"
/-- The recorded number of reversed routes for row 056. -/
def RouteRow056Reversals : ℕ := 19943612154404110406921791663073396480

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 246) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow056Reversals j.val == 1)
    (56, 56 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 246, RouteRow056Check j :=
  Scan326337.checkRow (w := 246) RouteRow056 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow056Reversals j == 1)
    (56, 56 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 057. -/
def RouteRow057 : Array (Route 2) := doubleRoutes% "2505:;2506:;2506:1;2507:;2508:;2509:;2509:\
    1;2042:000;2175:000;2175:1000;2387:000;2510:;2511:;2512:;2512:1;2513:;2514:;2515:;2515:1;2\
    516:;2517:;1526:001;1766:001;1220:001;1370:001;1595:00;1831:00;1530:10;1770:10;1224:10;137\
    4:10;1599:101;1835:101;1979:001;2195:001;2060:001;2254:00;2400:001;2518:;2519:;2520:;2521:\
    \x3b2522:;2523:;2524:;2199:10;2064:10;2258:101;2404:10;2525:;2526:;2527:;2528:;2529:;2530:\
    \x3b2531:;2532:;2533:;2534:;2535:;2536:;2537:;2538:;2539:;2540:;2541:;2542:;2543:;2544:;25\
    45:;2546:;2547:;2548:;2549:;2550:;2551:;2552:;2553:;2554:;2555:;2556:;2557:;2558:;2559:;25\
    60:;2561:;2562:;2563:;2564:;2565:;2566:;2567:;2568:;2569:;2570:;1526:0000;1766:0000;1595:1\
    00;1831:100;1220:0000;1370:0000;1530:0;1770:0;1599:01;1835:01;1224:0;1374:0;1979:0000;2195\
    :0000;2254:100;2060:0000;2400:0000;2518:1;2520:1;2519:1;2521:1;2522:1;2524:1;2523:0;2199:0\
    \x3b2258:01;2064:0;2404:0;2525:1;2526:1;2528:1;2527:1;2529:1;2530:1;2532:1;2531:1;2533:1;2\
    534:1;2535:1;2537:1;2536:1;2538:1;2540:1;2539:1;2541:1;2542:1;2543:1;2545:1;2544:1;2546:1;\
    2547:1;2549:1;2548:1;2550:1;2551:1;2552:1;2554:1;2553:1;2555:1;2557:1;2556:1;2558:1;2559:1\
    \x3b2560:1;2561:1;2563:1;2562:1;2564:1;2565:1;2567:1;2566:1;2568:1;2569:1;2570:1;2571:;257\
    2:;2572:1;2573:;2574:;2574:1;2575:;2575:1;2576:;2577:;2577:1;2578:;2579:;2580:;2580:1;2581\
    :;2581:1;2582:;2583:;2583:1;2584:;2585:;2585:1;2586:;2587:;2587:1;2588:;2589:;2589:1;2590:\
    \x3b2591:;2592:;2592:1;2593:;2594:;2594:1;2595:;2596:;2596:1;2597:;2598:;2598:1;2599:;2600\
    :;2600:1;2601:;2602:;2602:1;2603:;2604:;2605:;2605:1;2606:;2607:;2607:1;2608:;2609:;2609:1\
    \x3b2610:;2611:;2611:1;2612:;2613:;2614:;2614:1;2615:;2616:;2616:1;2617:;2618:;2619:;2619:\
    1;2620:;2621:;2622:;2622:1"
/-- The recorded number of reversed routes for row 057. -/
def RouteRow057Reversals : ℕ := 10306709224577551585501394457187059584

/-- The route validity condition for a column of row 057. -/
abbrev RouteRow057Check (j : Fin 245) : Prop :=
  let route := (RouteRow057[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow057Reversals j.val == 1)
    (57, 57 + j.val) = true

theorem RouteRow057OK : ∀ j : Fin 245, RouteRow057Check j :=
  Scan326337.checkRow (w := 245) RouteRow057 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow057Reversals j == 1)
    (57, 57 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 058. -/
def RouteRow058 : Array (Route 2) := doubleRoutes% "2623:;2624:;2625:;2509:000;2626:;2627:;204\
    3:000;2176:000;2177:1000;2388:000;2628:;2629:;2630:;2631:;2632:;2633:;2634:;2635:;2636:;26\
    37:;1525:001;1765:001;1219:001;1369:001;1593:00;1829:00;1529:10;1769:10;1223:10;1373:10;15\
    97:101;1833:101;1978:001;2194:001;2059:001;2252:00;2399:001;2638:;2518:001;2639:;2640:;264\
    1:;2522:10;2642:;2198:10;2063:10;2256:101;2403:10;2643:;2644:;2645:;2646:;2647:;2648:;2649\
    :;2650:;2651:;2652:;2653:;2654:;2655:;2656:;2657:;2658:;2659:;2660:;2661:;2662:;2663:;2664\
    :;2665:;2666:;2667:;2668:;2669:;2670:;2671:;2672:;2673:;2674:;2675:;2676:;2677:;2678:;2679\
    :;2680:;2681:;2682:;2683:;2684:;2685:;2686:;2687:;2688:;1527:0000;1767:0000;1594:100;1830:\
    100;1221:0000;1371:0000;1531:0;1771:0;1598:01;1834:01;1225:0;1375:0;1980:0000;2196:0000;22\
    53:100;2061:0000;2401:0000;2639:0000;2689:;2520:0000;2690:;2642:0;2691:;2524:0;2200:0;2257\
    :01;2065:0;2405:0;2692:;2693:;2694:;2695:;2696:;2697:;2698:;2699:;2700:;2701:;2702:;2703:;\
    2704:;2705:;2706:;2707:;2708:;2709:;2710:;2711:;2712:;2713:;2714:;2715:;2716:;2717:;2718:;\
    2719:;2720:;2721:;2722:;2723:;2724:;2725:;2726:;2727:;2728:;2729:;2730:;2731:;2732:;2733:;\
    2734:;2735:;2736:;2737:;2738:;2739:;2740:;2741:;2742:;2743:;2744:;2745:;2746:;2747:;2748:;\
    2749:;2750:;2751:;2752:;2753:;2754:;2755:;2756:;2757:;2758:;2759:;2760:;2761:;2762:;2763:;\
    2764:;2765:;2766:;2767:;2768:;2769:;2770:;2771:;2772:;2773:;2774:;2775:;2776:;2777:;2778:;\
    2779:;2780:;2781:;2782:;2783:;2784:;2785:;2786:;2787:;2788:;2789:;2790:;2791:;2792:;2793:;\
    2794:;2795:;2796:;2797:;2798:;2799:;2800:;2801:;2802:;2803:;2804:;2805:;2806:;2807:;2808:;\
    2809:;2810:;2811:;2812:;2813:"
/-- The recorded number of reversed routes for row 058. -/
def RouteRow058Reversals : ℕ := 5207873729303391482850272112974758856

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 244) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow058Reversals j.val == 1)
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 244, RouteRow058Check j :=
  Scan326337.checkRow (w := 244) RouteRow058 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow058Reversals j == 1)
    (58, 58 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "2814:;2510:000;2628:000;2628:1000;2047:000\
    \x3b2181:000;2181:1000;2390:000;2815:;2816:;2817:;2817:1;2818:;2819:;2820:;2820:1;2821:;28\
    22:;1528:001;1768:001;1222:001;1372:001;1596:00;1832:00;1536:10;1776:10;1230:10;1380:10;16\
    04:101;1840:101;1981:001;2197:001;2062:001;2255:00;2402:001;2640:001;2521:001;2690:00;2823\
    :;2643:10;2525:10;2692:101;2204:10;2070:10;2261:101;2407:10;2824:;2825:;2826:;2827:;2828:;\
    2829:;2830:;2831:;2832:;2833:;2834:;2835:;2836:;2837:;2838:;2839:;2840:;2841:;2842:;2843:;\
    2844:;2845:;2846:;2847:;2848:;2849:;2850:;2851:;2852:;2853:;2854:;2855:;2856:;2857:;2858:;\
    2859:;2860:;2861:;2862:;2863:;2864:;2865:;2866:;2867:;2868:;2869:;1528:0000;1768:0000;1596\
    :100;1832:100;1222:0000;1372:0000;1536:0;1776:0;1604:01;1840:01;1230:0;1380:0;1981:0000;21\
    97:0000;2255:100;2062:0000;2402:0000;2640:0000;2690:100;2521:0000;2823:1;2643:0;2692:01;25\
    25:0;2204:0;2261:01;2070:0;2407:0;2824:0;2825:1;2827:1;2826:1;2828:1;2829:1;2831:1;2830:1;\
    2832:1;2833:1;2834:1;2836:1;2835:1;2837:1;2839:1;2838:1;2840:1;2841:1;2842:1;2844:1;2843:1\
    \x3b2845:1;2846:1;2848:1;2847:1;2849:1;2850:1;2851:1;2853:1;2852:1;2854:1;2856:1;2855:1;28\
    57:1;2858:1;2859:1;2860:1;2862:1;2861:1;2863:1;2864:1;2866:1;2865:1;2867:1;2868:1;2869:1;2\
    870:;2871:;2871:1;2872:;2873:;2873:1;2874:;2874:1;2875:;2876:;2876:1;2877:;2878:;2879:;287\
    9:1;2880:;2880:1;2881:;2882:;2882:1;2883:;2884:;2884:1;2885:;2886:;2886:1;2887:;2888:;2888\
    :1;2889:;2890:;2891:;2891:1;2892:;2893:;2893:1;2894:;2895:;2895:1;2896:;2897:;2897:1;2898:\
    \x3b2899:;2899:1;2900:;2901:;2901:1;2902:;2903:;2904:;2904:1;2905:;2906:;2906:1;2907:;2908\
    :;2908:1;2909:;2910:;2910:1;2911:;2912:;2913:;2913:1;2914:;2915:;2915:1;2916:;2917:;2918:;\
    2918:1;2919:;2920:;2921:;2921:1"
/-- The recorded number of reversed routes for row 060. -/
def RouteRow060Reversals : ℕ := 2653263689759536761037632618500980990

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 242) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow060Reversals j.val == 1)
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 242, RouteRow060Check j :=
  Scan326337.checkRow (w := 242) RouteRow060 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow060Reversals j == 1)
    (60, 60 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "2922:;2923:;2923:1;2924:;2925:;2926:;2926:\
    1;2927:;2928:;1538:001;1778:001;1232:001;1382:001;1607:00;1843:00;1542:10;1782:10;1236:10;\
    1386:10;1611:101;1847:101;1983:001;2206:001;2072:001;2264:00;2409:001;2645:001;2527:001;26\
    95:00;2826:001;2649:10;2531:10;2699:101;2210:10;2076:10;2268:101;2413:10;2830:10;2929:;293\
    0:;2931:;2932:;2933:;2934:;2935:;2936:;2937:;2938:;2939:;2940:;2941:;2942:;2943:;2944:;294\
    5:;2946:;2947:;2948:;2949:;2950:;2951:;2952:;2953:;2954:;2955:;2956:;2957:;2958:;2959:;296\
    0:;2961:;2962:;2963:;2964:;2965:;2966:;2967:;2968:;2969:;2970:;2971:;2972:;2973:;1538:0000\
    \x3b1778:0000;1607:100;1843:100;1232:0000;1382:0000;1542:0;1782:0;1611:01;1847:01;1236:0;1\
    386:0;1983:0000;2206:0000;2264:100;2072:0000;2409:0000;2645:0000;2695:100;2527:0000;2826:0\
    000;2649:0;2699:01;2531:0;2210:0;2268:01;2076:0;2413:0;2830:0;2929:1;2931:1;2930:1;2932:1;\
    2933:1;2935:1;2934:0;2936:1;2937:1;2938:1;2940:1;2939:1;2941:1;2943:1;2942:1;2944:1;2945:1\
    \x3b2946:1;2948:1;2947:1;2949:1;2950:1;2952:1;2951:1;2953:1;2954:1;2955:1;2957:1;2956:1;29\
    58:1;2960:1;2959:1;2961:1;2962:1;2963:1;2964:1;2966:1;2965:1;2967:1;2968:1;2970:1;2969:1;2\
    971:1;2972:1;2973:1;2974:;2975:;2975:1;2976:;2977:;2977:1;2978:;2978:1;2979:;2980:;2980:1;\
    2981:;2982:;2983:;2983:1;2984:;2984:1;2985:;2986:;2986:1;2987:;2988:;2988:1;2989:;2990:;29\
    90:1;2991:;2992:;2992:1;2993:;2994:;2995:;2995:1;2996:;2997:;2997:1;2998:;2999:;2999:1;300\
    0:;3001:;3001:1;3002:;3003:;3003:1;3004:;3005:;3005:1;3006:;3007:;3008:;3008:1;3009:;3010:\
    \x3b3010:1;3011:;3012:;3012:1;3013:;3014:;3014:1;3015:;3016:;3017:;3017:1;3018:;3019:;3019\
    :1;3020:;3021:;3022:;3022:1;3023:;3024:;3025:;3025:1"
/-- The recorded number of reversed routes for row 069. -/
def RouteRow069Reversals : ℕ := 337499295795092389297565502879563264

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 233) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 233, RouteRow069Check j :=
  Scan326337.checkRow (w := 233) RouteRow069 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow069Reversals j == 1)
    (69, 69 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 070. -/
def RouteRow070 : Array (Route 2) := doubleRoutes% "3026:;3027:;3028:;2926:000;3029:;3030:;303\
    1:;3032:;1537:001;1777:001;1231:001;1381:001;1605:00;1841:00;1541:10;1781:10;1235:10;1385:\
    10;1609:101;1845:101;1982:001;2205:001;2071:001;2262:00;2408:001;2644:001;2526:001;2693:00\
    \x3b2825:001;2648:10;2530:10;2697:101;2209:10;2075:10;2266:101;2412:10;2829:10;3033:;2929:\
    001;3034:;3035:;3036:;2933:10;3037:;3038:;3039:;3040:;3041:;3042:;3043:;3044:;3045:;3046:;\
    3047:;3048:;3049:;3050:;3051:;3052:;3053:;3054:;3055:;3056:;3057:;3058:;3059:;3060:;3061:;\
    3062:;3063:;3064:;3065:;3066:;3067:;3068:;3069:;3070:;3071:;3072:;3073:;3074:;3075:;1539:0\
    000;1779:0000;1606:100;1842:100;1233:0000;1383:0000;1543:0;1783:0;1610:01;1846:01;1237:0;1\
    387:0;1984:0000;2207:0000;2263:100;2073:0000;2410:0000;2646:0000;2694:100;2528:0000;2827:0\
    000;2650:0;2698:01;2532:0;2211:0;2267:01;2077:0;2414:0;2831:0;3034:0000;3076:;2931:0000;30\
    77:;3037:0;3078:;2935:0;3079:;3080:;3081:;3082:;3083:;3084:;3085:;3086:;3087:;3088:;3089:;\
    3090:;3091:;3092:;3093:;3094:;3095:;3096:;3097:;3098:;3099:;3100:;3101:;3102:;3103:;3104:;\
    3105:;3106:;3107:;3108:;3109:;3110:;3111:;3112:;3113:;3114:;3115:;3116:;3117:;3118:;3119:;\
    3120:;3121:;3122:;3123:;3124:;3125:;3126:;3127:;3128:;3129:;3130:;3131:;3132:;3133:;3134:;\
    3135:;3136:;3137:;3138:;3139:;3140:;3141:;3142:;3143:;3144:;3145:;3146:;3147:;3148:;3149:;\
    3150:;3151:;3152:;3153:;3154:;3155:;3156:;3157:;3158:;3159:;3160:;3161:;3162:;3163:;3164:;\
    3165:;3166:;3167:;3168:;3169:;3170:;3171:;3172:;3173:;3174:;3175:;3176:;3177:;3178:;3179:;\
    3180:;3181:;3182:;3183:;3184:;3185:;3186:;3187:;3188:;3189:;3190:;3191:;3192:"
/-- The recorded number of reversed routes for row 070. -/
def RouteRow070Reversals : ℕ := 223268764912161884748357635821010696

/-- The route validity condition for a column of row 070. -/
abbrev RouteRow070Check (j : Fin 232) : Prop :=
  let route := (RouteRow070[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow070Reversals j.val == 1)
    (70, 70 + j.val) = true

theorem RouteRow070OK : ∀ j : Fin 232, RouteRow070Check j :=
  Scan326337.checkRow (w := 232) RouteRow070 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow070Reversals j == 1)
    (70, 70 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 2) := doubleRoutes% "3193:;2927:000;3031:000;3031:1000;3194:;31\
    95:;1540:001;1780:001;1234:001;1384:001;1608:00;1844:00;1544:10;1784:10;1238:10;1388:10;16\
    12:101;1848:101;1985:001;2208:001;2074:001;2265:00;2411:001;2647:001;2529:001;2696:00;2828\
    :001;2651:10;2533:10;2700:101;2212:10;2078:10;2269:101;2415:10;2832:10;3035:001;2932:001;3\
    077:00;3196:;3038:10;2936:10;3079:101;3197:;3198:;3199:;3200:;3201:;3202:;3203:;3204:;3205\
    :;3206:;3207:;3208:;3209:;3210:;3211:;3212:;3213:;3214:;3215:;3216:;3217:;3218:;3219:;3220\
    :;3221:;3222:;3223:;3224:;3225:;3226:;3227:;3228:;3229:;3230:;3231:;3232:;3233:;3234:;1540\
    :0000;1780:0000;1608:100;1844:100;1234:0000;1384:0000;1544:0;1784:0;1612:01;1848:01;1238:0\
    \x3b1388:0;1985:0000;2208:0000;2265:100;2074:0000;2411:0000;2647:0000;2696:100;2529:0000;2\
    828:0000;2651:0;2700:01;2533:0;2212:0;2269:01;2078:0;2415:0;2832:0;3035:0000;3077:100;2932\
    :0000;3196:1;3038:0;3079:01;2936:0;3197:0;3198:1;3199:1;3201:1;3200:1;3202:1;3204:1;3203:1\
    \x3b3205:1;3206:1;3207:1;3209:1;3208:1;3210:1;3211:1;3213:1;3212:1;3214:1;3215:1;3216:1;32\
    18:1;3217:1;3219:1;3221:1;3220:1;3222:1;3223:1;3224:1;3225:1;3227:1;3226:1;3228:1;3229:1;3\
    231:1;3230:1;3232:1;3233:1;3234:1;3235:;3236:;3236:1;3237:;3238:;3238:1;3239:;3239:1;3240:\
    \x3b3241:;3241:1;3242:;3243:;3244:;3244:1;3245:;3245:1;3246:;3247:;3247:1;3248:;3249:;3249\
    :1;3250:;3251:;3251:1;3252:;3253:;3253:1;3254:;3255:;3256:;3256:1;3257:;3258:;3258:1;3259:\
    \x3b3260:;3260:1;3261:;3262:;3262:1;3263:;3264:;3264:1;3265:;3266:;3266:1;3267:;3268:;3269\
    :;3269:1;3270:;3271:;3271:1;3272:;3273:;3273:1;3274:;3275:;3275:1;3276:;3277:;3278:;3278:1\
    \x3b3279:;3280:;3280:1;3281:;3282:;3283:;3283:1;3284:;3285:;3286:;3286:1"
/-- The recorded number of reversed routes for row 072. -/
def RouteRow072Reversals : ℕ := 160961202613370730664834880199720910

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 230) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow072Reversals j.val == 1)
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 230, RouteRow072Check j :=
  Scan326337.checkRow (w := 230) RouteRow072 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow072Reversals j == 1)
    (72, 72 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 077. -/
def RouteRow077 : Array (Route 2) := doubleRoutes% "3287:;1545:001;1785:001;1239:001;1389:001;\
    1613:00;1849:00;1545:10;1785:10;1239:10;1389:10;1613:101;1849:101;1986:10;2213:001;2079:00\
    1;2270:00;2416:001;2652:001;2534:001;2701:00;2833:001;2652:10;2534:10;2701:101;2213:10;207\
    9:10;2270:101;2416:10;2833:10;3039:001;2937:001;3080:00;3198:001;3039:10;2937:10;3080:101;\
    3198:10;3288:;3289:;3290:;3291:;3289:000;3290:000;3291:000;3292:;3293:;3294:;3295:;3296:;3\
    297:;3298:;3299:;3300:;3301:;3302:;3298:000;3299:000;3300:000;3294:000;3295:000;3296:000;3\
    297:000;3301:000;3302:000;3303:;3304:;3305:;3306:;3303:000;3304:000;3305:000;3306:000;3307\
    :;3308:;1545:0000;1785:0000;1613:100;1849:100;1239:0000;1389:0000;1545:0;1785:0;1613:01;18\
    49:01;1239:0;1389:0;1986:0;2213:0000;2270:100;2079:0000;2416:0000;2652:0000;2701:100;2534:\
    0000;2833:0000;2652:0;2701:01;2534:0;2213:0;2270:01;2079:0;2416:0;2833:0;3039:0000;3080:10\
    0;2937:0000;3198:0000;3039:0;3080:01;2937:0;3198:0;3288:0;3289:1;3291:1;3290:1;3289:1000;3\
    291:1000;3290:1000;3292:1;3293:1;3294:1;3296:1;3295:1;3297:1;3298:1;3300:1;3299:1;3301:1;3\
    302:1;3298:1000;3300:1000;3299:1000;3294:1000;3296:1000;3295:1000;3297:1000;3301:1000;3302\
    :1000;3303:1;3305:1;3304:1;3306:1;3303:1000;3305:1000;3304:1000;3306:1000;3307:1;3308:1;33\
    09:;3310:;3310:1;3309:000;3310:000;3310:1000;3311:;3311:1;3312:;3313:;3313:1;3314:;3315:;3\
    316:;3316:1;3317:;3317:1;3315:000;3316:000;3316:1000;3312:000;3313:000;3313:1000;3314:000;\
    3317:000;3317:1000;3318:;3319:;3319:1;3320:;3318:000;3319:000;3319:1000;3320:000;3321:;332\
    1:1;3322:;3323:;3323:1;3322:000;3323:000;3323:1000;3324:;3325:;3325:1;3326:;3327:;3327:1;3\
    328:;3329:;3330:;3330:1;3331:;3332:;3332:1;3329:000;3330:000;3330:1000;3326:000;3327:000;3\
    327:1000;3328:000;3331:000;3332:000;3332:1000;3333:;3334:;3334:1;3335:;3333:000;3334:000;3\
    334:1000;3335:000;3336:;3337:;3337:1"
/-- The recorded number of reversed routes for row 077. -/
def RouteRow077Reversals : ℕ := 10384593717031876325198310374637566

/-- The route validity condition for a column of row 077. -/
abbrev RouteRow077Check (j : Fin 225) : Prop :=
  let route := (RouteRow077[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow077Reversals j.val == 1)
    (77, 77 + j.val) = true

theorem RouteRow077OK : ∀ j : Fin 225, RouteRow077Check j :=
  Scan326337.checkRow (w := 225) RouteRow077 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow077Reversals j == 1)
    (77, 77 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 116. -/
def RouteRow116 : Array (Route 2) := doubleRoutes% "3338:;3339:;3340:;3341:;3342:;3343:;3344:;\
    3345:;3346:;3347:;3348:;3349:;3350:;3351:;3352:;3353:;3354:;3355:;3356:;3357:;3358:;3359:;\
    3360:;3361:;3362:;3363:;3364:;3365:;3366:;3367:;3368:;3369:;3370:;3371:;3372:;3373:;1651:0\
    000;1887:0000;1652:100;1888:100;1277:0000;1427:0000;1654:0;1890:0;1655:01;1891:01;1279:0;1\
    429:0;2008:0000;2308:0000;2309:100;2117:0000;2454:0000;2739:0000;2740:100;2572:0000;2871:0\
    000;2742:0;2743:01;2574:0;2311:0;2312:01;2119:0;2456:0;2873:0;3118:0000;3119:100;2975:0000\
    \x3b3236:0000;3121:0;3122:01;2977:0;3238:0;3310:0000;3374:;3375:;3376:;3377:;3378:;3379:;3\
    380:;3381:;3382:;3383:;3384:;3385:;3386:;3387:;3388:;3389:;3390:;3391:;3392:;3393:;3394:;3\
    395:;3396:;3397:;3398:;3399:;3400:;3401:;3402:;3403:;3404:;3405:;3406:;3407:;3408:;3409:;3\
    410:;3376:00;3411:;3412:;3379:101;3413:;3414:;3415:;3416:;3417:;3418:;3419:;3420:;3421:;34\
    22:;3423:;3424:;3425:;3426:;3427:;3428:;3429:;3430:;3431:;3432:;3433:;3434:;3435:;3436:;34\
    37:;3438:;3439:;3440:;3441:;3442:;3443:;3444:;3445:;3446:;3447:;3448:;3449:;3450:;3451:;34\
    52:;3453:;3454:;3455:;3456:;3457:;3458:;3459:;3460:;3461:;3462:;3463:;3464:;3465:;3466:;34\
    67:;3468:;3469:;3470:;3471:;3472:;3473:;3474:;3475:;3476:;3477:;3478:;3479:;3480:;3481:;34\
    82:;3483:"
/-- The recorded number of reversed routes for row 116. -/
def RouteRow116Reversals : ℕ := 23365335863425613794318643342868480

/-- The route validity condition for a column of row 116. -/
abbrev RouteRow116Check (j : Fin 186) : Prop :=
  let route := (RouteRow116[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow116Reversals j.val == 1)
    (116, 116 + j.val) = true

theorem RouteRow116OK : ∀ j : Fin 186, RouteRow116Check j :=
  Scan326337.checkRow (w := 186) RouteRow116 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow116Reversals j == 1)
    (116, 116 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 118. -/
def RouteRow118 : Array (Route 2) := doubleRoutes% "3484:;3343:000;3343:10;3485:;3486:;3486:00\
    1;3487:;3487:001;3488:;3489:;3490:;3490:001;3491:;3492:;3492:001;3493:;3493:001;3494:;3495\
    :;3495:001;3496:;3497:;3498:;3498:001;3499:;3499:001;3500:;3501:;3502:;3502:001;3503:;3504\
    :;3505:;3505:001;1650:0000;1886:0000;1650:100;1886:100;1276:100;1426:100;1653:0;1889:0;165\
    3:01;1889:01;1278:0;1428:0;2007:100;2307:0000;2307:100;2116:100;2453:100;2738:0000;2738:10\
    0;2571:100;2870:100;2741:0;2741:01;2573:0;2310:0;2310:01;2118:0;2455:0;2872:0;3117:0000;31\
    17:100;2974:100;3235:100;3120:0;3120:01;2976:0;3237:0;3309:100;3375:1;3506:;3410:0000;3378\
    :1000;3507:;3412:0;3508:;3509:;3510:;3511:;3512:;3513:;3514:;3515:;3516:;3517:;3518:;3519:\
    \x3b3520:;3521:;3522:;3523:;3524:;3525:;3526:;3527:;3528:;3529:;3530:;3531:;3532:;3533:;35\
    34:;3535:;3536:;3537:;3506:00;3375:00;3410:100;3507:001;3378:101;3412:01;3508:001;3509:001\
    \x3b3511:001;3510:001;3512:001;3513:001;3515:001;3514:001;3516:001;3517:001;3518:001;3520:\
    001;3519:001;3521:001;3523:001;3522:001;3524:001;3525:001;3526:001;3527:001;3529:001;3528:\
    001;3530:001;3531:001;3533:001;3532:001;3534:001;3535:001;3536:001;3537:001;3538:;3538:001\
    \x3b3539:;3540:;3540:001;3541:;3542:;3542:001;3543:;3544:;3544:001;3545:;3546:;3547:;3547:\
    001;3548:;3549:;3549:001;3550:;3551:;3551:001;3552:;3553:;3553:001;3554:;3555:;3556:;3556:\
    001;3557:;3558:;3558:001;3559:;3560:;3561:;3561:001;3562:;3563:;3564:;3564:001;3565:"
/-- The recorded number of reversed routes for row 118. -/
def RouteRow118Reversals : ℕ := 17848520451430698831285567631654918

/-- The route validity condition for a column of row 118. -/
abbrev RouteRow118Check (j : Fin 184) : Prop :=
  let route := (RouteRow118[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow118Reversals j.val == 1)
    (118, 118 + j.val) = true

theorem RouteRow118OK : ∀ j : Fin 184, RouteRow118Check j :=
  Scan326337.checkRow (w := 184) RouteRow118 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow118Reversals j == 1)
    (118, 118 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 122. -/
def RouteRow122 : Array (Route 2) := doubleRoutes% "3566:;3567:;3568:;3569:;3570:;3571:;3572:;\
    3573:;3574:;3575:;3576:;3572:000;3573:000;3574:000;3568:000;3569:000;3570:000;3571:000;357\
    5:000;3576:000;3577:;3578:;3579:;3580:;3577:000;3578:000;3579:000;3580:000;3581:;3582:;165\
    6:0000;1892:0000;1657:100;1893:100;1280:0000;1430:0000;1656:0;1892:0;1657:01;1893:01;1280:\
    0;1430:0;2009:0;2313:0000;2314:100;2120:0000;2457:0000;2744:0000;2745:100;2575:0000;2874:0\
    000;2744:0;2745:01;2575:0;2313:0;2314:01;2120:0;2457:0;2874:0;3123:0000;3124:100;2978:0000\
    \x3b3239:0000;3123:0;3124:01;2978:0;3239:0;3311:0;3380:1;3508:1;3414:0000;3380:1000;3508:1\
    000;3414:0;3583:;3584:;3585:;3586:;3587:;3588:;3589:;3590:;3591:;3592:;3593:;3589:000;3590\
    :000;3591:000;3585:000;3586:000;3587:000;3588:000;3592:000;3593:000;3594:;3595:;3596:;3597\
    :;3594:000;3595:000;3596:000;3597:000;3598:;3599:;3509:00;3381:00;3415:100;3509:101;3381:1\
    01;3415:01;3584:00;3600:;3601:;3602:;3603:;3604:;3605:;3606:;3607:;3608:;3609:;3605:000;36\
    06:000;3607:000;3601:000;3602:000;3603:000;3604:000;3608:000;3609:000;3610:;3611:;3612:;36\
    13:;3610:000;3611:000;3612:000;3613:000;3614:;3615:;3616:;3617:;3618:;3616:000;3617:000;36\
    18:000;3619:;3620:;3621:;3622:;3623:;3624:;3625:;3626:;3627:;3628:;3629:;3630:;3631:;3626:\
    000;3627:000;3628:000;3622:000;3623:000;3624:000;3625:000;3629:000;3630:000;3631:000;3632:\
    \x3b3633:;3634:;3635:;3632:000;3633:000;3634:000;3635:000;3636:;3637:;3638:"
/-- The recorded number of reversed routes for row 122. -/
def RouteRow122Reversals : ℕ := 2575866019682651609772778420436992

/-- The route validity condition for a column of row 122. -/
abbrev RouteRow122Check (j : Fin 180) : Prop :=
  let route := (RouteRow122[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow122Reversals j.val == 1)
    (122, 122 + j.val) = true

theorem RouteRow122OK : ∀ j : Fin 180, RouteRow122Check j :=
  Scan326337.checkRow (w := 180) RouteRow122 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow122Reversals j == 1)
    (122, 122 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 124. -/
def RouteRow124 : Array (Route 2) := doubleRoutes% "3639:;3640:;3641:;3642:;3643:;3644:;3645:;\
    3646:;3647:;3648:;3649:;3650:;3651:;3652:;3653:;3654:;3655:;3656:;3657:;3658:;3659:;3660:;\
    3661:;3662:;3663:;3664:;3665:;3666:;1659:0000;1895:0000;1660:100;1896:100;1282:0000;1432:0\
    000;1671:0;1907:0;1672:01;1908:01;1290:0;1440:0;2011:0000;2316:0000;2317:100;2122:0000;245\
    9:0000;2747:0000;2748:100;2577:0000;2876:0000;2759:0;2760:01;2585:0;2328:0;2329:01;2130:0;\
    2467:0;2884:0;3126:0000;3127:100;2980:0000;3241:0000;3138:0;3139:01;2988:0;3249:0;3313:000\
    0;3382:1;3510:1;3417:0000;3394:1000;3522:1000;3429:0;3585:1;3602:0000;3667:;3668:;3669:;36\
    70:;3671:;3672:;3673:;3674:;3675:;3676:;3677:;3678:;3679:;3680:;3681:;3682:;3683:;3684:;36\
    85:;3686:;3687:;3688:;3689:;3690:;3691:;3692:;3693:;3694:;3512:00;3384:00;3418:100;3524:10\
    1;3396:101;3430:01;3587:00;3603:100;3695:;3669:00;3696:;3697:;3698:;3699:;3700:;3701:;3702\
    :;3703:;3704:;3705:;3706:;3681:101;3707:;3708:;3709:;3710:;3711:;3712:;3713:;3714:;3715:;3\
    716:;3717:;3718:;3719:;3720:;3721:;3722:;3723:;3724:;3725:;3726:;3727:;3728:;3729:;3730:;3\
    731:;3732:;3733:;3734:;3735:;3736:;3737:;3738:;3739:;3740:;3741:;3742:;3743:;3744:;3745:;3\
    746:;3747:;3748:;3749:;3750:;3751:;3752:;3753:;3754:;3755:;3756:;3757:;3758:;3759:;3760:"
/-- The recorded number of reversed routes for row 124. -/
def RouteRow124Reversals : ℕ := 10637713118320846080500179845989269504

/-- The route validity condition for a column of row 124. -/
abbrev RouteRow124Check (j : Fin 178) : Prop :=
  let route := (RouteRow124[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow124Reversals j.val == 1)
    (124, 124 + j.val) = true

theorem RouteRow124OK : ∀ j : Fin 178, RouteRow124Check j :=
  Scan326337.checkRow (w := 178) RouteRow124 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow124Reversals j == 1)
    (124, 124 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 126. -/
def RouteRow126 : Array (Route 2) := doubleRoutes% "3761:;3762:;3763:;3763:001;3764:;3765:;376\
    5:001;3766:;3766:001;3767:;3653:000;3653:10;3768:;3769:;3770:;3770:001;3771:;3771:001;3772\
    :;3773:;3774:;3774:001;3775:;3776:;3777:;3777:001;1658:0000;1894:0000;1658:100;1894:100;12\
    81:100;1431:100;1670:0;1906:0;1670:01;1906:01;1289:0;1439:0;2010:100;2315:0000;2315:100;21\
    21:100;2458:100;2746:0000;2746:100;2576:100;2875:100;2758:0;2758:01;2584:0;2327:0;2327:01;\
    2129:0;2466:0;2883:0;3125:0000;3125:100;2979:100;3240:100;3137:0;3137:01;2987:0;3248:0;331\
    2:100;3383:1;3511:1;3416:0000;3395:1000;3523:1000;3428:0;3586:1;3601:0000;3668:1;3778:;369\
    5:0000;3779:;3780:;3781:;3782:;3783:;3784:;3785:;3786:;3787:;3680:1000;3788:;3706:0;3789:;\
    3790:;3791:;3792:;3793:;3794:;3795:;3796:;3797:;3798:;3799:;3800:;3801:;3511:00;3383:00;34\
    16:100;3523:101;3395:101;3428:01;3586:00;3601:100;3778:00;3668:00;3695:100;3779:001;3781:0\
    01;3780:001;3782:001;3783:001;3784:001;3786:001;3785:001;3787:001;3788:001;3680:101;3706:0\
    1;3789:001;3790:001;3791:001;3793:001;3792:001;3794:001;3795:001;3797:001;3796:001;3798:00\
    1;3799:001;3800:001;3801:001;3802:;3802:001;3803:;3804:;3804:001;3805:;3806:;3806:001;3807\
    :;3808:;3808:001;3809:;3810:;3811:;3811:001;3812:;3813:;3813:001;3814:;3815:;3815:001;3816\
    :;3817:;3817:001;3818:;3819:;3820:;3820:001;3821:;3822:;3822:001;3823:;3824:;3825:;3825:00\
    1;3826:;3827:;3828:;3828:001;3829:"
/-- The recorded number of reversed routes for row 126. -/
def RouteRow126Reversals : ℕ := 7977962855584904822775773664924142592

/-- The route validity condition for a column of row 126. -/
abbrev RouteRow126Check (j : Fin 176) : Prop :=
  let route := (RouteRow126[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow126Reversals j.val == 1)
    (126, 126 + j.val) = true

theorem RouteRow126OK : ∀ j : Fin 176, RouteRow126Check j :=
  Scan326337.checkRow (w := 176) RouteRow126 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow126Reversals j == 1)
    (126, 126 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 127. -/
def RouteRow127 : Array (Route 2) := doubleRoutes% "3830:;3831:;3831:001;3832:;3833:;3833:001;3834\
    :;3834:001;3835:;3654:000;3654:10;3769:10;3836:;3837:;3837:001;3838:;3838:001;3839:;3840:;3841\
    :;3841:001;3842:;3843:;3844:;3844:001;1661:0000;1897:0000;1661:100;1897:100;1283:100;1433:100;\
    1673:0;1909:0;1673:01;1909:01;1291:0;1441:0;2012:100;2318:0000;2318:100;2123:100;2460:100;2749\
    :0000;2749:100;2578:100;2877:100;2761:0;2761:01;2586:0;2330:0;2330:01;2131:0;2468:0;2885:0;312\
    8:0000;3128:100;2981:100;3242:100;3140:0;3140:01;2989:0;3250:0;3314:100;3385:1;3513:1;3419:000\
    0;3397:1000;3525:1000;3431:0;3588:1;3604:0000;3670:1;3779:1;3697:0000;3845:;3846:;3847:;3848:;\
    3849:;3850:;3851:;3852:;3853:;3682:1000;3789:1000;3708:0;3854:;3855:;3856:;3857:;3858:;3859:;3\
    860:;3861:;3862:;3863:;3864:;3865:;3866:;3513:00;3385:00;3419:100;3525:101;3397:101;3431:01;35\
    88:00;3604:100;3779:00;3670:00;3697:100;3845:00;3847:001;3846:001;3848:001;3849:001;3850:001;3\
    852:001;3851:001;3853:001;3789:101;3682:101;3708:01;3854:001;3855:001;3856:001;3858:001;3857:0\
    01;3859:001;3860:001;3862:001;3861:001;3863:001;3864:001;3865:001;3866:001;3867:;3867:001;3868\
    :;3869:;3869:001;3870:;3871:;3871:001;3872:;3873:;3873:001;3874:;3875:;3876:;3876:001;3877:;38\
    78:;3878:001;3879:;3880:;3880:001;3881:;3882:;3882:001;3883:;3884:;3885:;3885:001;3886:;3887:;\
    3887:001;3888:;3889:;3890:;3890:001;3891:;3892:;3893:;3893:001;3894:"
/-- The recorded number of reversed routes for row 127. -/
def RouteRow127Reversals : ℕ := 4654893499918891590227239923125063168

/-- The route validity condition for a column of row 127. -/
abbrev RouteRow127Check (j : Fin 175) : Prop :=
  let route := (RouteRow127[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow127Reversals j.val == 1)
    (127, 127 + j.val) = true

theorem RouteRow127OK : ∀ j : Fin 175, RouteRow127Check j :=
  Scan326337.checkRow (w := 175) RouteRow127 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow127Reversals j == 1)
    (127, 127 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 128. -/
def RouteRow128 : Array (Route 2) := doubleRoutes% "3895:;3896:;3897:;3898:;3899:;3900:;3901:;\
    3902:;3648:000;3649:10;3766:000;3834:000;3903:;3904:;3905:;3906:;3907:;3908:;3909:;3910:;3\
    911:;3912:;3913:;3914:;1663:0000;1899:0000;1664:100;1900:100;1285:0000;1435:0000;1668:0;19\
    04:0;1669:01;1905:01;1288:0;1438:0;2014:0000;2320:0000;2321:100;2125:0000;2462:0000;2751:0\
    000;2752:100;2580:0000;2879:0000;2756:0;2757:01;2583:0;2325:0;2326:01;2128:0;2465:0;2882:0\
    \x3b3130:0000;3131:100;2983:0000;3244:0000;3135:0;3136:01;2986:0;3247:0;3316:0000;3386:1;3\
    514:1;3421:0000;3391:1000;3519:1000;3426:0;3589:1;3606:0000;3671:1;3780:1;3699:0000;3846:1\
    \x3b3915:;3916:;3917:;3918:;3919:;3920:;3921:;3922:;3676:1000;3785:1000;3704:0;3851:1000;3\
    923:;3924:;3925:;3926:;3927:;3928:;3929:;3930:;3931:;3932:;3933:;3934:;3516:00;3388:00;342\
    2:100;3521:101;3393:101;3427:01;3591:00;3607:100;3782:00;3673:00;3700:100;3848:00;3935:;39\
    17:00;3936:;3937:;3938:;3939:;3922:101;3940:;3787:101;3678:101;3705:01;3853:101;3941:;3942\
    :;3943:;3944:;3945:;3946:;3947:;3948:;3949:;3950:;3951:;3952:;3953:;3954:;3955:;3956:;3957\
    :;3958:;3959:;3960:;3961:;3962:;3963:;3964:;3965:;3966:;3967:;3968:;3969:;3970:;3971:;3972\
    :;3973:;3974:;3975:;3976:;3977:;3978:;3979:;3980:;3981:;3982:;3983:;3984:;3985:;3986:;3987\
    :;3988:;3989:;3990:;3991:;3992:"
/-- The recorded number of reversed routes for row 128. -/
def RouteRow128Reversals : ℕ := 5071575639733797267752621144436379392

/-- The route validity condition for a column of row 128. -/
abbrev RouteRow128Check (j : Fin 174) : Prop :=
  let route := (RouteRow128[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow128Reversals j.val == 1)
    (128, 128 + j.val) = true

theorem RouteRow128OK : ∀ j : Fin 174, RouteRow128Check j :=
  Scan326337.checkRow (w := 174) RouteRow128 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow128Reversals j == 1)
    (128, 128 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 130. -/
def RouteRow130 : Array (Route 2) := doubleRoutes% "3993:;3994:;3994:001;3902:000;3902:10;3995\
    :;3650:000;3650:10;3767:10;3835:10;3996:;3996:001;3997:;3997:001;3998:;3999:;4000:;4000:00\
    1;4001:;4002:;4003:;4003:001;1662:0000;1898:0000;1662:100;1898:100;1284:100;1434:100;1667:\
    0;1903:0;1667:01;1903:01;1287:0;1437:0;2013:100;2319:0000;2319:100;2124:100;2461:100;2750:\
    0000;2750:100;2579:100;2878:100;2755:0;2755:01;2582:0;2324:0;2324:01;2127:0;2464:0;2881:0;\
    3129:0000;3129:100;2982:100;3243:100;3134:0;3134:01;2985:0;3246:0;3315:100;3387:1;3515:1;3\
    420:0000;3392:1000;3520:1000;3425:0;3590:1;3605:0000;3672:1;3781:1;3698:0000;3847:1;3916:1\
    \x3b4004:;3935:0000;4005:;4006:;3921:1000;4007:;3939:0;3677:1000;3786:1000;3703:0;3852:100\
    0;4008:;4009:;4010:;4011:;4012:;4013:;4014:;4015:;4016:;4017:;4018:;4019:;3515:00;3387:00;\
    3420:100;3520:101;3392:101;3425:01;3590:00;3605:100;3781:00;3672:00;3698:100;3847:00;4004:\
    00;3916:00;3935:100;4005:001;4006:001;4007:001;3921:101;3939:01;3786:101;3677:101;3703:01;\
    3852:101;4008:001;4009:001;4011:001;4010:001;4012:001;4013:001;4015:001;4014:001;4016:001;\
    4017:001;4018:001;4019:001;4020:;4020:001;4021:;4022:;4022:001;4023:;4024:;4024:001;4025:;\
    4026:;4026:001;4027:;4028:;4029:;4029:001;4030:;4031:;4031:001;4032:;4033:;4033:001;4034:;\
    4035:;4035:001;4036:;4037:;4038:;4038:001;4039:;4040:;4040:001;4041:;4042:;4043:;4043:001;\
    4044:;4045:;4046:;4046:001;4047:"
/-- The recorded number of reversed routes for row 130. -/
def RouteRow130Reversals : ℕ := 1311054877570799262069988528305996760

/-- The route validity condition for a column of row 130. -/
abbrev RouteRow130Check (j : Fin 172) : Prop :=
  let route := (RouteRow130[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow130Reversals j.val == 1)
    (130, 130 + j.val) = true

theorem RouteRow130OK : ∀ j : Fin 172, RouteRow130Check j :=
  Scan326337.checkRow (w := 172) RouteRow130 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow130Reversals j == 1)
    (130, 130 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 131. -/
def RouteRow131 : Array (Route 2) := doubleRoutes% "4048:;4049:;3903:000;3904:10;3996:000;3655\
    :000;3656:10;3770:000;3837:000;4050:;4051:;4052:;4053:;4054:;4055:;4056:;4057:;4058:;4059:\
    \x3b4060:;4061:;1665:0000;1901:0000;1666:100;1902:100;1286:0000;1436:0000;1674:0;1910:0;16\
    75:01;1911:01;1292:0;1442:0;2015:0000;2322:0000;2323:100;2126:0000;2463:0000;2753:0000;275\
    4:100;2581:0000;2880:0000;2762:0;2763:01;2587:0;2331:0;2332:01;2132:0;2469:0;2886:0;3132:0\
    000;3133:100;2984:0000;3245:0000;3141:0;3142:01;2990:0;3251:0;3317:0000;3389:1;3517:1;3423\
    :0000;3398:1000;3526:1000;3432:0;3592:1;3608:0000;3674:1;3783:1;3701:0000;3849:1;3918:1;40\
    05:1;3937:0000;4062:;4063:;3923:1000;4008:1000;3941:0;3683:1000;3790:1000;3709:0;3855:1000\
    \x3b4064:;4065:;4066:;4067:;4068:;4069:;4070:;4071:;4072:;4073:;4074:;4075:;3518:00;3390:0\
    0;3424:100;3527:101;3399:101;3433:01;3593:00;3609:100;3784:00;3675:00;3702:100;3850:00;400\
    6:00;3919:00;3938:100;4063:00;4076:;4009:101;3924:101;3942:01;3791:101;3684:101;3710:01;38\
    56:101;4065:101;4077:;4078:;4079:;4080:;4081:;4082:;4083:;4084:;4085:;4086:;4087:;4088:;40\
    89:;4090:;4091:;4092:;4093:;4094:;4095:;4096:;4097:;4098:;4099:;4100:;4101:;4102:;4103:;41\
    04:;4105:;4106:;4107:;4108:;4109:;4110:;4111:;4112:;4113:;4114:;4115:;4116:;4117:;4118:;41\
    19:;4120:;4121:;4122:;4123:;4124:;4125:;4126:;4127:"
/-- The recorded number of reversed routes for row 131. -/
def RouteRow131Reversals : ℕ := 1326631807751181940116495612996747772

/-- The route validity condition for a column of row 131. -/
abbrev RouteRow131Check (j : Fin 171) : Prop :=
  let route := (RouteRow131[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow131Reversals j.val == 1)
    (131, 131 + j.val) = true

theorem RouteRow131OK : ∀ j : Fin 171, RouteRow131Check j :=
  Scan326337.checkRow (w := 171) RouteRow131 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow131Reversals j == 1)
    (131, 131 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 142. -/
def RouteRow142 : Array (Route 2) := doubleRoutes% "4128:;4129:;4130:;4131:;4132:;4133:;4134:;\
    4135:;4136:;4137:;1677:0000;1913:0000;1678:100;1914:100;1294:0000;1444:0000;1681:0;1917:0;\
    1682:01;1918:01;1297:0;1447:0;2017:0000;2334:0000;2335:100;2134:0000;2471:0000;2765:0000;2\
    766:100;2589:0000;2888:0000;2769:0;2770:01;2592:0;2338:0;2339:01;2137:0;2474:0;2891:0;3144\
    :0000;3145:100;2992:0000;3253:0000;3148:0;3149:01;2995:0;3256:0;3319:0000;3400:1;3528:1;34\
    35:0000;3404:1000;3532:1000;3439:0;3594:1;3611:0000;3685:1;3792:1;3712:0000;3857:1;3925:1;\
    4010:1;3944:0000;4066:1;4079:0000;3929:1000;4014:1000;3948:0;3689:1000;3796:1000;3716:0;38\
    61:1000;4070:1000;4083:0;4138:;4139:;4140:;4141:;4142:;4143:;4144:;4145:;4146:;4147:;3530:\
    00;3402:00;3436:100;3534:101;3406:101;3440:01;3596:00;3612:100;3794:00;3687:00;3713:100;38\
    59:00;4012:00;3927:00;3945:100;4068:00;4080:100;4016:101;3931:101;3949:01;3798:101;3691:10\
    1;3717:01;3863:101;4072:101;4084:01;4148:;4140:00;4149:;4150:;4151:;4144:101;4152:;4153:;4\
    154:;4155:;4156:;4157:;4158:;4159:;4160:;4161:;4162:;4163:;4164:;4165:;4166:;4167:;4168:;4\
    169:;4170:;4171:;4172:;4173:;4174:;4175:;4176:;4177:;4178:;4179:;4180:;4181:;4182:;4183:;4\
    184:;4185:;4186:;4187:;4188:;4189:;4190:;4191:;4192:;4193:;4194:;4195:"
/-- The recorded number of reversed routes for row 142. -/
def RouteRow142Reversals : ℕ := 45432597492855818101739254666230784

/-- The route validity condition for a column of row 142. -/
abbrev RouteRow142Check (j : Fin 160) : Prop :=
  let route := (RouteRow142[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow142Reversals j.val == 1)
    (142, 142 + j.val) = true

theorem RouteRow142OK : ∀ j : Fin 160, RouteRow142Check j :=
  Scan326337.checkRow (w := 160) RouteRow142 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow142Reversals j == 1)
    (142, 142 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 144. -/
def RouteRow144 : Array (Route 2) := doubleRoutes% "4196:;4197:;4134:000;4134:10;4198:;4199:;4\
    200:;4200:001;1676:0000;1912:0000;1676:100;1912:100;1293:100;1443:100;1680:0;1916:0;1680:0\
    1;1916:01;1296:0;1446:0;2016:100;2333:0000;2333:100;2133:100;2470:100;2764:0000;2764:100;2\
    588:100;2887:100;2768:0;2768:01;2591:0;2337:0;2337:01;2136:0;2473:0;2890:0;3143:0000;3143:\
    100;2991:100;3252:100;3147:0;3147:01;2994:0;3255:0;3318:100;3401:1;3529:1;3434:0000;3405:1\
    000;3533:1000;3438:0;3595:1;3610:0000;3686:1;3793:1;3711:0000;3858:1;3926:1;4011:1;3943:00\
    00;4067:1;4078:0000;3930:1000;4015:1000;3947:0;3690:1000;3797:1000;3715:0;3862:1000;4071:1\
    000;4082:0;4139:1;4201:;4148:0000;4202:;4143:1000;4203:;4151:0;4204:;4205:;4206:;3529:00;3\
    401:00;3434:100;3533:101;3405:101;3438:01;3595:00;3610:100;3793:00;3686:00;3711:100;3858:0\
    0;4011:00;3926:00;3943:100;4067:00;4078:100;4015:101;3930:101;3947:01;3797:101;3690:101;37\
    15:01;3862:101;4071:101;4082:01;4201:00;4139:00;4148:100;4202:001;4203:001;4143:101;4151:0\
    1;4204:001;4205:001;4206:001;4207:;4207:001;4208:;4209:;4209:001;4210:;4211:;4211:001;4212\
    :;4213:;4213:001;4214:;4215:;4216:;4216:001;4217:;4218:;4218:001;4219:;4220:;4220:001;4221\
    :;4222:;4222:001;4223:;4224:;4225:;4225:001;4226:;4227:;4227:001;4228:;4229:;4230:;4230:00\
    1;4231:;4232:;4233:;4233:001;4234:"
/-- The recorded number of reversed routes for row 144. -/
def RouteRow144Reversals : ℕ := 33749929576046799824516498929483532

/-- The route validity condition for a column of row 144. -/
abbrev RouteRow144Check (j : Fin 158) : Prop :=
  let route := (RouteRow144[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow144Reversals j.val == 1)
    (144, 144 + j.val) = true

theorem RouteRow144OK : ∀ j : Fin 158, RouteRow144Check j :=
  Scan326337.checkRow (w := 158) RouteRow144 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow144Reversals j == 1)
    (144, 144 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "4235:;4135:000;4135:10;4199:10;4236:;4237:\
    \x3b4237:001;1679:0000;1915:0000;1679:100;1915:100;1295:100;1445:100;1683:0;1919:0;1683:01\
    \x3b1919:01;1298:0;1448:0;2018:100;2336:0000;2336:100;2135:100;2472:100;2767:0000;2767:100\
    \x3b2590:100;2889:100;2771:0;2771:01;2593:0;2340:0;2340:01;2138:0;2475:0;2892:0;3146:0000;\
    3146:100;2993:100;3254:100;3150:0;3150:01;2996:0;3257:0;3320:100;3403:1;3531:1;3437:0000;3\
    407:1000;3535:1000;3441:0;3597:1;3613:0000;3688:1;3795:1;3714:0000;3860:1;3928:1;4013:1;39\
    46:0000;4069:1;4081:0000;3932:1000;4017:1000;3950:0;3692:1000;3799:1000;3718:0;3864:1000;4\
    073:1000;4085:0;4141:1;4202:1;4150:0000;4238:;4145:1000;4204:1000;4153:0;4239:;4240:;4241:\
    \x3b3531:00;3403:00;3437:100;3535:101;3407:101;3441:01;3597:00;3613:100;3795:00;3688:00;37\
    14:100;3860:00;4013:00;3928:00;3946:100;4069:00;4081:100;4017:101;3932:101;3950:01;3799:10\
    1;3692:101;3718:01;3864:101;4073:101;4085:01;4202:00;4141:00;4150:100;4238:00;4204:101;414\
    5:101;4153:01;4239:001;4240:001;4241:001;4242:;4242:001;4243:;4244:;4244:001;4245:;4246:;4\
    246:001;4247:;4248:;4248:001;4249:;4250:;4251:;4251:001;4252:;4253:;4253:001;4254:;4255:;4\
    255:001;4256:;4257:;4257:001;4258:;4259:;4260:;4260:001;4261:;4262:;4262:001;4263:;4264:;4\
    265:;4265:001;4266:;4267:;4268:;4268:001;4269:"
/-- The recorded number of reversed routes for row 145. -/
def RouteRow145Reversals : ℕ := 20769187432004800863864905680289678

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 157) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (145, 145 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 157, RouteRow145Check j :=
  Scan326337.checkRow (w := 157) RouteRow145 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow145Reversals j == 1)
    (145, 145 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 150. -/
def RouteRow150 : Array (Route 2) := doubleRoutes% "4270:;4271:;1684:0000;1920:0000;1685:100;1\
    921:100;1299:0000;1449:0000;1684:0;1920:0;1685:01;1921:01;1299:0;1449:0;2019:0;2341:0000;2\
    342:100;2139:0000;2476:0000;2772:0000;2773:100;2594:0000;2893:0000;2772:0;2773:01;2594:0;2\
    341:0;2342:01;2139:0;2476:0;2893:0;3151:0000;3152:100;2997:0000;3258:0000;3151:0;3152:01;2\
    997:0;3258:0;3321:0;3408:1;3536:1;3442:0000;3408:1000;3536:1000;3442:0;3598:1;3614:0;3693:\
    1;3800:1;3719:0000;3865:1;3933:1;4018:1;3951:0000;4074:1;4086:0000;3933:1000;4018:1000;395\
    1:0;3693:1000;3800:1000;3719:0;3865:1000;4074:1000;4086:0;4146:1;4205:1;4154:0000;4240:1;4\
    146:1000;4205:1000;4154:0;4240:1000;4272:;4273:;3537:00;3409:00;3443:100;3537:101;3409:101\
    \x3b3443:01;3599:00;3615:01;3801:00;3694:00;3720:100;3866:00;4019:00;3934:00;3952:100;4075\
    :00;4087:100;4019:101;3934:101;3952:01;3801:101;3694:101;3720:01;3866:101;4075:101;4087:01\
    \x3b4206:00;4147:00;4155:100;4241:00;4206:101;4147:101;4155:01;4241:101;4273:00;4274:;4275\
    :;4276:;4277:;4275:000;4276:000;4277:000;4278:;4279:;4280:;4281:;4282:;4283:;4284:;4285:;4\
    286:;4287:;4288:;4289:;4290:;4285:000;4286:000;4287:000;4281:000;4282:000;4283:000;4284:00\
    0;4288:000;4289:000;4290:000;4291:;4292:;4293:;4294:;4291:000;4292:000;4293:000;4294:000;4\
    295:;4296:;4297:"
/-- The recorded number of reversed routes for row 150. -/
def RouteRow150Reversals : ℕ := 2596148429210745416470812422045692

/-- The route validity condition for a column of row 150. -/
abbrev RouteRow150Check (j : Fin 152) : Prop :=
  let route := (RouteRow150[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow150Reversals j.val == 1)
    (150, 150 + j.val) = true

theorem RouteRow150OK : ∀ j : Fin 152, RouteRow150Check j :=
  Scan326337.checkRow (w := 152) RouteRow150 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow150Reversals j == 1)
    (150, 150 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 262. -/
def RouteRow262 : Array (Route 2) := doubleRoutes% "4298:;4299:;4299:1;4300:;4301:;4301:0;4302:;43\
    03:;4303:1;4304:;4305:;4305:1;4306:;4307:;4308:;4308:1;4309:;4310:;4310:1;4311:;4312:;4312:1;4\
    313:;4314:;4314:1;4315:;4316:;4317:;4317:1;4318:;4319:;4319:1;4320:;4321:;4322:;4322:1;4323:;4\
    324:;4325:;4325:1"
/-- The recorded number of reversed routes for row 262. -/
def RouteRow262Reversals : ℕ := 32

/-- The route validity condition for a column of row 262. -/
abbrev RouteRow262Check (j : Fin 40) : Prop :=
  let route := (RouteRow262[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow262Reversals j.val == 1)
    (262, 262 + j.val) = true

theorem RouteRow262OK : ∀ j : Fin 40, RouteRow262Check j :=
  Scan326337.checkRow (w := 40) RouteRow262 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow262Reversals j == 1)
    (262, 262 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 268. -/
def RouteRow268 : Array (Route 2) := doubleRoutes% "4326:;4327:;4327:0;4328:;4329:;4329:1;4330:;43\
    31:;4332:;4332:1;4333:;4334:;4334:1;4331:000;4332:000;4332:1000;4328:000;4329:000;4329:1000;43\
    30:000;4333:000;4334:000;4334:1000;4335:;4336:;4336:1;4337:;4335:000;4336:000;4336:1000;4337:0\
    00;4338:;4339:;4339:1"
/-- The recorded number of reversed routes for row 268. -/
def RouteRow268Reversals : ℕ := 4

/-- The route validity condition for a column of row 268. -/
abbrev RouteRow268Check (j : Fin 34) : Prop :=
  let route := (RouteRow268[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow268Reversals j.val == 1)
    (268, 268 + j.val) = true

theorem RouteRow268OK : ∀ j : Fin 34, RouteRow268Check j :=
  Scan326337.checkRow (w := 34) RouteRow268 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow268Reversals j == 1)
    (268, 268 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 271. -/
def RouteRow271 : Array (Route 2) := doubleRoutes% "4340:;4341:;4341:1;4342:;4343:;4344:;4344:1;43\
    45:;4346:;4346:1;4347:;4348:;4348:1;4349:;4350:;4350:0;4351:;4352:;4353:;4353:1;4354:;4355:;43\
    55:1;4356:;4357:;4358:;4358:1;4359:;4360:;4361:;4361:1"
/-- The recorded number of reversed routes for row 271. -/
def RouteRow271Reversals : ℕ := 32768

/-- The route validity condition for a column of row 271. -/
abbrev RouteRow271Check (j : Fin 31) : Prop :=
  let route := (RouteRow271[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow271Reversals j.val == 1)
    (271, 271 + j.val) = true

theorem RouteRow271OK : ∀ j : Fin 31, RouteRow271Check j :=
  Scan326337.checkRow (w := 31) RouteRow271 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow271Reversals j == 1)
    (271, 271 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 274. -/
def RouteRow274 : Array (Route 2) := doubleRoutes% "4362:;4363:;4363:00;4363:100;4364:;4364:00;436\
    4:100;4365:;4365:00;4365:100;4351:000;4351:10;4351:0;4366:;4367:;4367:00;4367:100;4368:;4368:0\
    0;4368:100;4369:;4370:;4370:00;4370:100;4371:;4372:;4372:00;4372:100"
/-- The recorded number of reversed routes for row 274. -/
def RouteRow274Reversals : ℕ := 7168

/-- The route validity condition for a column of row 274. -/
abbrev RouteRow274Check (j : Fin 28) : Prop :=
  let route := (RouteRow274[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow274Reversals j.val == 1)
    (274, 274 + j.val) = true

theorem RouteRow274OK : ∀ j : Fin 28, RouteRow274Check j :=
  Scan326337.checkRow (w := 28) RouteRow274 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow274Reversals j == 1)
    (274, 274 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 275. -/
def RouteRow275 : Array (Route 2) := doubleRoutes% "4373:;4374:;4374:1;4375:;4376:;4376:1;4377:;43\
    78:;4378:0;4347:000;4348:10;4348:0;4365:000;4379:;4380:;4380:1;4381:;4382:;4382:1;4383:;4384:;\
    4385:;4385:1;4386:;4387:;4388:;4388:1"
/-- The recorded number of reversed routes for row 275. -/
def RouteRow275Reversals : ℕ := 7936

/-- The route validity condition for a column of row 275. -/
abbrev RouteRow275Check (j : Fin 27) : Prop :=
  let route := (RouteRow275[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow275Reversals j.val == 1)
    (275, 275 + j.val) = true

theorem RouteRow275OK : ∀ j : Fin 27, RouteRow275Check j :=
  Scan326337.checkRow (w := 27) RouteRow275 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow275Reversals j == 1)
    (275, 275 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 278. -/
def RouteRow278 : Array (Route 2) := doubleRoutes% "4389:;4390:;4390:1;4379:000;4380:10;4380:0;435\
    2:000;4353:10;4353:0;4367:000;4391:;4392:;4392:0;4393:;4394:;4394:1;4395:;4396:;4397:;4397:1;4\
    398:;4399:;4400:;4400:1"
/-- The recorded number of reversed routes for row 278. -/
def RouteRow278Reversals : ℕ := 5112

/-- The route validity condition for a column of row 278. -/
abbrev RouteRow278Check (j : Fin 24) : Prop :=
  let route := (RouteRow278[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow278Reversals j.val == 1)
    (278, 278 + j.val) = true

theorem RouteRow278OK : ∀ j : Fin 24, RouteRow278Check j :=
  Scan326337.checkRow (w := 24) RouteRow278 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow278Reversals j == 1)
    (278, 278 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 291. -/
def RouteRow291 : Array (Route 2) := doubleRoutes% "4401:;4402:;4402:1;4403:;4404:;4405:;4405:0;44\
    06:;4407:;4408:;4408:1"
/-- The recorded number of reversed routes for row 291. -/
def RouteRow291Reversals : ℕ := 64

/-- The route validity condition for a column of row 291. -/
abbrev RouteRow291Check (j : Fin 11) : Prop :=
  let route := (RouteRow291[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow291Reversals j.val == 1)
    (291, 291 + j.val) = true

theorem RouteRow291OK : ∀ j : Fin 11, RouteRow291Check j :=
  Scan326337.checkRow (w := 11) RouteRow291 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow291Reversals j == 1)
    (291, 291 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 294. -/
def RouteRow294 : Array (Route 2) := doubleRoutes% "4409:;4406:000;4406:10;4406:0;4410:;4411:;4411\
    :00;4411:100"
/-- The recorded number of reversed routes for row 294. -/
def RouteRow294Reversals : ℕ := 14

/-- The route validity condition for a column of row 294. -/
abbrev RouteRow294Check (j : Fin 8) : Prop :=
  let route := (RouteRow294[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow294Reversals j.val == 1)
    (294, 294 + j.val) = true

theorem RouteRow294OK : ∀ j : Fin 8, RouteRow294Check j :=
  Scan326337.checkRow (w := 8) RouteRow294 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow294Reversals j == 1)
    (294, 294 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333


open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

/-- The flag-action routes for row index 299. -/
def RouteRow299 : Array (Route 2) := doubleRoutes% "4412:;4413:;4413:0"
/-- The recorded number of reversed routes for row 299. -/
def RouteRow299Reversals : ℕ := 4

/-- The route validity condition for a column of row 299. -/
abbrev RouteRow299Check (j : Fin 3) : Prop :=
  let route := (RouteRow299[j.val]?).getD default
  numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow299Reversals j.val == 1)
    (299, 299 + j.val) = true

theorem RouteRow299OK : ∀ j : Fin 3, RouteRow299Check j :=
  Scan326337.checkRow (w := 3) RouteRow299 (fun j route =>
    numericPackedEitherRouteOK 302 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow299Reversals j == 1)
    (299, 299 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block333
end
end
end

/- EN.Certificate.ReplayFlagActions.Block333.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block333



open EN.Certificate.ReplayGluingRows.Block333 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 302) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 302) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 302 := @Nat.sub_lt_sub_right j.val 302 0 h j.isLt
  let k : Fin 302 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow000[j.val - 0]?.getD default)
    (packedImage 1 RouteRow000Reversals (j.val - 0) == 1)
    (blockIndex 0, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 0 (by decide)] using hk)
theorem RouteRow006Valid (j : Fin 302) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 6, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 296 := @Nat.sub_lt_sub_right j.val 302 6 h j.isLt
  let k : Fin 296 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow006[j.val - 6]?.getD default)
    (packedImage 1 RouteRow006Reversals (j.val - 6) == 1)
    (blockIndex 6, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 6 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 302) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 295 := @Nat.sub_lt_sub_right j.val 302 7 h j.isLt
  let k : Fin 295 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow007[j.val - 7]?.getD default)
    (packedImage 1 RouteRow007Reversals (j.val - 7) == 1)
    (blockIndex 7, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 7 (by decide)] using hk)
theorem RouteRow012Valid (j : Fin 302) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 12, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 290 := @Nat.sub_lt_sub_right j.val 302 12 h j.isLt
  let k : Fin 290 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow012[j.val - 12]?.getD default)
    (packedImage 1 RouteRow012Reversals (j.val - 12) == 1)
    (blockIndex 12, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 12 (by decide)] using hk)
theorem RouteRow013Valid (j : Fin 302) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 13, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 289 := @Nat.sub_lt_sub_right j.val 302 13 h j.isLt
  let k : Fin 289 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow013[j.val - 13]?.getD default)
    (packedImage 1 RouteRow013Reversals (j.val - 13) == 1)
    (blockIndex 13, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 13 (by decide)] using hk)
theorem RouteRow014Valid (j : Fin 302) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 14, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 288 := @Nat.sub_lt_sub_right j.val 302 14 h j.isLt
  let k : Fin 288 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow014[j.val - 14]?.getD default)
    (packedImage 1 RouteRow014Reversals (j.val - 14) == 1)
    (blockIndex 14, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 14 (by decide)] using hk)
theorem RouteRow032Valid (j : Fin 302) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 32, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 270 := @Nat.sub_lt_sub_right j.val 302 32 h j.isLt
  let k : Fin 270 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow032[j.val - 32]?.getD default)
    (packedImage 1 RouteRow032Reversals (j.val - 32) == 1)
    (blockIndex 32, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 32 (by decide)] using hk)
theorem RouteRow035Valid (j : Fin 302) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 35, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 267 := @Nat.sub_lt_sub_right j.val 302 35 h j.isLt
  let k : Fin 267 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow035[j.val - 35]?.getD default)
    (packedImage 1 RouteRow035Reversals (j.val - 35) == 1)
    (blockIndex 35, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 35 (by decide)] using hk)
theorem RouteRow040Valid (j : Fin 302) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 40, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 262 := @Nat.sub_lt_sub_right j.val 302 40 h j.isLt
  let k : Fin 262 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow040[j.val - 40]?.getD default)
    (packedImage 1 RouteRow040Reversals (j.val - 40) == 1)
    (blockIndex 40, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 40 (by decide)] using hk)
theorem RouteRow041Valid (j : Fin 302) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 41, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 261 := @Nat.sub_lt_sub_right j.val 302 41 h j.isLt
  let k : Fin 261 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow041[j.val - 41]?.getD default)
    (packedImage 1 RouteRow041Reversals (j.val - 41) == 1)
    (blockIndex 41, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 41 (by decide)] using hk)
theorem RouteRow042Valid (j : Fin 302) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 42, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 260 := @Nat.sub_lt_sub_right j.val 302 42 h j.isLt
  let k : Fin 260 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow042[j.val - 42]?.getD default)
    (packedImage 1 RouteRow042Reversals (j.val - 42) == 1)
    (blockIndex 42, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 42 (by decide)] using hk)
theorem RouteRow043Valid (j : Fin 302) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 43, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 259 := @Nat.sub_lt_sub_right j.val 302 43 h j.isLt
  let k : Fin 259 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow043[j.val - 43]?.getD default)
    (packedImage 1 RouteRow043Reversals (j.val - 43) == 1)
    (blockIndex 43, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 43 (by decide)] using hk)
theorem RouteRow052Valid (j : Fin 302) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 52, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 250 := @Nat.sub_lt_sub_right j.val 302 52 h j.isLt
  let k : Fin 250 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow052[j.val - 52]?.getD default)
    (packedImage 1 RouteRow052Reversals (j.val - 52) == 1)
    (blockIndex 52, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 52 (by decide)] using hk)
theorem RouteRow053Valid (j : Fin 302) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 53, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 249 := @Nat.sub_lt_sub_right j.val 302 53 h j.isLt
  let k : Fin 249 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow053[j.val - 53]?.getD default)
    (packedImage 1 RouteRow053Reversals (j.val - 53) == 1)
    (blockIndex 53, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 53 (by decide)] using hk)
theorem RouteRow054Valid (j : Fin 302) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 54, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 248 := @Nat.sub_lt_sub_right j.val 302 54 h j.isLt
  let k : Fin 248 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow054[j.val - 54]?.getD default)
    (packedImage 1 RouteRow054Reversals (j.val - 54) == 1)
    (blockIndex 54, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 54 (by decide)] using hk)
theorem RouteRow056Valid (j : Fin 302) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 56, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 246 := @Nat.sub_lt_sub_right j.val 302 56 h j.isLt
  let k : Fin 246 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow056[j.val - 56]?.getD default)
    (packedImage 1 RouteRow056Reversals (j.val - 56) == 1)
    (blockIndex 56, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 56 (by decide)] using hk)
theorem RouteRow057Valid (j : Fin 302) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 57, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 245 := @Nat.sub_lt_sub_right j.val 302 57 h j.isLt
  let k : Fin 245 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow057[j.val - 57]?.getD default)
    (packedImage 1 RouteRow057Reversals (j.val - 57) == 1)
    (blockIndex 57, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 57 (by decide)] using hk)
theorem RouteRow058Valid (j : Fin 302) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 58, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 244 := @Nat.sub_lt_sub_right j.val 302 58 h j.isLt
  let k : Fin 244 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow058[j.val - 58]?.getD default)
    (packedImage 1 RouteRow058Reversals (j.val - 58) == 1)
    (blockIndex 58, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 58 (by decide)] using hk)
theorem RouteRow060Valid (j : Fin 302) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 242 := @Nat.sub_lt_sub_right j.val 302 60 h j.isLt
  let k : Fin 242 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow060[j.val - 60]?.getD default)
    (packedImage 1 RouteRow060Reversals (j.val - 60) == 1)
    (blockIndex 60, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 60 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 302) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 233 := @Nat.sub_lt_sub_right j.val 302 69 h j.isLt
  let k : Fin 233 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow069[j.val - 69]?.getD default)
    (packedImage 1 RouteRow069Reversals (j.val - 69) == 1)
    (blockIndex 69, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 69 (by decide)] using hk)
theorem RouteRow070Valid (j : Fin 302) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 70, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 232 := @Nat.sub_lt_sub_right j.val 302 70 h j.isLt
  let k : Fin 232 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow070[j.val - 70]?.getD default)
    (packedImage 1 RouteRow070Reversals (j.val - 70) == 1)
    (blockIndex 70, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 70 (by decide)] using hk)
theorem RouteRow072Valid (j : Fin 302) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 72, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 230 := @Nat.sub_lt_sub_right j.val 302 72 h j.isLt
  let k : Fin 230 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow072[j.val - 72]?.getD default)
    (packedImage 1 RouteRow072Reversals (j.val - 72) == 1)
    (blockIndex 72, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 72 (by decide)] using hk)
theorem RouteRow077Valid (j : Fin 302) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 77, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 225 := @Nat.sub_lt_sub_right j.val 302 77 h j.isLt
  let k : Fin 225 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow077[j.val - 77]?.getD default)
    (packedImage 1 RouteRow077Reversals (j.val - 77) == 1)
    (blockIndex 77, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 77 (by decide)] using hk)
theorem RouteRow116Valid (j : Fin 302) (h : 116 ≤ j.val) :
    let route := (RouteRow116[j.val - 116]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 116, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 116 < 186 := @Nat.sub_lt_sub_right j.val 302 116 h j.isLt
  let k : Fin 186 := ⟨j.val - 116, hj⟩
  have he : 116 + (j.val - 116) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow116OK k
  unfold RouteRow116Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow116[j.val - 116]?.getD default)
    (packedImage 1 RouteRow116Reversals (j.val - 116) == 1)
    (blockIndex 116, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 116 (by decide)] using hk)
theorem RouteRow118Valid (j : Fin 302) (h : 118 ≤ j.val) :
    let route := (RouteRow118[j.val - 118]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 118, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 118 < 184 := @Nat.sub_lt_sub_right j.val 302 118 h j.isLt
  let k : Fin 184 := ⟨j.val - 118, hj⟩
  have he : 118 + (j.val - 118) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow118OK k
  unfold RouteRow118Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow118[j.val - 118]?.getD default)
    (packedImage 1 RouteRow118Reversals (j.val - 118) == 1)
    (blockIndex 118, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 118 (by decide)] using hk)
theorem RouteRow122Valid (j : Fin 302) (h : 122 ≤ j.val) :
    let route := (RouteRow122[j.val - 122]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 122, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 122 < 180 := @Nat.sub_lt_sub_right j.val 302 122 h j.isLt
  let k : Fin 180 := ⟨j.val - 122, hj⟩
  have he : 122 + (j.val - 122) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow122OK k
  unfold RouteRow122Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow122[j.val - 122]?.getD default)
    (packedImage 1 RouteRow122Reversals (j.val - 122) == 1)
    (blockIndex 122, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 122 (by decide)] using hk)
theorem RouteRow124Valid (j : Fin 302) (h : 124 ≤ j.val) :
    let route := (RouteRow124[j.val - 124]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 124, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 124 < 178 := @Nat.sub_lt_sub_right j.val 302 124 h j.isLt
  let k : Fin 178 := ⟨j.val - 124, hj⟩
  have he : 124 + (j.val - 124) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow124OK k
  unfold RouteRow124Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow124[j.val - 124]?.getD default)
    (packedImage 1 RouteRow124Reversals (j.val - 124) == 1)
    (blockIndex 124, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 124 (by decide)] using hk)
theorem RouteRow126Valid (j : Fin 302) (h : 126 ≤ j.val) :
    let route := (RouteRow126[j.val - 126]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 126, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 126 < 176 := @Nat.sub_lt_sub_right j.val 302 126 h j.isLt
  let k : Fin 176 := ⟨j.val - 126, hj⟩
  have he : 126 + (j.val - 126) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow126OK k
  unfold RouteRow126Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow126[j.val - 126]?.getD default)
    (packedImage 1 RouteRow126Reversals (j.val - 126) == 1)
    (blockIndex 126, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 126 (by decide)] using hk)
theorem RouteRow127Valid (j : Fin 302) (h : 127 ≤ j.val) :
    let route := (RouteRow127[j.val - 127]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 127, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 127 < 175 := @Nat.sub_lt_sub_right j.val 302 127 h j.isLt
  let k : Fin 175 := ⟨j.val - 127, hj⟩
  have he : 127 + (j.val - 127) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow127OK k
  unfold RouteRow127Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow127[j.val - 127]?.getD default)
    (packedImage 1 RouteRow127Reversals (j.val - 127) == 1)
    (blockIndex 127, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 127 (by decide)] using hk)
theorem RouteRow128Valid (j : Fin 302) (h : 128 ≤ j.val) :
    let route := (RouteRow128[j.val - 128]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 128, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 128 < 174 := @Nat.sub_lt_sub_right j.val 302 128 h j.isLt
  let k : Fin 174 := ⟨j.val - 128, hj⟩
  have he : 128 + (j.val - 128) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow128OK k
  unfold RouteRow128Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow128[j.val - 128]?.getD default)
    (packedImage 1 RouteRow128Reversals (j.val - 128) == 1)
    (blockIndex 128, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 128 (by decide)] using hk)
theorem RouteRow130Valid (j : Fin 302) (h : 130 ≤ j.val) :
    let route := (RouteRow130[j.val - 130]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 130, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 130 < 172 := @Nat.sub_lt_sub_right j.val 302 130 h j.isLt
  let k : Fin 172 := ⟨j.val - 130, hj⟩
  have he : 130 + (j.val - 130) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow130OK k
  unfold RouteRow130Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow130[j.val - 130]?.getD default)
    (packedImage 1 RouteRow130Reversals (j.val - 130) == 1)
    (blockIndex 130, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 130 (by decide)] using hk)
theorem RouteRow131Valid (j : Fin 302) (h : 131 ≤ j.val) :
    let route := (RouteRow131[j.val - 131]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 131, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 131 < 171 := @Nat.sub_lt_sub_right j.val 302 131 h j.isLt
  let k : Fin 171 := ⟨j.val - 131, hj⟩
  have he : 131 + (j.val - 131) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow131OK k
  unfold RouteRow131Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow131[j.val - 131]?.getD default)
    (packedImage 1 RouteRow131Reversals (j.val - 131) == 1)
    (blockIndex 131, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 131 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 302) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 160 := @Nat.sub_lt_sub_right j.val 302 142 h j.isLt
  let k : Fin 160 := ⟨j.val - 142, hj⟩
  have he : 142 + (j.val - 142) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow142OK k
  unfold RouteRow142Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow142[j.val - 142]?.getD default)
    (packedImage 1 RouteRow142Reversals (j.val - 142) == 1)
    (blockIndex 142, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 142 (by decide)] using hk)
theorem RouteRow144Valid (j : Fin 302) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 158 := @Nat.sub_lt_sub_right j.val 302 144 h j.isLt
  let k : Fin 158 := ⟨j.val - 144, hj⟩
  have he : 144 + (j.val - 144) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow144OK k
  unfold RouteRow144Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow144[j.val - 144]?.getD default)
    (packedImage 1 RouteRow144Reversals (j.val - 144) == 1)
    (blockIndex 144, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 144 (by decide)] using hk)
theorem RouteRow145Valid (j : Fin 302) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 157 := @Nat.sub_lt_sub_right j.val 302 145 h j.isLt
  let k : Fin 157 := ⟨j.val - 145, hj⟩
  have he : 145 + (j.val - 145) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow145OK k
  unfold RouteRow145Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow145[j.val - 145]?.getD default)
    (packedImage 1 RouteRow145Reversals (j.val - 145) == 1)
    (blockIndex 145, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 145 (by decide)] using hk)
theorem RouteRow150Valid (j : Fin 302) (h : 150 ≤ j.val) :
    let route := (RouteRow150[j.val - 150]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 150, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 150 < 152 := @Nat.sub_lt_sub_right j.val 302 150 h j.isLt
  let k : Fin 152 := ⟨j.val - 150, hj⟩
  have he : 150 + (j.val - 150) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow150OK k
  unfold RouteRow150Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow150[j.val - 150]?.getD default)
    (packedImage 1 RouteRow150Reversals (j.val - 150) == 1)
    (blockIndex 150, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 150 (by decide)] using hk)
theorem RouteRow262Valid (j : Fin 302) (h : 262 ≤ j.val) :
    let route := (RouteRow262[j.val - 262]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 262, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 262 < 40 := @Nat.sub_lt_sub_right j.val 302 262 h j.isLt
  let k : Fin 40 := ⟨j.val - 262, hj⟩
  have he : 262 + (j.val - 262) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow262OK k
  unfold RouteRow262Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow262[j.val - 262]?.getD default)
    (packedImage 1 RouteRow262Reversals (j.val - 262) == 1)
    (blockIndex 262, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 262 (by decide)] using hk)
theorem RouteRow268Valid (j : Fin 302) (h : 268 ≤ j.val) :
    let route := (RouteRow268[j.val - 268]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 268, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 268 < 34 := @Nat.sub_lt_sub_right j.val 302 268 h j.isLt
  let k : Fin 34 := ⟨j.val - 268, hj⟩
  have he : 268 + (j.val - 268) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow268OK k
  unfold RouteRow268Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow268[j.val - 268]?.getD default)
    (packedImage 1 RouteRow268Reversals (j.val - 268) == 1)
    (blockIndex 268, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 268 (by decide)] using hk)
theorem RouteRow271Valid (j : Fin 302) (h : 271 ≤ j.val) :
    let route := (RouteRow271[j.val - 271]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 271, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 271 < 31 := @Nat.sub_lt_sub_right j.val 302 271 h j.isLt
  let k : Fin 31 := ⟨j.val - 271, hj⟩
  have he : 271 + (j.val - 271) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow271OK k
  unfold RouteRow271Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow271[j.val - 271]?.getD default)
    (packedImage 1 RouteRow271Reversals (j.val - 271) == 1)
    (blockIndex 271, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 271 (by decide)] using hk)
theorem RouteRow274Valid (j : Fin 302) (h : 274 ≤ j.val) :
    let route := (RouteRow274[j.val - 274]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 274, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 274 < 28 := @Nat.sub_lt_sub_right j.val 302 274 h j.isLt
  let k : Fin 28 := ⟨j.val - 274, hj⟩
  have he : 274 + (j.val - 274) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow274OK k
  unfold RouteRow274Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow274[j.val - 274]?.getD default)
    (packedImage 1 RouteRow274Reversals (j.val - 274) == 1)
    (blockIndex 274, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 274 (by decide)] using hk)
theorem RouteRow275Valid (j : Fin 302) (h : 275 ≤ j.val) :
    let route := (RouteRow275[j.val - 275]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 275, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 275 < 27 := @Nat.sub_lt_sub_right j.val 302 275 h j.isLt
  let k : Fin 27 := ⟨j.val - 275, hj⟩
  have he : 275 + (j.val - 275) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow275OK k
  unfold RouteRow275Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow275[j.val - 275]?.getD default)
    (packedImage 1 RouteRow275Reversals (j.val - 275) == 1)
    (blockIndex 275, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 275 (by decide)] using hk)
theorem RouteRow278Valid (j : Fin 302) (h : 278 ≤ j.val) :
    let route := (RouteRow278[j.val - 278]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 278, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 278 < 24 := @Nat.sub_lt_sub_right j.val 302 278 h j.isLt
  let k : Fin 24 := ⟨j.val - 278, hj⟩
  have he : 278 + (j.val - 278) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow278OK k
  unfold RouteRow278Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow278[j.val - 278]?.getD default)
    (packedImage 1 RouteRow278Reversals (j.val - 278) == 1)
    (blockIndex 278, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 278 (by decide)] using hk)
theorem RouteRow291Valid (j : Fin 302) (h : 291 ≤ j.val) :
    let route := (RouteRow291[j.val - 291]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 291, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 291 < 11 := @Nat.sub_lt_sub_right j.val 302 291 h j.isLt
  let k : Fin 11 := ⟨j.val - 291, hj⟩
  have he : 291 + (j.val - 291) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow291OK k
  unfold RouteRow291Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow291[j.val - 291]?.getD default)
    (packedImage 1 RouteRow291Reversals (j.val - 291) == 1)
    (blockIndex 291, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 291 (by decide)] using hk)
theorem RouteRow294Valid (j : Fin 302) (h : 294 ≤ j.val) :
    let route := (RouteRow294[j.val - 294]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 294, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 294 < 8 := @Nat.sub_lt_sub_right j.val 302 294 h j.isLt
  let k : Fin 8 := ⟨j.val - 294, hj⟩
  have he : 294 + (j.val - 294) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow294OK k
  unfold RouteRow294Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow294[j.val - 294]?.getD default)
    (packedImage 1 RouteRow294Reversals (j.val - 294) == 1)
    (blockIndex 294, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 294 (by decide)] using hk)
theorem RouteRow299Valid (j : Fin 302) (h : 299 ≤ j.val) :
    let route := (RouteRow299[j.val - 299]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 299, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 299 < 3 := @Nat.sub_lt_sub_right j.val 302 299 h j.isLt
  let k : Fin 3 := ⟨j.val - 299, hj⟩
  have he : 299 + (j.val - 299) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow299OK k
  unfold RouteRow299Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow299[j.val - 299]?.getD default)
    (packedImage 1 RouteRow299Reversals (j.val - 299) == 1)
    (blockIndex 299, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 299 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 302) : Fin 45 × List (Fin 2) :=
  (if i.val < 151 then (if i.val < 75 then (if i.val < 37 then (if i.val < 18 then (if i.val < 9
    then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (0, []) else (0, [0, 0])) else
    (if i.val < 3 then (0, [1, 0, 0]) else (0, [0, 0, 0]))) else (if i.val < 6 then (if i.val <
    5 then (0, [1, 0]) else (0, [0])) else (if i.val < 7 then (1, []) else (if i.val < 8 then
    (2, []) else (1, [0, 0]))))) else (if i.val < 13 then (if i.val < 11 then (if i.val < 10
    then (2, [0, 0]) else (1, [1, 0, 0])) else (if i.val < 12 then (2, [1, 0, 0]) else (3, [])))
    else (if i.val < 15 then (if i.val < 14 then (4, []) else (5, [])) else (if i.val < 16 then
    (4, [0, 0]) else (if i.val < 17 then (5, [0, 0]) else (4, [1, 0, 0])))))) else (if i.val <
    27 then (if i.val < 22 then (if i.val < 20 then (if i.val < 19 then (5, [1, 0, 0]) else (4,
    [0, 0, 0])) else (if i.val < 21 then (5, [0, 0, 0]) else (4, [1, 0]))) else (if i.val < 24
    then (if i.val < 23 then (5, [1, 0]) else (4, [0])) else (if i.val < 25 then (5, [0]) else
    (if i.val < 26 then (1, [0, 0, 0]) else (2, [0, 0, 0]))))) else (if i.val < 32 then (if
    i.val < 29 then (if i.val < 28 then (1, [1, 0]) else (2, [1, 0])) else (if i.val < 30 then
    (1, [0]) else (if i.val < 31 then (2, [0]) else (3, [0])))) else (if i.val < 34 then (if
    i.val < 33 then (6, []) else (6, [0, 0])) else (if i.val < 35 then (6, [1, 0, 0]) else (if
    i.val < 36 then (7, []) else (6, [0, 0, 0]))))))) else (if i.val < 56 then (if i.val < 46
    then (if i.val < 41 then (if i.val < 39 then (if i.val < 38 then (6, [1, 0]) else (6, [0]))
    else (if i.val < 40 then (7, [0]) else (8, []))) else (if i.val < 43 then (if i.val < 42
    then (9, []) else (10, [])) else (if i.val < 44 then (11, []) else (if i.val < 45 then (10,
    [1]) else (11, [1]))))) else (if i.val < 51 then (if i.val < 48 then (if i.val < 47 then (8,
    [0, 0, 0]) else (9, [0, 0, 0])) else (if i.val < 49 then (10, [0, 0, 0]) else (if i.val < 50
    then (11, [0, 0, 0]) else (10, [1, 0, 0, 0])))) else (if i.val < 53 then (if i.val < 52 then
    (11, [1, 0, 0, 0]) else (12, [])) else (if i.val < 54 then (13, []) else (if i.val < 55 then
    (14, []) else (14, [1])))))) else (if i.val < 65 then (if i.val < 60 then (if i.val < 58
    then (if i.val < 57 then (15, []) else (16, [])) else (if i.val < 59 then (17, []) else (17,
    [1]))) else (if i.val < 62 then (if i.val < 61 then (18, []) else (16, [0, 0, 0])) else (if
    i.val < 63 then (17, [0, 0, 0]) else (if i.val < 64 then (17, [1, 0, 0, 0]) else (13, [0, 0,
    0]))))) else (if i.val < 70 then (if i.val < 67 then (if i.val < 66 then (14, [0, 0, 0])
    else (14, [1, 0, 0, 0])) else (if i.val < 68 then (15, [0, 0, 0]) else (if i.val < 69 then
    (18, [0, 0, 0]) else (19, [])))) else (if i.val < 72 then (if i.val < 71 then (20, []) else
    (20, [1])) else (if i.val < 73 then (21, []) else (if i.val < 74 then (19, [0, 0, 0]) else
    (20, [0, 0, 0])))))))) else (if i.val < 113 then (if i.val < 94 then (if i.val < 84 then (if
    i.val < 79 then (if i.val < 77 then (if i.val < 76 then (20, [1, 0, 0, 0]) else (21, [0, 0,
    0])) else (if i.val < 78 then (22, []) else (10, [0, 0, 1]))) else (if i.val < 81 then (if
    i.val < 80 then (11, [0, 0, 1]) else (8, [0, 0])) else (if i.val < 82 then (9, [0, 0]) else
    (if i.val < 83 then (10, [0, 0]) else (11, [0, 0]))))) else (if i.val < 89 then (if i.val <
    86 then (if i.val < 85 then (10, [1, 0]) else (11, [1, 0])) else (if i.val < 87 then (8, [1,
    0]) else (if i.val < 88 then (9, [1, 0]) else (10, [1, 0, 1])))) else (if i.val < 91 then
    (if i.val < 90 then (11, [1, 0, 1]) else (12, [0, 0])) else (if i.val < 92 then (14, [0, 0,
    1]) else (if i.val < 93 then (13, [0, 0]) else (14, [0, 0])))))) else (if i.val < 103 then
    (if i.val < 98 then (if i.val < 96 then (if i.val < 95 then (15, [0, 0]) else (17, [0, 0, 1
    ])) else (if i.val < 97 then (16, [0, 0]) else (17, [0, 0]))) else (if i.val < 100 then (if
    i.val < 99 then (18, [0, 0]) else (17, [1, 0])) else (if i.val < 101 then (16, [1, 0]) else
    (if i.val < 102 then (17, [1, 0, 1]) else (14, [1, 0]))))) else (if i.val < 108 then (if
    i.val < 105 then (if i.val < 104 then (13, [1, 0]) else (14, [1, 0, 1])) else (if i.val <
    106 then (15, [1, 0]) else (if i.val < 107 then (18, [1, 0]) else (20, [0, 0, 1])))) else
    (if i.val < 110 then (if i.val < 109 then (19, [0, 0]) else (20, [0, 0])) else (if i.val <
    111 then (21, [0, 0]) else (if i.val < 112 then (20, [1, 0]) else (19, [1, 0]))))))) else
    (if i.val < 132 then (if i.val < 122 then (if i.val < 117 then (if i.val < 115 then (if
    i.val < 114 then (20, [1, 0, 1]) else (21, [1, 0])) else (if i.val < 116 then (22, [0, 0])
    else (23, []))) else (if i.val < 119 then (if i.val < 118 then (23, [0, 0, 1]) else (24, [
    ])) else (if i.val < 120 then (23, [0, 0, 0]) else (if i.val < 121 then (23, [1, 0]) else
    (24, [1, 0]))))) else (if i.val < 127 then (if i.val < 124 then (if i.val < 123 then (25, [
    ]) else (25, [1, 0])) else (if i.val < 125 then (26, []) else (if i.val < 126 then (26, [0,
    0, 1]) else (27, [])))) else (if i.val < 129 then (if i.val < 128 then (28, []) else (29, [
    ])) else (if i.val < 130 then (29, [0, 0, 1]) else (if i.val < 131 then (30, []) else (31, [
    ])))))) else (if i.val < 141 then (if i.val < 136 then (if i.val < 134 then (if i.val < 133
    then (31, [0, 0, 1]) else (29, [0, 0, 0])) else (if i.val < 135 then (29, [1, 0]) else (30,
    [1, 0]))) else (if i.val < 138 then (if i.val < 137 then (26, [0, 0, 0]) else (26, [1, 0]))
    else (if i.val < 139 then (27, [1, 0]) else (if i.val < 140 then (28, [1, 0]) else (31, [0,
    0, 0]))))) else (if i.val < 146 then (if i.val < 143 then (if i.val < 142 then (31, [1, 0])
    else (32, [])) else (if i.val < 144 then (32, [0, 0, 1]) else (if i.val < 145 then (33, [])
    else (34, [])))) else (if i.val < 148 then (if i.val < 147 then (32, [0, 0, 0]) else (32, [
    1, 0])) else (if i.val < 149 then (33, [1, 0]) else (if i.val < 150 then (34, [1, 0]) else
    (35, []))))))))) else (if i.val < 226 then (if i.val < 188 then (if i.val < 169 then (if
    i.val < 160 then (if i.val < 155 then (if i.val < 153 then (if i.val < 152 then (35, [1, 0])
    else (10, [0, 0, 0, 0])) else (if i.val < 154 then (11, [0, 0, 0, 0]) else (10, [1, 0, 0])))
    else (if i.val < 157 then (if i.val < 156 then (11, [1, 0, 0]) else (8, [1, 0, 0])) else (if
    i.val < 158 then (9, [1, 0, 0]) else (if i.val < 159 then (10, [0]) else (11, [0]))))) else
    (if i.val < 164 then (if i.val < 162 then (if i.val < 161 then (10, [0, 1]) else (11, [0, 1
    ])) else (if i.val < 163 then (8, [0]) else (9, [0]))) else (if i.val < 166 then (if i.val <
    165 then (12, [0]) else (14, [0, 0, 0, 0])) else (if i.val < 167 then (14, [1, 0, 0]) else
    (if i.val < 168 then (13, [1, 0, 0]) else (15, [1, 0, 0])))))) else (if i.val < 178 then (if
    i.val < 173 then (if i.val < 171 then (if i.val < 170 then (17, [0, 0, 0, 0]) else (17, [1,
    0, 0])) else (if i.val < 172 then (16, [1, 0, 0]) else (18, [1, 0, 0]))) else (if i.val <
    175 then (if i.val < 174 then (17, [0]) else (17, [0, 1])) else (if i.val < 176 then (16, [0
    ]) else (if i.val < 177 then (14, [0]) else (14, [0, 1]))))) else (if i.val < 183 then (if
    i.val < 180 then (if i.val < 179 then (13, [0]) else (15, [0])) else (if i.val < 181 then
    (18, [0]) else (if i.val < 182 then (20, [0, 0, 0, 0]) else (20, [1, 0, 0])))) else (if
    i.val < 185 then (if i.val < 184 then (19, [1, 0, 0]) else (21, [1, 0, 0])) else (if i.val <
    186 then (20, [0]) else (if i.val < 187 then (20, [0, 1]) else (19, [0]))))))) else (if
    i.val < 207 then (if i.val < 197 then (if i.val < 192 then (if i.val < 190 then (if i.val <
    189 then (21, [0]) else (22, [0])) else (if i.val < 191 then (23, [1]) else (24, [1]))) else
    (if i.val < 194 then (if i.val < 193 then (23, [0, 0, 0, 0]) else (23, [1, 0, 0, 0])) else
    (if i.val < 195 then (24, [0]) else (if i.val < 196 then (23, [0]) else (25, [1]))))) else
    (if i.val < 202 then (if i.val < 199 then (if i.val < 198 then (25, [0]) else (26, [1]))
    else (if i.val < 200 then (27, [1]) else (if i.val < 201 then (26, [0, 0, 0, 0]) else (28, [
    1])))) else (if i.val < 204 then (if i.val < 203 then (29, [1]) else (30, [1])) else (if
    i.val < 205 then (29, [0, 0, 0, 0]) else (if i.val < 206 then (31, [1]) else (31, [0, 0, 0,
    0])))))) else (if i.val < 216 then (if i.val < 211 then (if i.val < 209 then (if i.val < 208
    then (29, [1, 0, 0, 0]) else (30, [0])) else (if i.val < 210 then (29, [0]) else (26, [1, 0,
    0, 0]))) else (if i.val < 213 then (if i.val < 212 then (27, [0]) else (26, [0])) else (if
    i.val < 214 then (28, [0]) else (if i.val < 215 then (31, [1, 0, 0, 0]) else (31, [0])))))
    else (if i.val < 221 then (if i.val < 218 then (if i.val < 217 then (32, [1]) else (33, [1
    ])) else (if i.val < 219 then (32, [0, 0, 0, 0]) else (if i.val < 220 then (34, [1]) else
    (32, [1, 0, 0, 0])))) else (if i.val < 223 then (if i.val < 222 then (33, [0]) else (32, [0
    ])) else (if i.val < 224 then (34, [0]) else (if i.val < 225 then (35, [1]) else (35, [0
    ])))))))) else (if i.val < 264 then (if i.val < 245 then (if i.val < 235 then (if i.val <
    230 then (if i.val < 228 then (if i.val < 227 then (24, [0, 0]) else (23, [0, 0])) else (if
    i.val < 229 then (23, [1, 0, 0]) else (24, [0, 1]))) else (if i.val < 232 then (if i.val <
    231 then (23, [1, 0, 1]) else (23, [0, 1])) else (if i.val < 233 then (25, [0, 0]) else (if
    i.val < 234 then (25, [0, 1]) else (27, [0, 0]))))) else (if i.val < 240 then (if i.val <
    237 then (if i.val < 236 then (26, [0, 0]) else (26, [1, 0, 0])) else (if i.val < 238 then
    (28, [0, 0]) else (if i.val < 239 then (30, [0, 0]) else (29, [0, 0])))) else (if i.val <
    242 then (if i.val < 241 then (29, [1, 0, 0]) else (31, [0, 0])) else (if i.val < 243 then
    (31, [1, 0, 0]) else (if i.val < 244 then (30, [0, 1]) else (29, [1, 0, 1])))))) else (if
    i.val < 254 then (if i.val < 249 then (if i.val < 247 then (if i.val < 246 then (29, [0, 1])
    else (27, [0, 1])) else (if i.val < 248 then (26, [1, 0, 1]) else (26, [0, 1]))) else (if
    i.val < 251 then (if i.val < 250 then (28, [0, 1]) else (31, [1, 0, 1])) else (if i.val <
    252 then (31, [0, 1]) else (if i.val < 253 then (33, [0, 0]) else (32, [0, 0]))))) else (if
    i.val < 259 then (if i.val < 256 then (if i.val < 255 then (32, [1, 0, 0]) else (34, [0, 0
    ])) else (if i.val < 257 then (33, [0, 1]) else (if i.val < 258 then (32, [1, 0, 1]) else
    (32, [0, 1])))) else (if i.val < 261 then (if i.val < 260 then (34, [0, 1]) else (35, [0, 0
    ])) else (if i.val < 262 then (35, [0, 1]) else (if i.val < 263 then (36, []) else (36, [0,
    0]))))))) else (if i.val < 283 then (if i.val < 273 then (if i.val < 268 then (if i.val <
    266 then (if i.val < 265 then (36, [1, 0, 0]) else (36, [0, 0, 0])) else (if i.val < 267
    then (36, [1, 0]) else (36, [0]))) else (if i.val < 270 then (if i.val < 269 then (37, [])
    else (37, [0, 0])) else (if i.val < 271 then (37, [0]) else (if i.val < 272 then (38, [])
    else (38, [0, 0]))))) else (if i.val < 278 then (if i.val < 275 then (if i.val < 274 then
    (38, [1, 0, 0]) else (39, [])) else (if i.val < 276 then (40, []) else (if i.val < 277 then
    (40, [0, 0]) else (40, [1, 0, 0])))) else (if i.val < 280 then (if i.val < 279 then (41, [])
    else (41, [0, 0])) else (if i.val < 281 then (41, [1, 0, 0]) else (if i.val < 282 then (40,
    [0, 0, 0]) else (40, [1, 0])))))) else (if i.val < 292 then (if i.val < 287 then (if i.val <
    285 then (if i.val < 284 then (40, [0]) else (38, [0, 0, 0])) else (if i.val < 286 then (38,
    [1, 0]) else (38, [0]))) else (if i.val < 289 then (if i.val < 288 then (39, [0]) else (41,
    [0, 0, 0])) else (if i.val < 290 then (41, [1, 0]) else (if i.val < 291 then (41, [0]) else
    (42, []))))) else (if i.val < 297 then (if i.val < 294 then (if i.val < 293 then (42, [0, 0
    ]) else (42, [1, 0, 0])) else (if i.val < 295 then (43, []) else (if i.val < 296 then (42, [
    0, 0, 0]) else (42, [1, 0])))) else (if i.val < 299 then (if i.val < 298 then (42, [0]) else
    (43, [0])) else (if i.val < 300 then (44, []) else (if i.val < 301 then (44, [0, 0]) else
    (44, [0]))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 45) : Fin 302 :=
  (if i.val < 22 then (if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then baseIndex 0 else baseIndex 6) else (if i.val < 3 then baseIndex 7 else (if i.val < 4
    then baseIndex 12 else baseIndex 13))) else (if i.val < 8 then (if i.val < 6 then
    baseIndex 14 else (if i.val < 7 then baseIndex 32 else baseIndex 35)) else (if i.val < 9
    then baseIndex 40 else (if i.val < 10 then baseIndex 41 else baseIndex 42)))) else (if
    i.val < 16 then (if i.val < 13 then (if i.val < 12 then baseIndex 43 else baseIndex 52)
    else (if i.val < 14 then baseIndex 53 else (if i.val < 15 then baseIndex 54 else
    baseIndex 56))) else (if i.val < 19 then (if i.val < 17 then baseIndex 57 else (if i.val <
    18 then baseIndex 58 else baseIndex 60)) else (if i.val < 20 then baseIndex 69 else (if
    i.val < 21 then baseIndex 70 else baseIndex 72))))) else (if i.val < 33 then (if i.val <
    27 then (if i.val < 24 then (if i.val < 23 then baseIndex 77 else baseIndex 116) else (if
    i.val < 25 then baseIndex 118 else (if i.val < 26 then baseIndex 122 else baseIndex
    124))) else (if i.val < 30 then (if i.val < 28 then baseIndex 126 else (if i.val < 29 then
    baseIndex 127 else baseIndex 128)) else (if i.val < 31 then baseIndex 130 else (if i.val
    < 32 then baseIndex 131 else baseIndex 142)))) else (if i.val < 39 then (if i.val < 36
    then (if i.val < 34 then baseIndex 144 else (if i.val < 35 then baseIndex 145 else
    baseIndex 150)) else (if i.val < 37 then baseIndex 262 else (if i.val < 38 then baseIndex
    268 else baseIndex 271))) else (if i.val < 42 then (if i.val < 40 then baseIndex 274 else
    (if i.val < 41 then baseIndex 275 else baseIndex 278)) else (if i.val < 43 then baseIndex
    291 else (if i.val < 44 then baseIndex 294 else baseIndex 299))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 302) : Fin 302 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 302) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 302 (0 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 302 (1 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 302 (2 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 302 (3 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 302 (4 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 302 (5 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 302 (6 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 302 (7 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 302 (8 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 302 (9 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 302 (10 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 302 (11 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 302 (12 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 302 (13 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 302 (14 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 302 (15 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 302 (16 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart17 : ∀ i : Fin (indexSliceWidth 302 (17 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (17 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart18 : ∀ i : Fin (indexSliceWidth 302 (18 : Fin ((302 + 15) / 16))),
    firstClassCheck (indexFromSlice (18 : Fin ((302 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 302, firstClassCheck i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstClassPart0
  · exact firstClassPart1
  · exact firstClassPart2
  · exact firstClassPart3
  · exact firstClassPart4
  · exact firstClassPart5
  · exact firstClassPart6
  · exact firstClassPart7
  · exact firstClassPart8
  · exact firstClassPart9
  · exact firstClassPart10
  · exact firstClassPart11
  · exact firstClassPart12
  · exact firstClassPart13
  · exact firstClassPart14
  · exact firstClassPart15
  · exact firstClassPart16
  · exact firstClassPart17
  · exact firstClassPart18

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 45) : Array (Route 2) :=
  (if i.val < 22 then (if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1
    then RouteRow000 else RouteRow006) else (if i.val < 3 then RouteRow007 else (if i.val < 4
    then RouteRow012 else RouteRow013))) else (if i.val < 8 then (if i.val < 6 then RouteRow014
    else (if i.val < 7 then RouteRow032 else RouteRow035)) else (if i.val < 9 then RouteRow040
    else (if i.val < 10 then RouteRow041 else RouteRow042)))) else (if i.val < 16 then (if i.val
    < 13 then (if i.val < 12 then RouteRow043 else RouteRow052) else (if i.val < 14 then
    RouteRow053 else (if i.val < 15 then RouteRow054 else RouteRow056))) else (if i.val < 19
    then (if i.val < 17 then RouteRow057 else (if i.val < 18 then RouteRow058 else RouteRow060))
    else (if i.val < 20 then RouteRow069 else (if i.val < 21 then RouteRow070 else
    RouteRow072))))) else (if i.val < 33 then (if i.val < 27 then (if i.val < 24 then (if i.val
    < 23 then RouteRow077 else RouteRow116) else (if i.val < 25 then RouteRow118 else (if i.val
    < 26 then RouteRow122 else RouteRow124))) else (if i.val < 30 then (if i.val < 28 then
    RouteRow126 else (if i.val < 29 then RouteRow127 else RouteRow128)) else (if i.val < 31 then
    RouteRow130 else (if i.val < 32 then RouteRow131 else RouteRow142)))) else (if i.val < 39
    then (if i.val < 36 then (if i.val < 34 then RouteRow144 else (if i.val < 35 then
    RouteRow145 else RouteRow150)) else (if i.val < 37 then RouteRow262 else (if i.val < 38 then
    RouteRow268 else RouteRow271))) else (if i.val < 42 then (if i.val < 40 then RouteRow274
    else (if i.val < 41 then RouteRow275 else RouteRow278)) else (if i.val < 43 then RouteRow291
    else (if i.val < 44 then RouteRow294 else RouteRow299))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 45) (j : Fin 302) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 45) (j : Fin 302)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 302)
    (hb : (bases a).cast flagsSize.symm = blockIndex index) (hr : routeRows a = row) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  have baseValue : (bases a).val = (blockIndex index).val :=
    (Fin.val_cast flagsSize.symm (bases a)).symm.trans (congrArg Fin.val hb)
  rw [blockIndex_value index bound] at baseValue
  change (bases a).val ≤ j.val at h
  unfold rowRoute
  rw [hb, hr, baseValue]
  exact valid (baseValue ▸ h)

theorem rowKeys_eq (a : Fin 45) (j : Fin 302) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 6 _ h (RouteRow006Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 12 _ h (RouteRow012Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 13 _ h (RouteRow013Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 14 _ h (RouteRow014Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 32 _ h (RouteRow032Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 35 _ h (RouteRow035Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 40 _ h (RouteRow040Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 41 _ h (RouteRow041Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 42 _ h (RouteRow042Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 43 _ h (RouteRow043Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 52 _ h (RouteRow052Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 53 _ h (RouteRow053Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 54 _ h (RouteRow054Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 56 _ h (RouteRow056Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 57 _ h (RouteRow057Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 58 _ h (RouteRow058Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 60 _ h (RouteRow060Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ h (RouteRow069Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 70 _ h (RouteRow070Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 72 _ h (RouteRow072Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 77 _ h (RouteRow077Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 116 _ h (RouteRow116Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 118 _ h (RouteRow118Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 122 _ h (RouteRow122Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 124 _ h (RouteRow124Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 126 _ h (RouteRow126Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 127 _ h (RouteRow127Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 128 _ h (RouteRow128Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 130 _ h (RouteRow130Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 131 _ h (RouteRow131Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 144 _ h (RouteRow144Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 150 _ h (RouteRow150Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 262 _ h (RouteRow262Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 268 _ h (RouteRow268Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 271 _ h (RouteRow271Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 274 _ h (RouteRow274Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 275 _ h (RouteRow275Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 278 _ h (RouteRow278Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 291 _ h (RouteRow291Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 294 _ h (RouteRow294Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 299 _ h (RouteRow299Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 302) : Fin 302 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 302) : Fin 302 :=
  ⟨(runPacked 302 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 302,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 302) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 302 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 302 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 302) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 302) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 302) (h : firstBase i ≤ firstBase j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (rowRoute (firstRoute i).1 (firstColumn i j))).keys := by
  have hs := sizedRun_preserves_class flagsSize actions firstBase
    (fun g i => (firstClassAll i).2.2 g)
    (firstRoute i).2 j
  have hleader : firstBase i ≤ firstBase (firstColumn i j) := hs ▸ h
  have heligible := hleader.trans (firstClassAll (firstColumn i j)).2.1
  exact gluingEither_of_sized_cell flagsSize actions (firstRoute i).2 i j _
    (Fin.ext (firstClassAll i).1) _
    (rowKeys_eq _ _ heligible)

theorem keys_eq (i j : Fin 302) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block333 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block333

open EN.Certificate.ReplayGluingRows.Block333 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block333.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block333.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block333.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block333.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block333.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block333.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block333.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block333.matrixQ_eq i j

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    matrixAtFlags (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_either H w D block root flags matrixAtFlags keys
    matrixAtFlags_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms matrixAtFlags
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice matrixAtFlags (reflectUpperKeys keys)
    start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block333.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block333.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block333.matrixQ
    ReplayFlagActions.Block333.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 302) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block333.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block333.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block333.matrixQ
    ReplayFlagActions.Block333.keys start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block333
end
end
