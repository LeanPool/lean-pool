/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block334.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock334.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock334.B0006
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan326337
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitPairRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block334Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherBlock
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions

/-! Check gluing witnesses and assemble the verified table for block 334. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block334.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 5, 6, 4, 2, 3, 1, 22, 23, 32, 33, 34, 35, 30, 31, 36, 26,
    27, 28, 29, 24, 25, 7, 8, 18, 19, 20, 21, 16, 17, 11, 12, 13, 14, 9, 10, 15, 37, 43, 44, 42,
    45, 39, 40, 38, 41, 89, 90, 99, 100, 101, 102, 97, 98, 93, 94, 95, 96, 91, 92, 103, 113,
    118, 119, 117, 120, 115, 116, 114, 121, 104, 110, 111, 109, 106, 107, 105, 108, 112, 122,
    128, 129, 127, 130, 124, 125, 123, 126, 131, 172, 173, 182, 183, 184, 185, 180, 181, 176,
    177, 178, 179, 174, 175, 186, 196, 201, 202, 200, 203, 198, 199, 197, 204, 187, 193, 194,
    192, 189, 190, 188, 191, 195, 205, 211, 212, 210, 213, 207, 208, 206, 209, 214, 255, 260,
    261, 259, 257, 258, 256, 262, 263, 274, 279, 280, 278, 281, 276, 277, 275, 282, 283, 264,
    270, 271, 269, 266, 267, 265, 268, 272, 273, 284, 290, 291, 289, 292, 286, 287, 285, 288,
    293, 294, 46, 47, 56, 57, 58, 59, 54, 55, 50, 51, 52, 53, 48, 49, 60, 70, 75, 76, 74, 77,
    72, 73, 71, 78, 61, 67, 68, 66, 63, 64, 62, 65, 69, 79, 85, 86, 84, 87, 81, 82, 80, 83, 88,
    132, 137, 138, 136, 134, 135, 133, 140, 139, 151, 156, 157, 155, 158, 153, 154, 152, 160,
    159, 141, 147, 148, 146, 143, 144, 142, 145, 150, 149, 161, 167, 168, 166, 169, 163, 164,
    162, 165, 171, 170, 215, 220, 221, 219, 217, 218, 216, 223, 222, 234, 239, 240, 238, 241,
    236, 237, 235, 243, 242, 224, 230, 231, 229, 226, 227, 225, 228, 233, 232, 244, 250, 251,
    249, 252, 246, 247, 245, 248, 254, 253, 295, 300, 301, 299, 297, 298, 296, 303, 304, 302,
    316, 321, 322, 320, 323, 318, 319, 317, 325, 326, 324, 305, 311, 312, 310, 307, 308, 306,
    309, 314, 315, 313, 327, 333, 334, 332, 335, 329, 330, 328, 331, 337, 338, 336]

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
def action1Images : Array ℕ := #[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 13, 14, 11, 12, 15, 16, 17,
    20, 21, 18, 19, 22, 23, 24, 25, 28, 29, 26, 27, 30, 31, 34, 35, 32, 33, 36, 37, 38, 40, 39,
    41, 42, 44, 43, 45, 46, 47, 48, 49, 52, 53, 50, 51, 54, 55, 58, 59, 56, 57, 60, 61, 62, 64,
    63, 65, 66, 68, 67, 69, 70, 71, 73, 72, 74, 76, 75, 77, 78, 79, 80, 82, 81, 83, 84, 86, 85,
    87, 88, 172, 173, 174, 175, 178, 179, 176, 177, 180, 181, 184, 185, 182, 183, 186, 187, 188,
    190, 189, 191, 192, 194, 193, 195, 196, 197, 199, 198, 200, 202, 201, 203, 204, 205, 206,
    208, 207, 209, 210, 212, 211, 213, 214, 215, 216, 218, 217, 219, 221, 220, 222, 223, 224,
    225, 227, 226, 228, 229, 231, 230, 232, 233, 234, 235, 237, 236, 238, 240, 239, 241, 242,
    243, 244, 245, 247, 246, 248, 249, 251, 250, 252, 253, 254, 89, 90, 91, 92, 95, 96, 93, 94,
    97, 98, 101, 102, 99, 100, 103, 104, 105, 107, 106, 108, 109, 111, 110, 112, 113, 114, 116,
    115, 117, 119, 118, 120, 121, 122, 123, 125, 124, 126, 127, 129, 128, 130, 131, 132, 133,
    135, 134, 136, 138, 137, 139, 140, 141, 142, 144, 143, 145, 146, 148, 147, 149, 150, 151,
    152, 154, 153, 155, 157, 156, 158, 159, 160, 161, 162, 164, 163, 165, 166, 168, 167, 169,
    170, 171, 255, 256, 258, 257, 259, 261, 260, 263, 262, 264, 265, 267, 266, 268, 269, 271,
    270, 273, 272, 274, 275, 277, 276, 278, 280, 279, 281, 283, 282, 284, 285, 287, 286, 288,
    289, 291, 290, 292, 294, 293, 295, 296, 298, 297, 299, 301, 300, 302, 304, 303, 305, 306,
    308, 307, 309, 310, 312, 311, 313, 315, 314, 316, 317, 319, 318, 320, 322, 321, 323, 324,
    326, 325, 327, 328, 330, 329, 331, 332, 334, 333, 335, 336, 338, 337]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block334
end

/- ENReplay.Batches.FlagBlock334Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part0 (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part1 (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part2 (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part3 (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part4 (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part5 (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part6 (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part7 (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part8 (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part9 (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part10 (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part11 (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part12 (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part13 (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part14 (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part15 (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part16 (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part17 (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part18 (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part19 (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part20 (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action0Part21 (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))) :
    action0Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
      action0Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part0 (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part1 (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part2 (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part3 (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part4 (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part5 (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part6 (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part7 (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part8 (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part9 (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part10 (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (10 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part11 (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (11 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part12 (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (12 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part13 (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (13 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part14 (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (14 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part15 (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (15 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part16 (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (16 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part17 (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (17 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part18 (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (18 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part19 (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (19 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part20 (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (20 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

theorem action1Part21 (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))) :
    action1Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
      action1Check ((indexFromSlice (21 : Fin ((339 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

/- EN.Certificate.ReplayFlagActions.Block334.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block334.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334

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

end EN.Certificate.ReplayFlagActions.Block334
end

/- EN.Certificate.ReplayFlagActions.Block334.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block334



open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 7), (0, 8), (0, 9), (0, 10), (0, 15),
    (0, 16), (0, 17), (0, 37), (0, 38), (0, 41), (0, 46), (0, 47), (0, 48), (0, 49), (0, 50),
    (0, 51), (0, 60), (0, 61), (0, 62), (0, 63), (0, 65), (0, 66), (0, 67), (0, 69), (0, 79),
    (0, 80), (0, 81), (0, 83), (0, 88), (0, 132)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 133), (0, 135), (0, 139), (0, 141), (0, 142), (0, 144),
    (0, 145), (0, 146), (0, 148), (0, 149), (0, 161), (0, 162), (0, 164), (0, 165), (0, 170),
    (0, 295), (0, 296), (0, 302), (0, 305), (0, 306), (0, 309), (0, 310), (0, 313), (0, 327),
    (0, 328), (0, 331), (0, 336), (1, 1), (1, 2), (1, 4), (1, 5), (1, 7)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 15), (1, 16),
    (1, 17), (1, 18), (1, 19), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 30),
    (1, 31), (1, 32), (1, 33), (1, 36), (1, 37), (1, 38), (1, 39), (1, 41), (1, 42), (1, 43),
    (1, 45), (1, 46), (1, 47), (1, 48), (1, 49)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(1, 50), (1, 51), (1, 54), (1, 55), (1, 56), (1, 57), (1,
    60), (1, 61), (1, 62), (1, 63), (1, 65), (1, 66), (1, 67), (1, 69), (1, 70), (1, 71), (1,
    72), (1, 74), (1, 75), (1, 77), (1, 78), (1, 79), (1, 80), (1, 81), (1, 83), (1, 84), (1,
    85), (1, 87), (1, 88), (1, 89), (1, 90), (1, 91)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(1, 92), (1, 93), (1, 94), (1, 95), (1, 96), (1, 97), (1,
    98), (1, 99), (1, 100), (1, 101), (1, 102), (1, 103), (1, 104), (1, 105), (1, 106), (1,
    107), (1, 108), (1, 109), (1, 110), (1, 111), (1, 112), (1, 113), (1, 114), (1, 115), (1,
    116), (1, 117), (1, 118), (1, 119), (1, 120), (1, 121), (1, 122), (1, 123)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(1, 124), (1, 125), (1, 126), (1, 127), (1, 128), (1, 129),
    (1, 130), (1, 131), (1, 132), (1, 133), (1, 134), (1, 135), (1, 136), (1, 137), (1, 138),
    (1, 139), (1, 140), (1, 141), (1, 142), (1, 143), (1, 144), (1, 145), (1, 146), (1, 147),
    (1, 148), (1, 149), (1, 150), (1, 151), (1, 152), (1, 153), (1, 154), (1, 155)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(1, 156), (1, 157), (1, 158), (1, 159), (1, 160), (1, 161),
    (1, 162), (1, 163), (1, 164), (1, 165), (1, 166), (1, 167), (1, 168), (1, 169), (1, 170),
    (1, 171), (1, 255), (1, 256), (1, 257), (1, 259), (1, 260), (1, 262), (1, 264), (1, 265),
    (1, 266), (1, 268), (1, 269), (1, 270), (1, 272), (1, 274), (1, 275), (1, 276)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(1, 278), (1, 279), (1, 281), (1, 282), (1, 284), (1, 285),
    (1, 286), (1, 288), (1, 289), (1, 290), (1, 292), (1, 293), (1, 295), (1, 296), (1, 297),
    (1, 299), (1, 300), (1, 302), (1, 303), (1, 305), (1, 306), (1, 307), (1, 309), (1, 310),
    (1, 311), (1, 313), (1, 314), (1, 316), (1, 317), (1, 318), (1, 320), (1, 321)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(1, 323), (1, 324), (1, 325), (1, 327), (1, 328), (1, 329),
    (1, 331), (1, 332), (1, 333), (1, 335), (1, 336), (1, 337), (7, 7), (7, 8), (7, 9), (7, 10),
    (7, 15), (7, 16), (7, 17), (7, 22), (7, 23), (7, 24), (7, 25), (7, 30), (7, 31), (7, 36),
    (7, 37), (7, 38), (7, 41), (7, 42), (7, 45), (7, 46)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(7, 47), (7, 48), (7, 49), (7, 50), (7, 51), (7, 54), (7,
    55), (7, 56), (7, 57), (7, 60), (7, 61), (7, 62), (7, 63), (7, 65), (7, 66), (7, 67), (7,
    69), (7, 70), (7, 71), (7, 72), (7, 74), (7, 75), (7, 77), (7, 78), (7, 79), (7, 80), (7,
    81), (7, 83), (7, 84), (7, 85), (7, 87), (7, 88)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(7, 132), (7, 133), (7, 135), (7, 136), (7, 138), (7, 139),
    (7, 141), (7, 142), (7, 144), (7, 145), (7, 146), (7, 148), (7, 149), (7, 151), (7, 152),
    (7, 154), (7, 155), (7, 157), (7, 158), (7, 159), (7, 161), (7, 162), (7, 164), (7, 165),
    (7, 166), (7, 168), (7, 169), (7, 170), (7, 295), (7, 296), (7, 299), (7, 302)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(7, 305), (7, 306), (7, 309), (7, 310), (7, 313), (7, 316),
    (7, 317), (7, 320), (7, 323), (7, 324), (7, 327), (7, 328), (7, 331), (7, 332), (7, 335),
    (7, 336), (8, 8), (8, 9), (8, 10), (8, 15), (8, 16), (8, 17), (8, 23), (8, 24), (8, 25), (8,
    30), (8, 31), (8, 36), (8, 37), (8, 38), (8, 41), (8, 42)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(8, 45), (8, 46), (8, 47), (8, 48), (8, 49), (8, 50), (8,
    51), (8, 54), (8, 55), (8, 56), (8, 57), (8, 60), (8, 61), (8, 62), (8, 63), (8, 65), (8,
    66), (8, 67), (8, 69), (8, 70), (8, 71), (8, 72), (8, 74), (8, 75), (8, 77), (8, 78), (8,
    79), (8, 80), (8, 81), (8, 83), (8, 84), (8, 85)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(8, 87), (8, 88), (8, 132), (8, 133), (8, 135), (8, 136),
    (8, 138), (8, 139), (8, 141), (8, 142), (8, 144), (8, 145), (8, 146), (8, 148), (8, 149),
    (8, 151), (8, 152), (8, 154), (8, 155), (8, 157), (8, 158), (8, 159), (8, 161), (8, 162),
    (8, 164), (8, 165), (8, 166), (8, 168), (8, 169), (8, 170), (8, 295), (8, 296)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(8, 299), (8, 302), (8, 305), (8, 306), (8, 309), (8, 310),
    (8, 313), (8, 316), (8, 317), (8, 320), (8, 323), (8, 324), (8, 327), (8, 328), (8, 331),
    (8, 332), (8, 335), (8, 336), (9, 9), (9, 10), (9, 11), (9, 12), (9, 15), (9, 16), (9, 17),
    (9, 18), (9, 19), (9, 24), (9, 25), (9, 26), (9, 27), (9, 30)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(9, 31), (9, 32), (9, 33), (9, 36), (9, 37), (9, 38), (9,
    39), (9, 41), (9, 42), (9, 43), (9, 45), (9, 46), (9, 47), (9, 48), (9, 49), (9, 50), (9,
    51), (9, 54), (9, 55), (9, 56), (9, 57), (9, 60), (9, 61), (9, 62), (9, 63), (9, 65), (9,
    66), (9, 67), (9, 69), (9, 70), (9, 71), (9, 72)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(9, 74), (9, 75), (9, 77), (9, 78), (9, 79), (9, 80), (9,
    81), (9, 83), (9, 84), (9, 85), (9, 87), (9, 88), (9, 89), (9, 90), (9, 91), (9, 92), (9,
    93), (9, 94), (9, 95), (9, 96), (9, 97), (9, 98), (9, 99), (9, 100), (9, 101), (9, 102), (9,
    103), (9, 104), (9, 105), (9, 106), (9, 107), (9, 108)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(9, 109), (9, 110), (9, 111), (9, 112), (9, 113), (9, 114),
    (9, 115), (9, 116), (9, 117), (9, 118), (9, 119), (9, 120), (9, 121), (9, 122), (9, 123),
    (9, 124), (9, 125), (9, 126), (9, 127), (9, 128), (9, 129), (9, 130), (9, 131), (9, 132),
    (9, 133), (9, 134), (9, 135), (9, 136), (9, 137), (9, 138), (9, 139), (9, 140)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(9, 141), (9, 142), (9, 143), (9, 144), (9, 145), (9, 146),
    (9, 147), (9, 148), (9, 149), (9, 150), (9, 151), (9, 152), (9, 153), (9, 154), (9, 155),
    (9, 156), (9, 157), (9, 158), (9, 159), (9, 160), (9, 161), (9, 162), (9, 163), (9, 164),
    (9, 165), (9, 166), (9, 167), (9, 168), (9, 169), (9, 170), (9, 171), (9, 255)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(9, 256), (9, 257), (9, 259), (9, 260), (9, 262), (9, 264),
    (9, 265), (9, 266), (9, 268), (9, 269), (9, 270), (9, 272), (9, 274), (9, 275), (9, 276),
    (9, 278), (9, 279), (9, 281), (9, 282), (9, 284), (9, 285), (9, 286), (9, 288), (9, 289),
    (9, 290), (9, 292), (9, 293), (9, 295), (9, 296), (9, 297), (9, 299), (9, 300)]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(9, 302), (9, 303), (9, 305), (9, 306), (9, 307), (9, 309),
    (9, 310), (9, 311), (9, 313), (9, 314), (9, 316), (9, 317), (9, 318), (9, 320), (9, 321),
    (9, 323), (9, 324), (9, 325), (9, 327), (9, 328), (9, 329), (9, 331), (9, 332), (9, 333),
    (9, 335), (9, 336), (9, 337), (10, 10), (10, 12), (10, 15), (10, 16), (10, 17)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(10, 18), (10, 19), (10, 24), (10, 25), (10, 26), (10, 27),
    (10, 31), (10, 33), (10, 36), (10, 37), (10, 38), (10, 39), (10, 41), (10, 42), (10, 43),
    (10, 45), (10, 46), (10, 47), (10, 48), (10, 49), (10, 50), (10, 51), (10, 54), (10, 55),
    (10, 56), (10, 57), (10, 60), (10, 61), (10, 62), (10, 63), (10, 65), (10, 66)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(10, 67), (10, 69), (10, 70), (10, 71), (10, 72), (10, 74),
    (10, 75), (10, 77), (10, 78), (10, 79), (10, 80), (10, 81), (10, 83), (10, 84), (10, 85),
    (10, 87), (10, 88), (10, 89), (10, 90), (10, 91), (10, 92), (10, 93), (10, 94), (10, 95),
    (10, 96), (10, 97), (10, 98), (10, 99), (10, 100), (10, 101), (10, 102), (10, 103)]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(10, 104), (10, 105), (10, 106), (10, 107), (10, 108), (10,
    109), (10, 110), (10, 111), (10, 112), (10, 113), (10, 114), (10, 115), (10, 116), (10,
    117), (10, 118), (10, 119), (10, 120), (10, 121), (10, 122), (10, 123), (10, 124), (10,
    125), (10, 126), (10, 127), (10, 128), (10, 129), (10, 130), (10, 131), (10, 132), (10,
    133), (10, 134), (10, 135)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(10, 136), (10, 137), (10, 138), (10, 139), (10, 140), (10,
    141), (10, 142), (10, 143), (10, 144), (10, 145), (10, 146), (10, 147), (10, 148), (10,
    149), (10, 150), (10, 151), (10, 152), (10, 153), (10, 154), (10, 155), (10, 156), (10,
    157), (10, 158), (10, 159), (10, 160), (10, 161), (10, 162), (10, 163), (10, 164), (10,
    165), (10, 166), (10, 167)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(10, 168), (10, 169), (10, 170), (10, 171), (10, 255), (10,
    256), (10, 257), (10, 259), (10, 260), (10, 262), (10, 264), (10, 265), (10, 266), (10,
    268), (10, 269), (10, 270), (10, 272), (10, 274), (10, 275), (10, 276), (10, 278), (10,
    279), (10, 281), (10, 282), (10, 284), (10, 285), (10, 286), (10, 288), (10, 289), (10,
    290), (10, 292), (10, 293)]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(10, 295), (10, 296), (10, 297), (10, 299), (10, 300), (10,
    302), (10, 303), (10, 305), (10, 306), (10, 307), (10, 309), (10, 310), (10, 311), (10,
    313), (10, 314), (10, 316), (10, 317), (10, 318), (10, 320), (10, 321), (10, 323), (10,
    324), (10, 325), (10, 327), (10, 328), (10, 329), (10, 331), (10, 332), (10, 333), (10,
    335), (10, 336), (10, 337)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(15, 15), (15, 16), (15, 17), (15, 24), (15, 25), (15, 36),
    (15, 37), (15, 38), (15, 41), (15, 42), (15, 45), (15, 46), (15, 47), (15, 48), (15, 49),
    (15, 50), (15, 51), (15, 54), (15, 55), (15, 56), (15, 57), (15, 60), (15, 61), (15, 62),
    (15, 63), (15, 65), (15, 66), (15, 67), (15, 69), (15, 70), (15, 71), (15, 72)]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(15, 74), (15, 75), (15, 77), (15, 78), (15, 79), (15, 80),
    (15, 81), (15, 83), (15, 84), (15, 85), (15, 87), (15, 88), (15, 132), (15, 133), (15, 135),
    (15, 136), (15, 138), (15, 139), (15, 141), (15, 142), (15, 144), (15, 145), (15, 146), (15,
    148), (15, 149), (15, 151), (15, 152), (15, 154), (15, 155), (15, 157), (15, 158), (15, 159)
    ]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(15, 161), (15, 162), (15, 164), (15, 165), (15, 166), (15,
    168), (15, 169), (15, 170), (15, 295), (15, 296), (15, 299), (15, 302), (15, 305), (15,
    306), (15, 309), (15, 310), (15, 313), (15, 316), (15, 317), (15, 320), (15, 323), (15,
    324), (15, 327), (15, 328), (15, 331), (15, 332), (15, 335), (15, 336), (16, 16), (16, 17),
    (16, 18), (16, 19)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(16, 24), (16, 25), (16, 26), (16, 27), (16, 37), (16, 38),
    (16, 39), (16, 41), (16, 42), (16, 43), (16, 45), (16, 46), (16, 47), (16, 48), (16, 49),
    (16, 50), (16, 51), (16, 54), (16, 55), (16, 56), (16, 57), (16, 60), (16, 61), (16, 62),
    (16, 63), (16, 65), (16, 66), (16, 67), (16, 69), (16, 70), (16, 71), (16, 72)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(16, 74), (16, 75), (16, 77), (16, 78), (16, 79), (16, 80),
    (16, 81), (16, 83), (16, 84), (16, 85), (16, 87), (16, 88), (16, 89), (16, 90), (16, 91),
    (16, 92), (16, 93), (16, 94), (16, 95), (16, 96), (16, 97), (16, 98), (16, 99), (16, 100),
    (16, 101), (16, 102), (16, 103), (16, 104), (16, 105), (16, 106), (16, 107), (16, 108)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(16, 109), (16, 110), (16, 111), (16, 112), (16, 113), (16,
    114), (16, 115), (16, 116), (16, 117), (16, 118), (16, 119), (16, 120), (16, 121), (16,
    122), (16, 123), (16, 124), (16, 125), (16, 126), (16, 127), (16, 128), (16, 129), (16,
    130), (16, 131), (16, 132), (16, 133), (16, 134), (16, 135), (16, 136), (16, 137), (16,
    138), (16, 139), (16, 140)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(16, 141), (16, 142), (16, 143), (16, 144), (16, 145), (16,
    146), (16, 147), (16, 148), (16, 149), (16, 150), (16, 151), (16, 152), (16, 153), (16,
    154), (16, 155), (16, 156), (16, 157), (16, 158), (16, 159), (16, 160), (16, 161), (16,
    162), (16, 163), (16, 164), (16, 165), (16, 166), (16, 167), (16, 168), (16, 169), (16,
    170), (16, 171), (16, 255)]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(16, 256), (16, 257), (16, 259), (16, 260), (16, 262), (16,
    264), (16, 265), (16, 266), (16, 268), (16, 269), (16, 270), (16, 272), (16, 274), (16,
    275), (16, 276), (16, 278), (16, 279), (16, 281), (16, 282), (16, 284), (16, 285), (16,
    286), (16, 288), (16, 289), (16, 290), (16, 292), (16, 293), (16, 295), (16, 296), (16,
    297), (16, 299), (16, 300)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(16, 302), (16, 303), (16, 305), (16, 306), (16, 307), (16,
    309), (16, 310), (16, 311), (16, 313), (16, 314), (16, 316), (16, 317), (16, 318), (16,
    320), (16, 321), (16, 323), (16, 324), (16, 325), (16, 327), (16, 328), (16, 329), (16,
    331), (16, 332), (16, 333), (16, 335), (16, 336), (16, 337), (17, 17), (17, 19), (17, 25),
    (17, 27), (17, 37)]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(17, 38), (17, 39), (17, 41), (17, 42), (17, 43), (17, 45),
    (17, 46), (17, 47), (17, 48), (17, 49), (17, 50), (17, 51), (17, 54), (17, 55), (17, 56),
    (17, 57), (17, 60), (17, 61), (17, 62), (17, 63), (17, 65), (17, 66), (17, 67), (17, 69),
    (17, 70), (17, 71), (17, 72), (17, 74), (17, 75), (17, 77), (17, 78), (17, 79)]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(17, 80), (17, 81), (17, 83), (17, 84), (17, 85), (17, 87),
    (17, 88), (17, 89), (17, 90), (17, 91), (17, 92), (17, 93), (17, 94), (17, 95), (17, 96),
    (17, 97), (17, 98), (17, 99), (17, 100), (17, 101), (17, 102), (17, 103), (17, 104), (17,
    105), (17, 106), (17, 107), (17, 108), (17, 109), (17, 110), (17, 111), (17, 112), (17, 113)
    ]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(17, 114), (17, 115), (17, 116), (17, 117), (17, 118), (17,
    119), (17, 120), (17, 121), (17, 122), (17, 123), (17, 124), (17, 125), (17, 126), (17,
    127), (17, 128), (17, 129), (17, 130), (17, 131), (17, 132), (17, 133), (17, 134), (17,
    135), (17, 136), (17, 137), (17, 138), (17, 139), (17, 140), (17, 141), (17, 142), (17,
    143), (17, 144), (17, 145)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(17, 146), (17, 147), (17, 148), (17, 149), (17, 150), (17,
    151), (17, 152), (17, 153), (17, 154), (17, 155), (17, 156), (17, 157), (17, 158), (17,
    159), (17, 160), (17, 161), (17, 162), (17, 163), (17, 164), (17, 165), (17, 166), (17,
    167), (17, 168), (17, 169), (17, 170), (17, 171), (17, 255), (17, 256), (17, 257), (17,
    259), (17, 260), (17, 262)]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(17, 264), (17, 265), (17, 266), (17, 268), (17, 269), (17,
    270), (17, 272), (17, 274), (17, 275), (17, 276), (17, 278), (17, 279), (17, 281), (17,
    282), (17, 284), (17, 285), (17, 286), (17, 288), (17, 289), (17, 290), (17, 292), (17,
    293), (17, 295), (17, 296), (17, 297), (17, 299), (17, 300), (17, 302), (17, 303), (17,
    305), (17, 306), (17, 307)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(17, 309), (17, 310), (17, 311), (17, 313), (17, 314), (17,
    316), (17, 317), (17, 318), (17, 320), (17, 321), (17, 323), (17, 324), (17, 325), (17,
    327), (17, 328), (17, 329), (17, 331), (17, 332), (17, 333), (17, 335), (17, 336), (17,
    337), (37, 37), (37, 38), (37, 41), (37, 46), (37, 47), (37, 48), (37, 49), (37, 50), (37,
    51), (37, 60)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(37, 61), (37, 62), (37, 63), (37, 65), (37, 66), (37, 67),
    (37, 69), (37, 79), (37, 80), (37, 81), (37, 83), (37, 88), (37, 132), (37, 133), (37, 135),
    (37, 139), (37, 141), (37, 142), (37, 144), (37, 145), (37, 146), (37, 148), (37, 149), (37,
    161), (37, 162), (37, 164), (37, 165), (37, 170), (37, 295), (37, 296), (37, 302), (37, 305)
    ]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(37, 306), (37, 309), (37, 310), (37, 313), (37, 327), (37,
    328), (37, 331), (37, 336), (38, 38), (38, 39), (38, 41), (38, 42), (38, 43), (38, 45), (38,
    46), (38, 47), (38, 48), (38, 49), (38, 50), (38, 51), (38, 54), (38, 55), (38, 56), (38,
    57), (38, 60), (38, 61), (38, 62), (38, 63), (38, 65), (38, 66), (38, 67), (38, 69)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(38, 70), (38, 71), (38, 72), (38, 74), (38, 75), (38, 77),
    (38, 78), (38, 79), (38, 80), (38, 81), (38, 83), (38, 84), (38, 85), (38, 87), (38, 88),
    (38, 89), (38, 90), (38, 91), (38, 92), (38, 93), (38, 94), (38, 95), (38, 96), (38, 97),
    (38, 98), (38, 99), (38, 100), (38, 101), (38, 102), (38, 103), (38, 104), (38, 105)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(38, 106), (38, 107), (38, 108), (38, 109), (38, 110), (38,
    111), (38, 112), (38, 113), (38, 114), (38, 115), (38, 116), (38, 117), (38, 118), (38,
    119), (38, 120), (38, 121), (38, 122), (38, 123), (38, 124), (38, 125), (38, 126), (38,
    127), (38, 128), (38, 129), (38, 130), (38, 131), (38, 132), (38, 133), (38, 134), (38,
    135), (38, 136), (38, 137)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(38, 138), (38, 139), (38, 140), (38, 141), (38, 142), (38,
    143), (38, 144), (38, 145), (38, 146), (38, 147), (38, 148), (38, 149), (38, 150), (38,
    151), (38, 152), (38, 153), (38, 154), (38, 155), (38, 156), (38, 157), (38, 158), (38,
    159), (38, 160), (38, 161), (38, 162), (38, 163), (38, 164), (38, 165), (38, 166), (38,
    167), (38, 168), (38, 169)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(38, 170), (38, 171), (38, 255), (38, 256), (38, 257), (38,
    259), (38, 260), (38, 262), (38, 264), (38, 265), (38, 266), (38, 268), (38, 269), (38,
    270), (38, 272), (38, 274), (38, 275), (38, 276), (38, 278), (38, 279), (38, 281), (38,
    282), (38, 284), (38, 285), (38, 286), (38, 288), (38, 289), (38, 290), (38, 292), (38,
    293), (38, 295), (38, 296)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(38, 297), (38, 299), (38, 300), (38, 302), (38, 303), (38,
    305), (38, 306), (38, 307), (38, 309), (38, 310), (38, 311), (38, 313), (38, 314), (38,
    316), (38, 317), (38, 318), (38, 320), (38, 321), (38, 323), (38, 324), (38, 325), (38,
    327), (38, 328), (38, 329), (38, 331), (38, 332), (38, 333), (38, 335), (38, 336), (38,
    337), (41, 41), (41, 45)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(41, 46), (41, 47), (41, 48), (41, 49), (41, 50), (41, 51),
    (41, 54), (41, 55), (41, 56), (41, 57), (41, 60), (41, 61), (41, 62), (41, 63), (41, 65),
    (41, 66), (41, 67), (41, 69), (41, 70), (41, 71), (41, 72), (41, 74), (41, 75), (41, 77),
    (41, 78), (41, 79), (41, 80), (41, 81), (41, 83), (41, 84), (41, 85), (41, 87)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(41, 88), (41, 132), (41, 133), (41, 135), (41, 136), (41,
    138), (41, 139), (41, 141), (41, 142), (41, 144), (41, 145), (41, 146), (41, 148), (41,
    149), (41, 151), (41, 152), (41, 154), (41, 155), (41, 157), (41, 158), (41, 159), (41,
    161), (41, 162), (41, 164), (41, 165), (41, 166), (41, 168), (41, 169), (41, 170), (41,
    295), (41, 296), (41, 299)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(41, 302), (41, 305), (41, 306), (41, 309), (41, 310), (41,
    313), (41, 316), (41, 317), (41, 320), (41, 323), (41, 324), (41, 327), (41, 328), (41,
    331), (41, 332), (41, 335), (41, 336), (46, 46), (46, 47), (46, 48), (46, 49), (46, 50),
    (46, 51), (46, 60), (46, 61), (46, 62), (46, 63), (46, 65), (46, 66), (46, 67), (46, 69),
    (46, 79)]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(46, 80), (46, 81), (46, 83), (46, 88), (46, 89), (46, 90),
    (46, 91), (46, 92), (46, 93), (46, 94), (46, 95), (46, 96), (46, 103), (46, 104), (46, 105),
    (46, 106), (46, 107), (46, 108), (46, 109), (46, 110), (46, 111), (46, 112), (46, 122), (46,
    123), (46, 124), (46, 125), (46, 126), (46, 131), (46, 132), (46, 133), (46, 134), (46, 135)
    ]

/-- The flag-pair coordinate page beginning at representative 1696. -/
def points1696 : Array (ℕ × ℕ) := #[(46, 139), (46, 140), (46, 141), (46, 142), (46, 143), (46,
    144), (46, 145), (46, 146), (46, 147), (46, 148), (46, 149), (46, 150), (46, 161), (46,
    162), (46, 163), (46, 164), (46, 165), (46, 170), (46, 171), (46, 255), (46, 256), (46,
    257), (46, 262), (46, 264), (46, 265), (46, 266), (46, 268), (46, 269), (46, 270), (46,
    272), (46, 284), (46, 285)]

/-- The flag-pair coordinate page beginning at representative 1728. -/
def points1728 : Array (ℕ × ℕ) := #[(46, 286), (46, 288), (46, 293), (46, 295), (46, 296), (46,
    297), (46, 302), (46, 303), (46, 305), (46, 306), (46, 307), (46, 309), (46, 310), (46,
    311), (46, 313), (46, 314), (46, 327), (46, 328), (46, 329), (46, 331), (46, 336), (46,
    337), (47, 47), (47, 48), (47, 49), (47, 50), (47, 51), (47, 60), (47, 61), (47, 62), (47,
    63), (47, 65)]

/-- The flag-pair coordinate page beginning at representative 1760. -/
def points1760 : Array (ℕ × ℕ) := #[(47, 66), (47, 67), (47, 69), (47, 79), (47, 80), (47, 81),
    (47, 83), (47, 88), (47, 90), (47, 91), (47, 92), (47, 93), (47, 94), (47, 95), (47, 96),
    (47, 103), (47, 104), (47, 105), (47, 106), (47, 107), (47, 108), (47, 109), (47, 110), (47,
    111), (47, 112), (47, 122), (47, 123), (47, 124), (47, 125), (47, 126), (47, 131), (47, 132)
    ]

/-- The flag-pair coordinate page beginning at representative 1792. -/
def points1792 : Array (ℕ × ℕ) := #[(47, 133), (47, 134), (47, 135), (47, 139), (47, 140), (47,
    141), (47, 142), (47, 143), (47, 144), (47, 145), (47, 146), (47, 147), (47, 148), (47,
    149), (47, 150), (47, 161), (47, 162), (47, 163), (47, 164), (47, 165), (47, 170), (47,
    171), (47, 255), (47, 256), (47, 257), (47, 262), (47, 264), (47, 265), (47, 266), (47,
    268), (47, 269), (47, 270)]

/-- The flag-pair coordinate page beginning at representative 1824. -/
def points1824 : Array (ℕ × ℕ) := #[(47, 272), (47, 284), (47, 285), (47, 286), (47, 288), (47,
    293), (47, 295), (47, 296), (47, 297), (47, 302), (47, 303), (47, 305), (47, 306), (47,
    307), (47, 309), (47, 310), (47, 311), (47, 313), (47, 314), (47, 327), (47, 328), (47,
    329), (47, 331), (47, 336), (47, 337), (48, 48), (48, 49), (48, 50), (48, 51), (48, 54),
    (48, 55), (48, 56)]

/-- The flag-pair coordinate page beginning at representative 1856. -/
def points1856 : Array (ℕ × ℕ) := #[(48, 57), (48, 60), (48, 61), (48, 62), (48, 63), (48, 65),
    (48, 66), (48, 67), (48, 69), (48, 70), (48, 71), (48, 72), (48, 74), (48, 75), (48, 77),
    (48, 78), (48, 79), (48, 80), (48, 81), (48, 83), (48, 84), (48, 85), (48, 87), (48, 88),
    (48, 91), (48, 92), (48, 93), (48, 94), (48, 95), (48, 96), (48, 97), (48, 98)]

/-- The flag-pair coordinate page beginning at representative 1888. -/
def points1888 : Array (ℕ × ℕ) := #[(48, 99), (48, 100), (48, 101), (48, 102), (48, 103), (48,
    104), (48, 105), (48, 106), (48, 107), (48, 108), (48, 109), (48, 110), (48, 111), (48,
    112), (48, 113), (48, 114), (48, 115), (48, 116), (48, 117), (48, 118), (48, 119), (48,
    120), (48, 121), (48, 122), (48, 123), (48, 124), (48, 125), (48, 126), (48, 127), (48,
    128), (48, 129), (48, 130)]

/-- The flag-pair coordinate page beginning at representative 1920. -/
def points1920 : Array (ℕ × ℕ) := #[(48, 131), (48, 132), (48, 133), (48, 134), (48, 135), (48,
    136), (48, 137), (48, 138), (48, 139), (48, 140), (48, 141), (48, 142), (48, 143), (48,
    144), (48, 145), (48, 146), (48, 147), (48, 148), (48, 149), (48, 150), (48, 151), (48,
    152), (48, 153), (48, 154), (48, 155), (48, 156), (48, 157), (48, 158), (48, 159), (48,
    160), (48, 161), (48, 162)]

/-- The flag-pair coordinate page beginning at representative 1952. -/
def points1952 : Array (ℕ × ℕ) := #[(48, 163), (48, 164), (48, 165), (48, 166), (48, 167), (48,
    168), (48, 169), (48, 170), (48, 171), (48, 255), (48, 256), (48, 257), (48, 259), (48,
    260), (48, 262), (48, 264), (48, 265), (48, 266), (48, 268), (48, 269), (48, 270), (48,
    272), (48, 274), (48, 275), (48, 276), (48, 278), (48, 279), (48, 281), (48, 282), (48,
    284), (48, 285), (48, 286)]

/-- The flag-pair coordinate page beginning at representative 1984. -/
def points1984 : Array (ℕ × ℕ) := #[(48, 288), (48, 289), (48, 290), (48, 292), (48, 293), (48,
    295), (48, 296), (48, 297), (48, 299), (48, 300), (48, 302), (48, 303), (48, 305), (48,
    306), (48, 307), (48, 309), (48, 310), (48, 311), (48, 313), (48, 314), (48, 316), (48,
    317), (48, 318), (48, 320), (48, 321), (48, 323), (48, 324), (48, 325), (48, 327), (48,
    328), (48, 329), (48, 331)]

/-- The flag-pair coordinate page beginning at representative 2016. -/
def points2016 : Array (ℕ × ℕ) := #[(48, 332), (48, 333), (48, 335), (48, 336), (48, 337), (49,
    49), (49, 50), (49, 51), (49, 55), (49, 56), (49, 57), (49, 60), (49, 61), (49, 62), (49,
    63), (49, 65), (49, 66), (49, 67), (49, 69), (49, 70), (49, 71), (49, 72), (49, 74), (49,
    75), (49, 77), (49, 78), (49, 79), (49, 80), (49, 81), (49, 83), (49, 84), (49, 85)]

/-- The flag-pair coordinate page beginning at representative 2048. -/
def points2048 : Array (ℕ × ℕ) := #[(49, 87), (49, 88), (49, 91), (49, 92), (49, 94), (49, 95),
    (49, 96), (49, 97), (49, 98), (49, 100), (49, 101), (49, 102), (49, 103), (49, 104), (49,
    105), (49, 106), (49, 107), (49, 108), (49, 109), (49, 110), (49, 111), (49, 112), (49,
    113), (49, 114), (49, 115), (49, 116), (49, 117), (49, 118), (49, 119), (49, 120), (49,
    121), (49, 122)]

/-- The flag-pair coordinate page beginning at representative 2080. -/
def points2080 : Array (ℕ × ℕ) := #[(49, 123), (49, 124), (49, 125), (49, 126), (49, 127), (49,
    128), (49, 129), (49, 130), (49, 131), (49, 132), (49, 133), (49, 134), (49, 135), (49,
    136), (49, 137), (49, 138), (49, 139), (49, 140), (49, 141), (49, 142), (49, 143), (49,
    144), (49, 145), (49, 146), (49, 147), (49, 148), (49, 149), (49, 150), (49, 151), (49,
    152), (49, 153), (49, 154)]

/-- The flag-pair coordinate page beginning at representative 2112. -/
def points2112 : Array (ℕ × ℕ) := #[(49, 155), (49, 156), (49, 157), (49, 158), (49, 159), (49,
    160), (49, 161), (49, 162), (49, 163), (49, 164), (49, 165), (49, 166), (49, 167), (49,
    168), (49, 169), (49, 170), (49, 171), (49, 255), (49, 256), (49, 257), (49, 259), (49,
    260), (49, 262), (49, 264), (49, 265), (49, 266), (49, 268), (49, 269), (49, 270), (49,
    272), (49, 274), (49, 275)]

/-- The flag-pair coordinate page beginning at representative 2144. -/
def points2144 : Array (ℕ × ℕ) := #[(49, 276), (49, 278), (49, 279), (49, 281), (49, 282), (49,
    284), (49, 285), (49, 286), (49, 288), (49, 289), (49, 290), (49, 292), (49, 293), (49,
    295), (49, 296), (49, 297), (49, 299), (49, 300), (49, 302), (49, 303), (49, 305), (49,
    306), (49, 307), (49, 309), (49, 310), (49, 311), (49, 313), (49, 314), (49, 316), (49,
    317), (49, 318), (49, 320)]

/-- The flag-pair coordinate page beginning at representative 2176. -/
def points2176 : Array (ℕ × ℕ) := #[(49, 321), (49, 323), (49, 324), (49, 325), (49, 327), (49,
    328), (49, 329), (49, 331), (49, 332), (49, 333), (49, 335), (49, 336), (49, 337), (50, 50),
    (50, 51), (50, 52), (50, 53), (50, 56), (50, 57), (50, 58), (50, 59), (50, 60), (50, 61),
    (50, 62), (50, 63), (50, 64), (50, 65), (50, 66), (50, 67), (50, 68), (50, 69), (50, 70)]

/-- The flag-pair coordinate page beginning at representative 2208. -/
def points2208 : Array (ℕ × ℕ) := #[(50, 71), (50, 72), (50, 73), (50, 74), (50, 75), (50, 76),
    (50, 77), (50, 78), (50, 79), (50, 80), (50, 81), (50, 82), (50, 83), (50, 84), (50, 85),
    (50, 86), (50, 87), (50, 88), (50, 91), (50, 92), (50, 95), (50, 96), (50, 97), (50, 98),
    (50, 101), (50, 102), (50, 103), (50, 104), (50, 105), (50, 106), (50, 107), (50, 108)]

/-- The flag-pair coordinate page beginning at representative 2240. -/
def points2240 : Array (ℕ × ℕ) := #[(50, 109), (50, 110), (50, 111), (50, 112), (50, 113), (50,
    114), (50, 115), (50, 116), (50, 117), (50, 118), (50, 119), (50, 120), (50, 121), (50,
    122), (50, 123), (50, 124), (50, 125), (50, 126), (50, 127), (50, 128), (50, 129), (50,
    130), (50, 131), (50, 132), (50, 133), (50, 134), (50, 135), (50, 136), (50, 137), (50,
    138), (50, 139), (50, 140)]

/-- The flag-pair coordinate page beginning at representative 2272. -/
def points2272 : Array (ℕ × ℕ) := #[(50, 141), (50, 142), (50, 143), (50, 144), (50, 145), (50,
    146), (50, 147), (50, 148), (50, 149), (50, 150), (50, 151), (50, 152), (50, 153), (50,
    154), (50, 155), (50, 156), (50, 157), (50, 158), (50, 159), (50, 160), (50, 161), (50,
    162), (50, 163), (50, 164), (50, 165), (50, 166), (50, 167), (50, 168), (50, 169), (50,
    170), (50, 171), (50, 175)]

/-- The flag-pair coordinate page beginning at representative 2304. -/
def points2304 : Array (ℕ × ℕ) := #[(50, 176), (50, 177), (50, 181), (50, 182), (50, 183), (50,
    186), (50, 187), (50, 188), (50, 189), (50, 190), (50, 191), (50, 192), (50, 193), (50,
    194), (50, 195), (50, 196), (50, 197), (50, 198), (50, 199), (50, 200), (50, 201), (50,
    202), (50, 203), (50, 204), (50, 205), (50, 206), (50, 207), (50, 208), (50, 209), (50,
    210), (50, 211), (50, 212)]

/-- The flag-pair coordinate page beginning at representative 2336. -/
def points2336 : Array (ℕ × ℕ) := #[(50, 213), (50, 214), (50, 215), (50, 216), (50, 217), (50,
    218), (50, 219), (50, 220), (50, 221), (50, 222), (50, 223), (50, 224), (50, 225), (50,
    226), (50, 227), (50, 228), (50, 229), (50, 230), (50, 231), (50, 232), (50, 233), (50,
    234), (50, 235), (50, 236), (50, 237), (50, 238), (50, 239), (50, 240), (50, 241), (50,
    242), (50, 243), (50, 244)]

/-- The flag-pair coordinate page beginning at representative 2368. -/
def points2368 : Array (ℕ × ℕ) := #[(50, 245), (50, 246), (50, 247), (50, 248), (50, 249), (50,
    250), (50, 251), (50, 252), (50, 253), (50, 254), (50, 255), (50, 256), (50, 257), (50,
    258), (50, 259), (50, 260), (50, 261), (50, 262), (50, 263), (50, 264), (50, 265), (50,
    266), (50, 267), (50, 268), (50, 269), (50, 270), (50, 271), (50, 272), (50, 273), (50,
    274), (50, 275), (50, 276)]

/-- The flag-pair coordinate page beginning at representative 2400. -/
def points2400 : Array (ℕ × ℕ) := #[(50, 277), (50, 278), (50, 279), (50, 280), (50, 281), (50,
    282), (50, 283), (50, 284), (50, 285), (50, 286), (50, 287), (50, 288), (50, 289), (50,
    290), (50, 291), (50, 292), (50, 293), (50, 294), (50, 295), (50, 296), (50, 297), (50,
    298), (50, 299), (50, 300), (50, 301), (50, 302), (50, 303), (50, 304), (50, 305), (50,
    306), (50, 307), (50, 308)]

/-- The flag-pair coordinate page beginning at representative 2432. -/
def points2432 : Array (ℕ × ℕ) := #[(50, 309), (50, 310), (50, 311), (50, 312), (50, 313), (50,
    314), (50, 315), (50, 316), (50, 317), (50, 318), (50, 319), (50, 320), (50, 321), (50,
    322), (50, 323), (50, 324), (50, 325), (50, 326), (50, 327), (50, 328), (50, 329), (50,
    330), (50, 331), (50, 332), (50, 333), (50, 334), (50, 335), (50, 336), (50, 337), (50,
    338), (51, 51), (51, 53)]

/-- The flag-pair coordinate page beginning at representative 2464. -/
def points2464 : Array (ℕ × ℕ) := #[(51, 57), (51, 59), (51, 60), (51, 61), (51, 62), (51, 63),
    (51, 64), (51, 65), (51, 66), (51, 67), (51, 68), (51, 69), (51, 70), (51, 71), (51, 72),
    (51, 73), (51, 74), (51, 75), (51, 76), (51, 77), (51, 78), (51, 79), (51, 80), (51, 81),
    (51, 82), (51, 83), (51, 84), (51, 85), (51, 86), (51, 87), (51, 88), (51, 92)]

/-- The flag-pair coordinate page beginning at representative 2496. -/
def points2496 : Array (ℕ × ℕ) := #[(51, 96), (51, 98), (51, 102), (51, 103), (51, 104), (51,
    105), (51, 106), (51, 107), (51, 108), (51, 109), (51, 110), (51, 111), (51, 112), (51,
    113), (51, 114), (51, 115), (51, 116), (51, 117), (51, 118), (51, 119), (51, 120), (51,
    121), (51, 122), (51, 123), (51, 124), (51, 125), (51, 126), (51, 127), (51, 128), (51,
    129), (51, 130), (51, 131)]

/-- The flag-pair coordinate page beginning at representative 2528. -/
def points2528 : Array (ℕ × ℕ) := #[(51, 132), (51, 133), (51, 134), (51, 135), (51, 136), (51,
    137), (51, 138), (51, 139), (51, 140), (51, 141), (51, 142), (51, 143), (51, 144), (51,
    145), (51, 146), (51, 147), (51, 148), (51, 149), (51, 150), (51, 151), (51, 152), (51,
    153), (51, 154), (51, 155), (51, 156), (51, 157), (51, 158), (51, 159), (51, 160), (51,
    161), (51, 162), (51, 163)]

/-- The flag-pair coordinate page beginning at representative 2560. -/
def points2560 : Array (ℕ × ℕ) := #[(51, 164), (51, 165), (51, 166), (51, 167), (51, 168), (51,
    169), (51, 170), (51, 171), (51, 177), (51, 183), (51, 186), (51, 187), (51, 188), (51,
    189), (51, 190), (51, 191), (51, 192), (51, 193), (51, 194), (51, 195), (51, 196), (51,
    197), (51, 198), (51, 199), (51, 200), (51, 201), (51, 202), (51, 203), (51, 204), (51,
    205), (51, 206), (51, 207)]

/-- The flag-pair coordinate page beginning at representative 2592. -/
def points2592 : Array (ℕ × ℕ) := #[(51, 208), (51, 209), (51, 210), (51, 211), (51, 212), (51,
    213), (51, 214), (51, 215), (51, 216), (51, 217), (51, 218), (51, 219), (51, 220), (51,
    221), (51, 222), (51, 223), (51, 224), (51, 225), (51, 226), (51, 227), (51, 228), (51,
    229), (51, 230), (51, 231), (51, 232), (51, 233), (51, 234), (51, 235), (51, 236), (51,
    237), (51, 238), (51, 239)]

/-- The flag-pair coordinate page beginning at representative 2624. -/
def points2624 : Array (ℕ × ℕ) := #[(51, 240), (51, 241), (51, 242), (51, 243), (51, 244), (51,
    245), (51, 246), (51, 247), (51, 248), (51, 249), (51, 250), (51, 251), (51, 252), (51,
    253), (51, 254), (51, 255), (51, 256), (51, 257), (51, 258), (51, 259), (51, 260), (51,
    261), (51, 262), (51, 263), (51, 264), (51, 265), (51, 266), (51, 267), (51, 268), (51,
    269), (51, 270), (51, 271)]

/-- The flag-pair coordinate page beginning at representative 2656. -/
def points2656 : Array (ℕ × ℕ) := #[(51, 272), (51, 273), (51, 274), (51, 275), (51, 276), (51,
    277), (51, 278), (51, 279), (51, 280), (51, 281), (51, 282), (51, 283), (51, 284), (51,
    285), (51, 286), (51, 287), (51, 288), (51, 289), (51, 290), (51, 291), (51, 292), (51,
    293), (51, 294), (51, 295), (51, 296), (51, 297), (51, 298), (51, 299), (51, 300), (51,
    301), (51, 302), (51, 303)]

/-- The flag-pair coordinate page beginning at representative 2688. -/
def points2688 : Array (ℕ × ℕ) := #[(51, 304), (51, 305), (51, 306), (51, 307), (51, 308), (51,
    309), (51, 310), (51, 311), (51, 312), (51, 313), (51, 314), (51, 315), (51, 316), (51,
    317), (51, 318), (51, 319), (51, 320), (51, 321), (51, 322), (51, 323), (51, 324), (51,
    325), (51, 326), (51, 327), (51, 328), (51, 329), (51, 330), (51, 331), (51, 332), (51,
    333), (51, 334), (51, 335)]

/-- The flag-pair coordinate page beginning at representative 2720. -/
def points2720 : Array (ℕ × ℕ) := #[(51, 336), (51, 337), (51, 338), (60, 60), (60, 61), (60,
    62), (60, 63), (60, 65), (60, 66), (60, 67), (60, 69), (60, 79), (60, 80), (60, 81), (60,
    83), (60, 88), (60, 103), (60, 104), (60, 105), (60, 106), (60, 107), (60, 108), (60, 109),
    (60, 110), (60, 111), (60, 112), (60, 122), (60, 123), (60, 124), (60, 125), (60, 126), (60,
    131)]

/-- The flag-pair coordinate page beginning at representative 2752. -/
def points2752 : Array (ℕ × ℕ) := #[(60, 132), (60, 133), (60, 134), (60, 135), (60, 139), (60,
    140), (60, 141), (60, 142), (60, 143), (60, 144), (60, 145), (60, 146), (60, 147), (60,
    148), (60, 149), (60, 150), (60, 161), (60, 162), (60, 163), (60, 164), (60, 165), (60,
    170), (60, 171), (60, 255), (60, 256), (60, 257), (60, 262), (60, 264), (60, 265), (60,
    266), (60, 268), (60, 269)]

/-- The flag-pair coordinate page beginning at representative 2784. -/
def points2784 : Array (ℕ × ℕ) := #[(60, 270), (60, 272), (60, 284), (60, 285), (60, 286), (60,
    288), (60, 293), (60, 295), (60, 296), (60, 297), (60, 302), (60, 303), (60, 305), (60,
    306), (60, 307), (60, 309), (60, 310), (60, 311), (60, 313), (60, 314), (60, 327), (60,
    328), (60, 329), (60, 331), (60, 336), (60, 337), (61, 61), (61, 62), (61, 63), (61, 65),
    (61, 66), (61, 67)]

/-- The flag-pair coordinate page beginning at representative 2816. -/
def points2816 : Array (ℕ × ℕ) := #[(61, 69), (61, 70), (61, 71), (61, 72), (61, 74), (61, 75),
    (61, 77), (61, 78), (61, 79), (61, 80), (61, 81), (61, 83), (61, 84), (61, 85), (61, 87),
    (61, 88), (61, 104), (61, 105), (61, 106), (61, 107), (61, 108), (61, 109), (61, 110), (61,
    111), (61, 112), (61, 113), (61, 114), (61, 115), (61, 116), (61, 117), (61, 118), (61, 119)
    ]

/-- The flag-pair coordinate page beginning at representative 2848. -/
def points2848 : Array (ℕ × ℕ) := #[(61, 120), (61, 121), (61, 122), (61, 123), (61, 124), (61,
    125), (61, 126), (61, 127), (61, 128), (61, 129), (61, 130), (61, 131), (61, 132), (61,
    133), (61, 134), (61, 135), (61, 136), (61, 137), (61, 138), (61, 139), (61, 140), (61,
    141), (61, 142), (61, 143), (61, 144), (61, 145), (61, 146), (61, 147), (61, 148), (61,
    149), (61, 150), (61, 151)]

/-- The flag-pair coordinate page beginning at representative 2880. -/
def points2880 : Array (ℕ × ℕ) := #[(61, 152), (61, 153), (61, 154), (61, 155), (61, 156), (61,
    157), (61, 158), (61, 159), (61, 160), (61, 161), (61, 162), (61, 163), (61, 164), (61,
    165), (61, 166), (61, 167), (61, 168), (61, 169), (61, 170), (61, 171), (61, 255), (61,
    256), (61, 257), (61, 259), (61, 260), (61, 262), (61, 264), (61, 265), (61, 266), (61,
    268), (61, 269), (61, 270)]

/-- The flag-pair coordinate page beginning at representative 2912. -/
def points2912 : Array (ℕ × ℕ) := #[(61, 272), (61, 274), (61, 275), (61, 276), (61, 278), (61,
    279), (61, 281), (61, 282), (61, 284), (61, 285), (61, 286), (61, 288), (61, 289), (61,
    290), (61, 292), (61, 293), (61, 295), (61, 296), (61, 297), (61, 299), (61, 300), (61,
    302), (61, 303), (61, 305), (61, 306), (61, 307), (61, 309), (61, 310), (61, 311), (61,
    313), (61, 314), (61, 316)]

/-- The flag-pair coordinate page beginning at representative 2944. -/
def points2944 : Array (ℕ × ℕ) := #[(61, 317), (61, 318), (61, 320), (61, 321), (61, 323), (61,
    324), (61, 325), (61, 327), (61, 328), (61, 329), (61, 331), (61, 332), (61, 333), (61,
    335), (61, 336), (61, 337), (62, 62), (62, 63), (62, 65), (62, 66), (62, 67), (62, 69), (62,
    71), (62, 72), (62, 74), (62, 75), (62, 77), (62, 78), (62, 79), (62, 80), (62, 81), (62,
    83)]

/-- The flag-pair coordinate page beginning at representative 2976. -/
def points2976 : Array (ℕ × ℕ) := #[(62, 84), (62, 85), (62, 87), (62, 88), (62, 105), (62,
    106), (62, 107), (62, 108), (62, 109), (62, 110), (62, 111), (62, 112), (62, 114), (62,
    115), (62, 116), (62, 117), (62, 118), (62, 119), (62, 120), (62, 121), (62, 122), (62,
    123), (62, 124), (62, 125), (62, 126), (62, 127), (62, 128), (62, 129), (62, 130), (62,
    131), (62, 132), (62, 133)]

/-- The flag-pair coordinate page beginning at representative 3008. -/
def points3008 : Array (ℕ × ℕ) := #[(62, 134), (62, 135), (62, 136), (62, 137), (62, 138), (62,
    139), (62, 140), (62, 141), (62, 142), (62, 143), (62, 144), (62, 145), (62, 146), (62,
    147), (62, 148), (62, 149), (62, 150), (62, 151), (62, 152), (62, 153), (62, 154), (62,
    155), (62, 156), (62, 157), (62, 158), (62, 159), (62, 160), (62, 161), (62, 162), (62,
    163), (62, 164), (62, 165)]

/-- The flag-pair coordinate page beginning at representative 3040. -/
def points3040 : Array (ℕ × ℕ) := #[(62, 166), (62, 167), (62, 168), (62, 169), (62, 170), (62,
    171), (62, 255), (62, 256), (62, 257), (62, 259), (62, 260), (62, 262), (62, 264), (62,
    265), (62, 266), (62, 268), (62, 269), (62, 270), (62, 272), (62, 274), (62, 275), (62,
    276), (62, 278), (62, 279), (62, 281), (62, 282), (62, 284), (62, 285), (62, 286), (62,
    288), (62, 289), (62, 290)]

/-- The flag-pair coordinate page beginning at representative 3072. -/
def points3072 : Array (ℕ × ℕ) := #[(62, 292), (62, 293), (62, 295), (62, 296), (62, 297), (62,
    299), (62, 300), (62, 302), (62, 303), (62, 305), (62, 306), (62, 307), (62, 309), (62,
    310), (62, 311), (62, 313), (62, 314), (62, 316), (62, 317), (62, 318), (62, 320), (62,
    321), (62, 323), (62, 324), (62, 325), (62, 327), (62, 328), (62, 329), (62, 331), (62,
    332), (62, 333), (62, 335)]

/-- The flag-pair coordinate page beginning at representative 3104. -/
def points3104 : Array (ℕ × ℕ) := #[(62, 336), (62, 337), (63, 63), (63, 64), (63, 65), (63,
    66), (63, 67), (63, 68), (63, 69), (63, 71), (63, 72), (63, 73), (63, 75), (63, 76), (63,
    77), (63, 78), (63, 79), (63, 80), (63, 81), (63, 82), (63, 83), (63, 84), (63, 85), (63,
    86), (63, 87), (63, 88), (63, 105), (63, 107), (63, 108), (63, 109), (63, 110), (63, 111)]

/-- The flag-pair coordinate page beginning at representative 3136. -/
def points3136 : Array (ℕ × ℕ) := #[(63, 112), (63, 114), (63, 115), (63, 116), (63, 117), (63,
    119), (63, 120), (63, 121), (63, 122), (63, 123), (63, 124), (63, 125), (63, 126), (63,
    127), (63, 128), (63, 129), (63, 130), (63, 131), (63, 132), (63, 133), (63, 134), (63,
    135), (63, 136), (63, 137), (63, 138), (63, 139), (63, 140), (63, 141), (63, 142), (63,
    143), (63, 144), (63, 145)]

/-- The flag-pair coordinate page beginning at representative 3168. -/
def points3168 : Array (ℕ × ℕ) := #[(63, 146), (63, 147), (63, 148), (63, 149), (63, 150), (63,
    151), (63, 152), (63, 153), (63, 154), (63, 155), (63, 156), (63, 157), (63, 158), (63,
    159), (63, 160), (63, 161), (63, 162), (63, 163), (63, 164), (63, 165), (63, 166), (63,
    167), (63, 168), (63, 169), (63, 170), (63, 171), (63, 189), (63, 191), (63, 192), (63,
    193), (63, 194), (63, 195)]

/-- The flag-pair coordinate page beginning at representative 3200. -/
def points3200 : Array (ℕ × ℕ) := #[(63, 197), (63, 198), (63, 199), (63, 201), (63, 203), (63,
    204), (63, 205), (63, 206), (63, 207), (63, 208), (63, 209), (63, 210), (63, 211), (63,
    212), (63, 213), (63, 214), (63, 215), (63, 216), (63, 217), (63, 218), (63, 219), (63,
    220), (63, 221), (63, 222), (63, 223), (63, 224), (63, 225), (63, 226), (63, 227), (63,
    228), (63, 229), (63, 230)]

/-- The flag-pair coordinate page beginning at representative 3232. -/
def points3232 : Array (ℕ × ℕ) := #[(63, 231), (63, 232), (63, 233), (63, 234), (63, 235), (63,
    236), (63, 237), (63, 238), (63, 239), (63, 240), (63, 241), (63, 242), (63, 243), (63,
    244), (63, 245), (63, 246), (63, 247), (63, 248), (63, 249), (63, 250), (63, 251), (63,
    252), (63, 253), (63, 254), (63, 255), (63, 256), (63, 257), (63, 258), (63, 259), (63,
    260), (63, 261), (63, 262)]

/-- The flag-pair coordinate page beginning at representative 3264. -/
def points3264 : Array (ℕ × ℕ) := #[(63, 263), (63, 264), (63, 265), (63, 266), (63, 267), (63,
    268), (63, 269), (63, 270), (63, 271), (63, 272), (63, 273), (63, 274), (63, 275), (63,
    276), (63, 277), (63, 278), (63, 279), (63, 280), (63, 281), (63, 282), (63, 283), (63,
    284), (63, 285), (63, 286), (63, 287), (63, 288), (63, 289), (63, 290), (63, 291), (63,
    292), (63, 293), (63, 294)]

/-- The flag-pair coordinate page beginning at representative 3296. -/
def points3296 : Array (ℕ × ℕ) := #[(63, 295), (63, 296), (63, 297), (63, 298), (63, 299), (63,
    300), (63, 301), (63, 302), (63, 303), (63, 304), (63, 305), (63, 306), (63, 307), (63,
    308), (63, 309), (63, 310), (63, 311), (63, 312), (63, 313), (63, 314), (63, 315), (63,
    316), (63, 317), (63, 318), (63, 319), (63, 320), (63, 321), (63, 322), (63, 323), (63,
    324), (63, 325), (63, 326)]

/-- The flag-pair coordinate page beginning at representative 3328. -/
def points3328 : Array (ℕ × ℕ) := #[(63, 327), (63, 328), (63, 329), (63, 330), (63, 331), (63,
    332), (63, 333), (63, 334), (63, 335), (63, 336), (63, 337), (63, 338), (65, 65), (65, 66),
    (65, 67), (65, 69), (65, 71), (65, 72), (65, 77), (65, 78), (65, 79), (65, 80), (65, 81),
    (65, 83), (65, 84), (65, 85), (65, 87), (65, 88), (65, 108), (65, 109), (65, 110), (65, 111)
    ]

/-- The flag-pair coordinate page beginning at representative 3360. -/
def points3360 : Array (ℕ × ℕ) := #[(65, 112), (65, 114), (65, 115), (65, 116), (65, 120), (65,
    121), (65, 122), (65, 123), (65, 124), (65, 125), (65, 126), (65, 127), (65, 128), (65,
    129), (65, 130), (65, 131), (65, 132), (65, 133), (65, 134), (65, 135), (65, 136), (65,
    137), (65, 138), (65, 139), (65, 140), (65, 141), (65, 142), (65, 143), (65, 144), (65,
    145), (65, 146), (65, 147)]

/-- The flag-pair coordinate page beginning at representative 3392. -/
def points3392 : Array (ℕ × ℕ) := #[(65, 148), (65, 149), (65, 150), (65, 151), (65, 152), (65,
    153), (65, 154), (65, 155), (65, 156), (65, 157), (65, 158), (65, 159), (65, 160), (65,
    161), (65, 162), (65, 163), (65, 164), (65, 165), (65, 166), (65, 167), (65, 168), (65,
    169), (65, 170), (65, 171), (65, 255), (65, 256), (65, 257), (65, 259), (65, 260), (65,
    262), (65, 264), (65, 265)]

/-- The flag-pair coordinate page beginning at representative 3424. -/
def points3424 : Array (ℕ × ℕ) := #[(65, 266), (65, 268), (65, 269), (65, 270), (65, 272), (65,
    274), (65, 275), (65, 276), (65, 278), (65, 279), (65, 281), (65, 282), (65, 284), (65,
    285), (65, 286), (65, 288), (65, 289), (65, 290), (65, 292), (65, 293), (65, 295), (65,
    296), (65, 297), (65, 299), (65, 300), (65, 302), (65, 303), (65, 305), (65, 306), (65,
    307), (65, 309), (65, 310)]

/-- The flag-pair coordinate page beginning at representative 3456. -/
def points3456 : Array (ℕ × ℕ) := #[(65, 311), (65, 313), (65, 314), (65, 316), (65, 317), (65,
    318), (65, 320), (65, 321), (65, 323), (65, 324), (65, 325), (65, 327), (65, 328), (65,
    329), (65, 331), (65, 332), (65, 333), (65, 335), (65, 336), (65, 337), (66, 66), (66, 67),
    (66, 69), (66, 71), (66, 72), (66, 78), (66, 79), (66, 80), (66, 81), (66, 83), (66, 84),
    (66, 85)]

/-- The flag-pair coordinate page beginning at representative 3488. -/
def points3488 : Array (ℕ × ℕ) := #[(66, 87), (66, 88), (66, 109), (66, 110), (66, 111), (66,
    112), (66, 114), (66, 115), (66, 116), (66, 121), (66, 122), (66, 123), (66, 124), (66,
    125), (66, 126), (66, 127), (66, 128), (66, 129), (66, 130), (66, 131), (66, 132), (66,
    133), (66, 134), (66, 135), (66, 136), (66, 137), (66, 138), (66, 139), (66, 140), (66,
    141), (66, 142), (66, 143)]

/-- The flag-pair coordinate page beginning at representative 3520. -/
def points3520 : Array (ℕ × ℕ) := #[(66, 144), (66, 145), (66, 146), (66, 147), (66, 148), (66,
    149), (66, 150), (66, 151), (66, 152), (66, 153), (66, 154), (66, 155), (66, 156), (66,
    157), (66, 158), (66, 159), (66, 160), (66, 161), (66, 162), (66, 163), (66, 164), (66,
    165), (66, 166), (66, 167), (66, 168), (66, 169), (66, 170), (66, 171), (66, 255), (66,
    256), (66, 257), (66, 259)]

/-- The flag-pair coordinate page beginning at representative 3552. -/
def points3552 : Array (ℕ × ℕ) := #[(66, 260), (66, 262), (66, 264), (66, 265), (66, 266), (66,
    268), (66, 269), (66, 270), (66, 272), (66, 274), (66, 275), (66, 276), (66, 278), (66,
    279), (66, 281), (66, 282), (66, 284), (66, 285), (66, 286), (66, 288), (66, 289), (66,
    290), (66, 292), (66, 293), (66, 295), (66, 296), (66, 297), (66, 299), (66, 300), (66,
    302), (66, 303), (66, 305)]

/-- The flag-pair coordinate page beginning at representative 3584. -/
def points3584 : Array (ℕ × ℕ) := #[(66, 306), (66, 307), (66, 309), (66, 310), (66, 311), (66,
    313), (66, 314), (66, 316), (66, 317), (66, 318), (66, 320), (66, 321), (66, 323), (66,
    324), (66, 325), (66, 327), (66, 328), (66, 329), (66, 331), (66, 332), (66, 333), (66,
    335), (66, 336), (66, 337), (67, 67), (67, 68), (67, 69), (67, 72), (67, 73), (67, 78), (67,
    79), (67, 80)]

/-- The flag-pair coordinate page beginning at representative 3616. -/
def points3616 : Array (ℕ × ℕ) := #[(67, 81), (67, 82), (67, 83), (67, 84), (67, 85), (67, 86),
    (67, 87), (67, 88), (67, 109), (67, 111), (67, 112), (67, 114), (67, 116), (67, 121), (67,
    122), (67, 123), (67, 124), (67, 125), (67, 126), (67, 127), (67, 128), (67, 129), (67,
    130), (67, 131), (67, 132), (67, 133), (67, 134), (67, 135), (67, 136), (67, 137), (67,
    138), (67, 139)]

/-- The flag-pair coordinate page beginning at representative 3648. -/
def points3648 : Array (ℕ × ℕ) := #[(67, 140), (67, 141), (67, 142), (67, 143), (67, 144), (67,
    145), (67, 146), (67, 147), (67, 148), (67, 149), (67, 150), (67, 151), (67, 152), (67,
    153), (67, 154), (67, 155), (67, 156), (67, 157), (67, 158), (67, 159), (67, 160), (67,
    161), (67, 162), (67, 163), (67, 164), (67, 165), (67, 166), (67, 167), (67, 168), (67,
    169), (67, 170), (67, 171)]

/-- The flag-pair coordinate page beginning at representative 3680. -/
def points3680 : Array (ℕ × ℕ) := #[(67, 193), (67, 195), (67, 198), (67, 204), (67, 205), (67,
    206), (67, 207), (67, 208), (67, 209), (67, 210), (67, 211), (67, 212), (67, 213), (67,
    214), (67, 215), (67, 216), (67, 217), (67, 218), (67, 219), (67, 220), (67, 221), (67,
    222), (67, 223), (67, 224), (67, 225), (67, 226), (67, 227), (67, 228), (67, 229), (67,
    230), (67, 231), (67, 232)]

/-- The flag-pair coordinate page beginning at representative 3712. -/
def points3712 : Array (ℕ × ℕ) := #[(67, 233), (67, 234), (67, 235), (67, 236), (67, 237), (67,
    238), (67, 239), (67, 240), (67, 241), (67, 242), (67, 243), (67, 244), (67, 245), (67,
    246), (67, 247), (67, 248), (67, 249), (67, 250), (67, 251), (67, 252), (67, 253), (67,
    254), (67, 255), (67, 256), (67, 257), (67, 258), (67, 259), (67, 260), (67, 261), (67,
    262), (67, 263), (67, 264)]

/-- The flag-pair coordinate page beginning at representative 3744. -/
def points3744 : Array (ℕ × ℕ) := #[(67, 265), (67, 266), (67, 267), (67, 268), (67, 269), (67,
    270), (67, 271), (67, 272), (67, 273), (67, 274), (67, 275), (67, 276), (67, 277), (67,
    278), (67, 279), (67, 280), (67, 281), (67, 282), (67, 283), (67, 284), (67, 285), (67,
    286), (67, 287), (67, 288), (67, 289), (67, 290), (67, 291), (67, 292), (67, 293), (67,
    294), (67, 295), (67, 296)]

/-- The flag-pair coordinate page beginning at representative 3776. -/
def points3776 : Array (ℕ × ℕ) := #[(67, 297), (67, 298), (67, 299), (67, 300), (67, 301), (67,
    302), (67, 303), (67, 304), (67, 305), (67, 306), (67, 307), (67, 308), (67, 309), (67,
    310), (67, 311), (67, 312), (67, 313), (67, 314), (67, 315), (67, 316), (67, 317), (67,
    318), (67, 319), (67, 320), (67, 321), (67, 322), (67, 323), (67, 324), (67, 325), (67,
    326), (67, 327), (67, 328)]

/-- The flag-pair coordinate page beginning at representative 3808. -/
def points3808 : Array (ℕ × ℕ) := #[(67, 329), (67, 330), (67, 331), (67, 332), (67, 333), (67,
    334), (67, 335), (67, 336), (67, 337), (67, 338), (69, 69), (69, 78), (69, 79), (69, 80),
    (69, 81), (69, 83), (69, 84), (69, 85), (69, 87), (69, 88), (69, 112), (69, 121), (69, 122),
    (69, 123), (69, 124), (69, 125), (69, 126), (69, 127), (69, 128), (69, 129), (69, 130), (69,
    131)]

/-- The flag-pair coordinate page beginning at representative 3840. -/
def points3840 : Array (ℕ × ℕ) := #[(69, 132), (69, 133), (69, 134), (69, 135), (69, 136), (69,
    137), (69, 138), (69, 139), (69, 140), (69, 141), (69, 142), (69, 143), (69, 144), (69,
    145), (69, 146), (69, 147), (69, 148), (69, 149), (69, 150), (69, 151), (69, 152), (69,
    153), (69, 154), (69, 155), (69, 156), (69, 157), (69, 158), (69, 159), (69, 160), (69,
    161), (69, 162), (69, 163)]

/-- The flag-pair coordinate page beginning at representative 3872. -/
def points3872 : Array (ℕ × ℕ) := #[(69, 164), (69, 165), (69, 166), (69, 167), (69, 168), (69,
    169), (69, 170), (69, 171), (69, 255), (69, 256), (69, 257), (69, 259), (69, 260), (69,
    262), (69, 264), (69, 265), (69, 266), (69, 268), (69, 269), (69, 270), (69, 272), (69,
    274), (69, 275), (69, 276), (69, 278), (69, 279), (69, 281), (69, 282), (69, 284), (69,
    285), (69, 286), (69, 288)]

/-- The flag-pair coordinate page beginning at representative 3904. -/
def points3904 : Array (ℕ × ℕ) := #[(69, 289), (69, 290), (69, 292), (69, 293), (69, 295), (69,
    296), (69, 297), (69, 299), (69, 300), (69, 302), (69, 303), (69, 305), (69, 306), (69,
    307), (69, 309), (69, 310), (69, 311), (69, 313), (69, 314), (69, 316), (69, 317), (69,
    318), (69, 320), (69, 321), (69, 323), (69, 324), (69, 325), (69, 327), (69, 328), (69,
    329), (69, 331), (69, 332)]

/-- The flag-pair coordinate page beginning at representative 3936. -/
def points3936 : Array (ℕ × ℕ) := #[(69, 333), (69, 335), (69, 336), (69, 337), (79, 79), (79,
    80), (79, 81), (79, 83), (79, 88), (79, 122), (79, 123), (79, 124), (79, 125), (79, 126),
    (79, 131), (79, 132), (79, 133), (79, 134), (79, 135), (79, 139), (79, 140), (79, 141), (79,
    142), (79, 143), (79, 144), (79, 145), (79, 146), (79, 147), (79, 148), (79, 149), (79,
    150), (79, 161)]

/-- The flag-pair coordinate page beginning at representative 3968. -/
def points3968 : Array (ℕ × ℕ) := #[(79, 162), (79, 163), (79, 164), (79, 165), (79, 170), (79,
    171), (79, 255), (79, 256), (79, 257), (79, 262), (79, 264), (79, 265), (79, 266), (79,
    268), (79, 269), (79, 270), (79, 272), (79, 284), (79, 285), (79, 286), (79, 288), (79,
    293), (79, 295), (79, 296), (79, 297), (79, 302), (79, 303), (79, 305), (79, 306), (79,
    307), (79, 309), (79, 310)]

/-- The flag-pair coordinate page beginning at representative 4000. -/
def points4000 : Array (ℕ × ℕ) := #[(79, 311), (79, 313), (79, 314), (79, 327), (79, 328), (79,
    329), (79, 331), (79, 336), (79, 337), (80, 80), (80, 81), (80, 83), (80, 84), (80, 85),
    (80, 87), (80, 88), (80, 123), (80, 124), (80, 125), (80, 126), (80, 127), (80, 128), (80,
    129), (80, 130), (80, 131), (80, 132), (80, 133), (80, 134), (80, 135), (80, 136), (80,
    137), (80, 138)]

/-- The flag-pair coordinate page beginning at representative 4032. -/
def points4032 : Array (ℕ × ℕ) := #[(80, 139), (80, 140), (80, 141), (80, 142), (80, 143), (80,
    144), (80, 145), (80, 146), (80, 147), (80, 148), (80, 149), (80, 150), (80, 151), (80,
    152), (80, 153), (80, 154), (80, 155), (80, 156), (80, 157), (80, 158), (80, 159), (80,
    160), (80, 161), (80, 162), (80, 163), (80, 164), (80, 165), (80, 166), (80, 167), (80,
    168), (80, 169), (80, 170)]

/-- The flag-pair coordinate page beginning at representative 4064. -/
def points4064 : Array (ℕ × ℕ) := #[(80, 171), (80, 255), (80, 256), (80, 257), (80, 259), (80,
    260), (80, 262), (80, 264), (80, 265), (80, 266), (80, 268), (80, 269), (80, 270), (80,
    272), (80, 274), (80, 275), (80, 276), (80, 278), (80, 279), (80, 281), (80, 282), (80,
    284), (80, 285), (80, 286), (80, 288), (80, 289), (80, 290), (80, 292), (80, 293), (80,
    295), (80, 296), (80, 297)]

/-- The flag-pair coordinate page beginning at representative 4096. -/
def points4096 : Array (ℕ × ℕ) := #[(80, 299), (80, 300), (80, 302), (80, 303), (80, 305), (80,
    306), (80, 307), (80, 309), (80, 310), (80, 311), (80, 313), (80, 314), (80, 316), (80,
    317), (80, 318), (80, 320), (80, 321), (80, 323), (80, 324), (80, 325), (80, 327), (80,
    328), (80, 329), (80, 331), (80, 332), (80, 333), (80, 335), (80, 336), (80, 337), (81, 81),
    (81, 82), (81, 83)]

/-- The flag-pair coordinate page beginning at representative 4128. -/
def points4128 : Array (ℕ × ℕ) := #[(81, 85), (81, 86), (81, 87), (81, 88), (81, 123), (81,
    125), (81, 126), (81, 127), (81, 129), (81, 130), (81, 131), (81, 132), (81, 133), (81,
    134), (81, 135), (81, 136), (81, 137), (81, 138), (81, 139), (81, 140), (81, 141), (81,
    142), (81, 143), (81, 144), (81, 145), (81, 146), (81, 147), (81, 148), (81, 149), (81,
    150), (81, 151), (81, 152)]

/-- The flag-pair coordinate page beginning at representative 4160. -/
def points4160 : Array (ℕ × ℕ) := #[(81, 153), (81, 154), (81, 155), (81, 156), (81, 157), (81,
    158), (81, 159), (81, 160), (81, 161), (81, 162), (81, 163), (81, 164), (81, 165), (81,
    166), (81, 167), (81, 168), (81, 169), (81, 170), (81, 171), (81, 207), (81, 209), (81,
    211), (81, 213), (81, 214), (81, 215), (81, 216), (81, 217), (81, 218), (81, 219), (81,
    220), (81, 221), (81, 222)]

/-- The flag-pair coordinate page beginning at representative 4192. -/
def points4192 : Array (ℕ × ℕ) := #[(81, 223), (81, 224), (81, 225), (81, 226), (81, 227), (81,
    228), (81, 229), (81, 230), (81, 231), (81, 232), (81, 233), (81, 234), (81, 235), (81,
    236), (81, 237), (81, 238), (81, 239), (81, 240), (81, 241), (81, 242), (81, 243), (81,
    244), (81, 245), (81, 246), (81, 247), (81, 248), (81, 249), (81, 250), (81, 251), (81,
    252), (81, 253), (81, 254)]

/-- The flag-pair coordinate page beginning at representative 4224. -/
def points4224 : Array (ℕ × ℕ) := #[(81, 255), (81, 256), (81, 257), (81, 258), (81, 259), (81,
    260), (81, 261), (81, 262), (81, 263), (81, 264), (81, 265), (81, 266), (81, 267), (81,
    268), (81, 269), (81, 270), (81, 271), (81, 272), (81, 273), (81, 274), (81, 275), (81,
    276), (81, 277), (81, 278), (81, 279), (81, 280), (81, 281), (81, 282), (81, 283), (81,
    284), (81, 285), (81, 286)]

/-- The flag-pair coordinate page beginning at representative 4256. -/
def points4256 : Array (ℕ × ℕ) := #[(81, 287), (81, 288), (81, 289), (81, 290), (81, 291), (81,
    292), (81, 293), (81, 294), (81, 295), (81, 296), (81, 297), (81, 298), (81, 299), (81,
    300), (81, 301), (81, 302), (81, 303), (81, 304), (81, 305), (81, 306), (81, 307), (81,
    308), (81, 309), (81, 310), (81, 311), (81, 312), (81, 313), (81, 314), (81, 315), (81,
    316), (81, 317), (81, 318)]

/-- The flag-pair coordinate page beginning at representative 4288. -/
def points4288 : Array (ℕ × ℕ) := #[(81, 319), (81, 320), (81, 321), (81, 322), (81, 323), (81,
    324), (81, 325), (81, 326), (81, 327), (81, 328), (81, 329), (81, 330), (81, 331), (81,
    332), (81, 333), (81, 334), (81, 335), (81, 336), (81, 337), (81, 338), (83, 83), (83, 87),
    (83, 88), (83, 126), (83, 130), (83, 131), (83, 132), (83, 133), (83, 134), (83, 135), (83,
    136), (83, 137)]

/-- The flag-pair coordinate page beginning at representative 4320. -/
def points4320 : Array (ℕ × ℕ) := #[(83, 138), (83, 139), (83, 140), (83, 141), (83, 142), (83,
    143), (83, 144), (83, 145), (83, 146), (83, 147), (83, 148), (83, 149), (83, 150), (83,
    151), (83, 152), (83, 153), (83, 154), (83, 155), (83, 156), (83, 157), (83, 158), (83,
    159), (83, 160), (83, 161), (83, 162), (83, 163), (83, 164), (83, 165), (83, 166), (83,
    167), (83, 168), (83, 169)]

/-- The flag-pair coordinate page beginning at representative 4352. -/
def points4352 : Array (ℕ × ℕ) := #[(83, 170), (83, 171), (83, 255), (83, 256), (83, 257), (83,
    259), (83, 260), (83, 262), (83, 264), (83, 265), (83, 266), (83, 268), (83, 269), (83,
    270), (83, 272), (83, 274), (83, 275), (83, 276), (83, 278), (83, 279), (83, 281), (83,
    282), (83, 284), (83, 285), (83, 286), (83, 288), (83, 289), (83, 290), (83, 292), (83,
    293), (83, 295), (83, 296)]

/-- The flag-pair coordinate page beginning at representative 4384. -/
def points4384 : Array (ℕ × ℕ) := #[(83, 297), (83, 299), (83, 300), (83, 302), (83, 303), (83,
    305), (83, 306), (83, 307), (83, 309), (83, 310), (83, 311), (83, 313), (83, 314), (83,
    316), (83, 317), (83, 318), (83, 320), (83, 321), (83, 323), (83, 324), (83, 325), (83,
    327), (83, 328), (83, 329), (83, 331), (83, 332), (83, 333), (83, 335), (83, 336), (83,
    337), (88, 88), (88, 131)]

/-- The flag-pair coordinate page beginning at representative 4416. -/
def points4416 : Array (ℕ × ℕ) := #[(88, 132), (88, 133), (88, 134), (88, 135), (88, 139), (88,
    140), (88, 141), (88, 142), (88, 143), (88, 144), (88, 145), (88, 146), (88, 147), (88,
    148), (88, 149), (88, 150), (88, 161), (88, 162), (88, 163), (88, 164), (88, 165), (88,
    170), (88, 171), (88, 255), (88, 256), (88, 257), (88, 262), (88, 264), (88, 265), (88,
    266), (88, 268), (88, 269)]

/-- The flag-pair coordinate page beginning at representative 4448. -/
def points4448 : Array (ℕ × ℕ) := #[(88, 270), (88, 272), (88, 284), (88, 285), (88, 286), (88,
    288), (88, 293), (88, 295), (88, 296), (88, 297), (88, 302), (88, 303), (88, 305), (88,
    306), (88, 307), (88, 309), (88, 310), (88, 311), (88, 313), (88, 314), (88, 327), (88,
    328), (88, 329), (88, 331), (88, 336), (88, 337), (132, 132), (132, 133), (132, 135), (132,
    139), (132, 141), (132, 142)]

/-- The flag-pair coordinate page beginning at representative 4480. -/
def points4480 : Array (ℕ × ℕ) := #[(132, 144), (132, 145), (132, 146), (132, 148), (132, 149),
    (132, 161), (132, 162), (132, 164), (132, 165), (132, 170), (132, 215), (132, 216), (132,
    217), (132, 218), (132, 222), (132, 223), (132, 224), (132, 225), (132, 226), (132, 227),
    (132, 228), (132, 229), (132, 230), (132, 231), (132, 232), (132, 233), (132, 244), (132,
    245), (132, 246), (132, 247), (132, 248), (132, 253)]

/-- The flag-pair coordinate page beginning at representative 4512. -/
def points4512 : Array (ℕ × ℕ) := #[(132, 254), (132, 295), (132, 296), (132, 298), (132, 302),
    (132, 304), (132, 305), (132, 306), (132, 308), (132, 309), (132, 310), (132, 312), (132,
    313), (132, 315), (132, 327), (132, 328), (132, 330), (132, 331), (132, 336), (132, 338),
    (133, 133), (133, 134), (133, 135), (133, 136), (133, 137), (133, 138), (133, 139), (133,
    140), (133, 141), (133, 142), (133, 143), (133, 144)]

/-- The flag-pair coordinate page beginning at representative 4544. -/
def points4544 : Array (ℕ × ℕ) := #[(133, 145), (133, 146), (133, 147), (133, 148), (133, 149),
    (133, 150), (133, 151), (133, 152), (133, 153), (133, 154), (133, 155), (133, 156), (133,
    157), (133, 158), (133, 159), (133, 160), (133, 161), (133, 162), (133, 163), (133, 164),
    (133, 165), (133, 166), (133, 167), (133, 168), (133, 169), (133, 170), (133, 171), (133,
    216), (133, 217), (133, 218), (133, 219), (133, 220)]

/-- The flag-pair coordinate page beginning at representative 4576. -/
def points4576 : Array (ℕ × ℕ) := #[(133, 221), (133, 222), (133, 223), (133, 224), (133, 225),
    (133, 226), (133, 227), (133, 228), (133, 229), (133, 230), (133, 231), (133, 232), (133,
    233), (133, 234), (133, 235), (133, 236), (133, 237), (133, 238), (133, 239), (133, 240),
    (133, 241), (133, 242), (133, 243), (133, 244), (133, 245), (133, 246), (133, 247), (133,
    248), (133, 249), (133, 250), (133, 251), (133, 252)]

/-- The flag-pair coordinate page beginning at representative 4608. -/
def points4608 : Array (ℕ × ℕ) := #[(133, 253), (133, 254), (133, 256), (133, 258), (133, 259),
    (133, 261), (133, 262), (133, 263), (133, 264), (133, 265), (133, 266), (133, 267), (133,
    268), (133, 269), (133, 270), (133, 271), (133, 272), (133, 273), (133, 274), (133, 275),
    (133, 276), (133, 277), (133, 278), (133, 279), (133, 280), (133, 281), (133, 282), (133,
    283), (133, 284), (133, 285), (133, 286), (133, 287)]

/-- The flag-pair coordinate page beginning at representative 4640. -/
def points4640 : Array (ℕ × ℕ) := #[(133, 288), (133, 289), (133, 290), (133, 291), (133, 292),
    (133, 293), (133, 294), (133, 295), (133, 296), (133, 297), (133, 298), (133, 299), (133,
    300), (133, 301), (133, 302), (133, 303), (133, 304), (133, 305), (133, 306), (133, 307),
    (133, 308), (133, 309), (133, 310), (133, 311), (133, 312), (133, 313), (133, 314), (133,
    315), (133, 316), (133, 317), (133, 318), (133, 319)]

/-- The flag-pair coordinate page beginning at representative 4672. -/
def points4672 : Array (ℕ × ℕ) := #[(133, 320), (133, 321), (133, 322), (133, 323), (133, 324),
    (133, 325), (133, 326), (133, 327), (133, 328), (133, 329), (133, 330), (133, 331), (133,
    332), (133, 333), (133, 334), (133, 335), (133, 336), (133, 337), (133, 338), (135, 135),
    (135, 138), (135, 139), (135, 141), (135, 142), (135, 144), (135, 145), (135, 146), (135,
    148), (135, 149), (135, 151), (135, 152), (135, 154)]

/-- The flag-pair coordinate page beginning at representative 4704. -/
def points4704 : Array (ℕ × ℕ) := #[(135, 155), (135, 157), (135, 158), (135, 159), (135, 161),
    (135, 162), (135, 164), (135, 165), (135, 166), (135, 168), (135, 169), (135, 170), (135,
    217), (135, 220), (135, 222), (135, 223), (135, 224), (135, 225), (135, 226), (135, 227),
    (135, 228), (135, 229), (135, 230), (135, 231), (135, 232), (135, 233), (135, 234), (135,
    235), (135, 236), (135, 237), (135, 238), (135, 239)]

/-- The flag-pair coordinate page beginning at representative 4736. -/
def points4736 : Array (ℕ × ℕ) := #[(135, 240), (135, 241), (135, 242), (135, 243), (135, 244),
    (135, 245), (135, 246), (135, 247), (135, 248), (135, 249), (135, 250), (135, 251), (135,
    252), (135, 253), (135, 254), (135, 295), (135, 296), (135, 298), (135, 299), (135, 301),
    (135, 302), (135, 304), (135, 305), (135, 306), (135, 308), (135, 309), (135, 310), (135,
    312), (135, 313), (135, 315), (135, 316), (135, 317)]

/-- The flag-pair coordinate page beginning at representative 4768. -/
def points4768 : Array (ℕ × ℕ) := #[(135, 319), (135, 320), (135, 322), (135, 323), (135, 324),
    (135, 326), (135, 327), (135, 328), (135, 330), (135, 331), (135, 332), (135, 334), (135,
    335), (135, 336), (135, 338), (139, 139), (139, 140), (139, 141), (139, 142), (139, 143),
    (139, 144), (139, 145), (139, 146), (139, 147), (139, 148), (139, 149), (139, 150), (139,
    161), (139, 162), (139, 163), (139, 164), (139, 165)]

/-- The flag-pair coordinate page beginning at representative 4800. -/
def points4800 : Array (ℕ × ℕ) := #[(139, 170), (139, 171), (139, 222), (139, 223), (139, 224),
    (139, 225), (139, 226), (139, 227), (139, 228), (139, 229), (139, 230), (139, 231), (139,
    232), (139, 233), (139, 244), (139, 245), (139, 246), (139, 247), (139, 248), (139, 253),
    (139, 254), (139, 263), (139, 264), (139, 265), (139, 266), (139, 267), (139, 268), (139,
    269), (139, 270), (139, 271), (139, 272), (139, 273)]

/-- The flag-pair coordinate page beginning at representative 4832. -/
def points4832 : Array (ℕ × ℕ) := #[(139, 284), (139, 285), (139, 286), (139, 287), (139, 288),
    (139, 293), (139, 294), (139, 295), (139, 296), (139, 297), (139, 298), (139, 302), (139,
    303), (139, 304), (139, 305), (139, 306), (139, 307), (139, 308), (139, 309), (139, 310),
    (139, 311), (139, 312), (139, 313), (139, 314), (139, 315), (139, 327), (139, 328), (139,
    329), (139, 330), (139, 331), (139, 336), (139, 337)]

/-- The flag-pair coordinate page beginning at representative 4864. -/
def points4864 : Array (ℕ × ℕ) := #[(139, 338), (141, 141), (141, 142), (141, 144), (141, 145),
    (141, 146), (141, 148), (141, 149), (141, 151), (141, 152), (141, 154), (141, 155), (141,
    157), (141, 158), (141, 159), (141, 161), (141, 162), (141, 164), (141, 165), (141, 166),
    (141, 168), (141, 169), (141, 170), (141, 224), (141, 225), (141, 226), (141, 227), (141,
    228), (141, 229), (141, 230), (141, 231), (141, 232)]

/-- The flag-pair coordinate page beginning at representative 4896. -/
def points4896 : Array (ℕ × ℕ) := #[(141, 233), (141, 234), (141, 235), (141, 236), (141, 237),
    (141, 238), (141, 239), (141, 240), (141, 241), (141, 242), (141, 243), (141, 244), (141,
    245), (141, 246), (141, 247), (141, 248), (141, 249), (141, 250), (141, 251), (141, 252),
    (141, 253), (141, 254), (141, 295), (141, 296), (141, 298), (141, 299), (141, 301), (141,
    302), (141, 304), (141, 305), (141, 306), (141, 308)]

/-- The flag-pair coordinate page beginning at representative 4928. -/
def points4928 : Array (ℕ × ℕ) := #[(141, 309), (141, 310), (141, 312), (141, 313), (141, 315),
    (141, 316), (141, 317), (141, 319), (141, 320), (141, 322), (141, 323), (141, 324), (141,
    326), (141, 327), (141, 328), (141, 330), (141, 331), (141, 332), (141, 334), (141, 335),
    (141, 336), (141, 338), (142, 142), (142, 143), (142, 144), (142, 145), (142, 146), (142,
    147), (142, 148), (142, 149), (142, 150), (142, 152)]

/-- The flag-pair coordinate page beginning at representative 4960. -/
def points4960 : Array (ℕ × ℕ) := #[(142, 153), (142, 154), (142, 155), (142, 156), (142, 157),
    (142, 158), (142, 159), (142, 160), (142, 161), (142, 162), (142, 163), (142, 164), (142,
    165), (142, 166), (142, 167), (142, 168), (142, 169), (142, 170), (142, 171), (142, 225),
    (142, 226), (142, 227), (142, 228), (142, 229), (142, 230), (142, 231), (142, 232), (142,
    233), (142, 235), (142, 236), (142, 237), (142, 238)]

/-- The flag-pair coordinate page beginning at representative 4992. -/
def points4992 : Array (ℕ × ℕ) := #[(142, 239), (142, 240), (142, 241), (142, 242), (142, 243),
    (142, 244), (142, 245), (142, 246), (142, 247), (142, 248), (142, 249), (142, 250), (142,
    251), (142, 252), (142, 253), (142, 254), (142, 265), (142, 267), (142, 268), (142, 269),
    (142, 270), (142, 271), (142, 272), (142, 273), (142, 275), (142, 276), (142, 277), (142,
    278), (142, 280), (142, 281), (142, 282), (142, 283)]

/-- The flag-pair coordinate page beginning at representative 5024. -/
def points5024 : Array (ℕ × ℕ) := #[(142, 284), (142, 285), (142, 286), (142, 287), (142, 288),
    (142, 289), (142, 290), (142, 291), (142, 292), (142, 293), (142, 294), (142, 295), (142,
    296), (142, 297), (142, 298), (142, 299), (142, 300), (142, 301), (142, 302), (142, 303),
    (142, 304), (142, 305), (142, 306), (142, 307), (142, 308), (142, 309), (142, 310), (142,
    311), (142, 312), (142, 313), (142, 314), (142, 315)]

/-- The flag-pair coordinate page beginning at representative 5056. -/
def points5056 : Array (ℕ × ℕ) := #[(142, 316), (142, 317), (142, 318), (142, 319), (142, 320),
    (142, 321), (142, 322), (142, 323), (142, 324), (142, 325), (142, 326), (142, 327), (142,
    328), (142, 329), (142, 330), (142, 331), (142, 332), (142, 333), (142, 334), (142, 335),
    (142, 336), (142, 337), (142, 338), (144, 144), (144, 145), (144, 146), (144, 148), (144,
    149), (144, 152), (144, 154), (144, 157), (144, 158)]

/-- The flag-pair coordinate page beginning at representative 5088. -/
def points5088 : Array (ℕ × ℕ) := #[(144, 159), (144, 161), (144, 162), (144, 164), (144, 165),
    (144, 166), (144, 168), (144, 169), (144, 170), (144, 226), (144, 228), (144, 229), (144,
    230), (144, 231), (144, 232), (144, 233), (144, 235), (144, 236), (144, 237), (144, 239),
    (144, 241), (144, 242), (144, 243), (144, 244), (144, 245), (144, 246), (144, 247), (144,
    248), (144, 249), (144, 250), (144, 251), (144, 252)]

/-- The flag-pair coordinate page beginning at representative 5120. -/
def points5120 : Array (ℕ × ℕ) := #[(144, 253), (144, 254), (144, 295), (144, 296), (144, 298),
    (144, 299), (144, 301), (144, 302), (144, 304), (144, 305), (144, 306), (144, 308), (144,
    309), (144, 310), (144, 312), (144, 313), (144, 315), (144, 316), (144, 317), (144, 319),
    (144, 320), (144, 322), (144, 323), (144, 324), (144, 326), (144, 327), (144, 328), (144,
    330), (144, 331), (144, 332), (144, 334), (144, 335)]

/-- The flag-pair coordinate page beginning at representative 5152. -/
def points5152 : Array (ℕ × ℕ) := #[(144, 336), (144, 338), (145, 145), (145, 146), (145, 148),
    (145, 149), (145, 152), (145, 154), (145, 158), (145, 159), (145, 161), (145, 162), (145,
    164), (145, 165), (145, 166), (145, 168), (145, 169), (145, 170), (145, 228), (145, 229),
    (145, 230), (145, 231), (145, 232), (145, 233), (145, 235), (145, 236), (145, 237), (145,
    241), (145, 242), (145, 243), (145, 244), (145, 245)]

/-- The flag-pair coordinate page beginning at representative 5184. -/
def points5184 : Array (ℕ × ℕ) := #[(145, 246), (145, 247), (145, 248), (145, 249), (145, 250),
    (145, 251), (145, 252), (145, 253), (145, 254), (145, 295), (145, 296), (145, 298), (145,
    299), (145, 301), (145, 302), (145, 304), (145, 305), (145, 306), (145, 308), (145, 309),
    (145, 310), (145, 312), (145, 313), (145, 315), (145, 316), (145, 317), (145, 319), (145,
    320), (145, 322), (145, 323), (145, 324), (145, 326)]

/-- The flag-pair coordinate page beginning at representative 5216. -/
def points5216 : Array (ℕ × ℕ) := #[(145, 327), (145, 328), (145, 330), (145, 331), (145, 332),
    (145, 334), (145, 335), (145, 336), (145, 338), (146, 146), (146, 147), (146, 148), (146,
    149), (146, 150), (146, 152), (146, 153), (146, 154), (146, 159), (146, 160), (146, 161),
    (146, 162), (146, 163), (146, 164), (146, 165), (146, 166), (146, 167), (146, 168), (146,
    169), (146, 170), (146, 171), (146, 229), (146, 230)]

/-- The flag-pair coordinate page beginning at representative 5248. -/
def points5248 : Array (ℕ × ℕ) := #[(146, 231), (146, 232), (146, 233), (146, 235), (146, 236),
    (146, 237), (146, 242), (146, 243), (146, 244), (146, 245), (146, 246), (146, 247), (146,
    248), (146, 249), (146, 250), (146, 251), (146, 252), (146, 253), (146, 254), (146, 269),
    (146, 271), (146, 272), (146, 273), (146, 275), (146, 277), (146, 282), (146, 283), (146,
    284), (146, 285), (146, 286), (146, 287), (146, 288)]

/-- The flag-pair coordinate page beginning at representative 5280. -/
def points5280 : Array (ℕ × ℕ) := #[(146, 289), (146, 290), (146, 291), (146, 292), (146, 293),
    (146, 294), (146, 295), (146, 296), (146, 297), (146, 298), (146, 299), (146, 300), (146,
    301), (146, 302), (146, 303), (146, 304), (146, 305), (146, 306), (146, 307), (146, 308),
    (146, 309), (146, 310), (146, 311), (146, 312), (146, 313), (146, 314), (146, 315), (146,
    316), (146, 317), (146, 318), (146, 319), (146, 320)]

/-- The flag-pair coordinate page beginning at representative 5312. -/
def points5312 : Array (ℕ × ℕ) := #[(146, 321), (146, 322), (146, 323), (146, 324), (146, 325),
    (146, 326), (146, 327), (146, 328), (146, 329), (146, 330), (146, 331), (146, 332), (146,
    333), (146, 334), (146, 335), (146, 336), (146, 337), (146, 338), (148, 148), (148, 149),
    (148, 154), (148, 159), (148, 161), (148, 162), (148, 164), (148, 165), (148, 166), (148,
    168), (148, 169), (148, 170), (148, 230), (148, 232)]

/-- The flag-pair coordinate page beginning at representative 5344. -/
def points5344 : Array (ℕ × ℕ) := #[(148, 233), (148, 236), (148, 242), (148, 243), (148, 244),
    (148, 245), (148, 246), (148, 247), (148, 248), (148, 249), (148, 250), (148, 251), (148,
    252), (148, 253), (148, 254), (148, 295), (148, 296), (148, 298), (148, 299), (148, 301),
    (148, 302), (148, 304), (148, 305), (148, 306), (148, 308), (148, 309), (148, 310), (148,
    312), (148, 313), (148, 315), (148, 316), (148, 317)]

/-- The flag-pair coordinate page beginning at representative 5376. -/
def points5376 : Array (ℕ × ℕ) := #[(148, 319), (148, 320), (148, 322), (148, 323), (148, 324),
    (148, 326), (148, 327), (148, 328), (148, 330), (148, 331), (148, 332), (148, 334), (148,
    335), (148, 336), (148, 338), (149, 149), (149, 150), (149, 159), (149, 160), (149, 161),
    (149, 162), (149, 163), (149, 164), (149, 165), (149, 166), (149, 167), (149, 168), (149,
    169), (149, 170), (149, 171), (149, 232), (149, 233)]

/-- The flag-pair coordinate page beginning at representative 5408. -/
def points5408 : Array (ℕ × ℕ) := #[(149, 242), (149, 243), (149, 244), (149, 245), (149, 246),
    (149, 247), (149, 248), (149, 249), (149, 250), (149, 251), (149, 252), (149, 253), (149,
    254), (149, 273), (149, 283), (149, 284), (149, 285), (149, 286), (149, 287), (149, 288),
    (149, 289), (149, 290), (149, 291), (149, 292), (149, 293), (149, 294), (149, 295), (149,
    296), (149, 297), (149, 298), (149, 299), (149, 300)]

/-- The flag-pair coordinate page beginning at representative 5440. -/
def points5440 : Array (ℕ × ℕ) := #[(149, 301), (149, 302), (149, 303), (149, 304), (149, 305),
    (149, 306), (149, 307), (149, 308), (149, 309), (149, 310), (149, 311), (149, 312), (149,
    313), (149, 314), (149, 315), (149, 316), (149, 317), (149, 318), (149, 319), (149, 320),
    (149, 321), (149, 322), (149, 323), (149, 324), (149, 325), (149, 326), (149, 327), (149,
    328), (149, 329), (149, 330), (149, 331), (149, 332)]

/-- The flag-pair coordinate page beginning at representative 5472. -/
def points5472 : Array (ℕ × ℕ) := #[(149, 333), (149, 334), (149, 335), (149, 336), (149, 337),
    (149, 338), (161, 161), (161, 162), (161, 164), (161, 165), (161, 170), (161, 244), (161,
    245), (161, 246), (161, 247), (161, 248), (161, 253), (161, 254), (161, 295), (161, 296),
    (161, 298), (161, 302), (161, 304), (161, 305), (161, 306), (161, 308), (161, 309), (161,
    310), (161, 312), (161, 313), (161, 315), (161, 327)]

/-- The flag-pair coordinate page beginning at representative 5504. -/
def points5504 : Array (ℕ × ℕ) := #[(161, 328), (161, 330), (161, 331), (161, 336), (161, 338),
    (162, 162), (162, 163), (162, 164), (162, 165), (162, 166), (162, 167), (162, 168), (162,
    169), (162, 170), (162, 171), (162, 245), (162, 246), (162, 247), (162, 248), (162, 249),
    (162, 250), (162, 251), (162, 252), (162, 253), (162, 254), (162, 285), (162, 287), (162,
    288), (162, 289), (162, 291), (162, 292), (162, 293)]

/-- The flag-pair coordinate page beginning at representative 5536. -/
def points5536 : Array (ℕ × ℕ) := #[(162, 294), (162, 295), (162, 296), (162, 297), (162, 298),
    (162, 299), (162, 300), (162, 301), (162, 302), (162, 303), (162, 304), (162, 305), (162,
    306), (162, 307), (162, 308), (162, 309), (162, 310), (162, 311), (162, 312), (162, 313),
    (162, 314), (162, 315), (162, 316), (162, 317), (162, 318), (162, 319), (162, 320), (162,
    321), (162, 322), (162, 323), (162, 324), (162, 325)]

/-- The flag-pair coordinate page beginning at representative 5568. -/
def points5568 : Array (ℕ × ℕ) := #[(162, 326), (162, 327), (162, 328), (162, 329), (162, 330),
    (162, 331), (162, 332), (162, 333), (162, 334), (162, 335), (162, 336), (162, 337), (162,
    338), (164, 164), (164, 165), (164, 168), (164, 169), (164, 170), (164, 246), (164, 248),
    (164, 250), (164, 252), (164, 253), (164, 254), (164, 295), (164, 296), (164, 298), (164,
    299), (164, 301), (164, 302), (164, 304), (164, 305)]

/-- The flag-pair coordinate page beginning at representative 5600. -/
def points5600 : Array (ℕ × ℕ) := #[(164, 306), (164, 308), (164, 309), (164, 310), (164, 312),
    (164, 313), (164, 315), (164, 316), (164, 317), (164, 319), (164, 320), (164, 322), (164,
    323), (164, 324), (164, 326), (164, 327), (164, 328), (164, 330), (164, 331), (164, 332),
    (164, 334), (164, 335), (164, 336), (164, 338), (165, 165), (165, 169), (165, 170), (165,
    248), (165, 252), (165, 253), (165, 254), (165, 295)]

/-- The flag-pair coordinate page beginning at representative 5632. -/
def points5632 : Array (ℕ × ℕ) := #[(165, 296), (165, 298), (165, 299), (165, 301), (165, 302),
    (165, 304), (165, 305), (165, 306), (165, 308), (165, 309), (165, 310), (165, 312), (165,
    313), (165, 315), (165, 316), (165, 317), (165, 319), (165, 320), (165, 322), (165, 323),
    (165, 324), (165, 326), (165, 327), (165, 328), (165, 330), (165, 331), (165, 332), (165,
    334), (165, 335), (165, 336), (165, 338), (170, 170)]

/-- The flag-pair coordinate page beginning at representative 5664. -/
def points5664 : Array (ℕ × ℕ) := #[(170, 171), (170, 253), (170, 254), (170, 294), (170, 295),
    (170, 296), (170, 297), (170, 298), (170, 302), (170, 303), (170, 304), (170, 305), (170,
    306), (170, 307), (170, 308), (170, 309), (170, 310), (170, 311), (170, 312), (170, 313),
    (170, 314), (170, 315), (170, 327), (170, 328), (170, 329), (170, 330), (170, 331), (170,
    336), (170, 337), (170, 338), (295, 295), (295, 296)]

/-- The flag-pair coordinate page beginning at representative 5696. -/
def points5696 : Array (ℕ × ℕ) := #[(295, 302), (295, 305), (295, 306), (295, 309), (295, 310),
    (295, 313), (295, 327), (295, 328), (295, 331), (295, 336), (296, 296), (296, 297), (296,
    299), (296, 300), (296, 302), (296, 303), (296, 305), (296, 306), (296, 307), (296, 309),
    (296, 310), (296, 311), (296, 313), (296, 314), (296, 316), (296, 317), (296, 318), (296,
    320), (296, 321), (296, 323), (296, 324), (296, 325)]

/-- The flag-pair coordinate page beginning at representative 5728. -/
def points5728 : Array (ℕ × ℕ) := #[(296, 327), (296, 328), (296, 329), (296, 331), (296, 332),
    (296, 333), (296, 335), (296, 336), (296, 337), (302, 302), (302, 303), (302, 305), (302,
    306), (302, 307), (302, 309), (302, 310), (302, 311), (302, 313), (302, 314), (302, 327),
    (302, 328), (302, 329), (302, 331), (302, 336), (302, 337), (305, 305), (305, 306), (305,
    309), (305, 310), (305, 313), (305, 316), (305, 317)]

/-- The flag-pair coordinate page beginning at representative 5760. -/
def points5760 : Array (ℕ × ℕ) := #[(305, 320), (305, 323), (305, 324), (305, 327), (305, 328),
    (305, 331), (305, 332), (305, 335), (305, 336), (306, 306), (306, 307), (306, 309), (306,
    310), (306, 311), (306, 313), (306, 314), (306, 317), (306, 318), (306, 320), (306, 321),
    (306, 323), (306, 324), (306, 325), (306, 327), (306, 328), (306, 329), (306, 331), (306,
    332), (306, 333), (306, 335), (306, 336), (306, 337)]

/-- The flag-pair coordinate page beginning at representative 5792. -/
def points5792 : Array (ℕ × ℕ) := #[(309, 309), (309, 310), (309, 313), (309, 317), (309, 323),
    (309, 324), (309, 327), (309, 328), (309, 331), (309, 332), (309, 335), (309, 336), (310,
    310), (310, 311), (310, 313), (310, 314), (310, 317), (310, 318), (310, 324), (310, 325),
    (310, 327), (310, 328), (310, 329), (310, 331), (310, 332), (310, 333), (310, 335), (310,
    336), (310, 337), (313, 313), (313, 314), (313, 324)]

/-- The flag-pair coordinate page beginning at representative 5824. -/
def points5824 : Array (ℕ × ℕ) := #[(313, 325), (313, 327), (313, 328), (313, 329), (313, 331),
    (313, 332), (313, 333), (313, 335), (313, 336), (313, 337), (327, 327), (327, 328), (327,
    331), (327, 336), (328, 328), (328, 329), (328, 331), (328, 332), (328, 333), (328, 335),
    (328, 336), (328, 337), (331, 331), (331, 335), (331, 336), (336, 336), (336, 337)]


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
    points5728, points5760, points5792, points5824]

end EN.Certificate.ReplayFlagActions.Block334
end
end

/- EN.Certificate.ReplayFlagActions.Block334.Rows -/
section
/- EN.Certificate.ReplayFlagActions.Block334.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block334



open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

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
    Representatives4352.representativesPart, Representatives4384.representativesPart,
    Representatives4416.representativesPart, Representatives4448.representativesPart,
    Representatives4480.representativesPart, Representatives4512.representativesPart,
    Representatives4544.representativesPart, Representatives4576.representativesPart,
    Representatives4608.representativesPart, Representatives4640.representativesPart,
    Representatives4672.representativesPart, Representatives4704.representativesPart,
    Representatives4736.representativesPart, Representatives4768.representativesPart,
    Representatives4800.representativesPart, Representatives4832.representativesPart,
    Representatives4864.representativesPart, Representatives4896.representativesPart,
    Representatives4928.representativesPart, Representatives4960.representativesPart,
    Representatives4992.representativesPart, Representatives5024.representativesPart,
    Representatives5056.representativesPart, Representatives5088.representativesPart,
    Representatives5120.representativesPart, Representatives5152.representativesPart,
    Representatives5184.representativesPart, Representatives5216.representativesPart,
    Representatives5248.representativesPart, Representatives5280.representativesPart,
    Representatives5312.representativesPart, Representatives5344.representativesPart,
    Representatives5376.representativesPart, Representatives5408.representativesPart,
    Representatives5440.representativesPart, Representatives5472.representativesPart,
    Representatives5504.representativesPart, Representatives5536.representativesPart,
    Representatives5568.representativesPart, Representatives5600.representativesPart,
    Representatives5632.representativesPart, Representatives5664.representativesPart,
    Representatives5696.representativesPart, Representatives5728.representativesPart,
    Representatives5760.representativesPart, Representatives5792.representativesPart,
    Representatives5824.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block334
end
end

/- EN.Certificate.ReplayFlagActions.Block334.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block334



open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction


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
/-- The data at page 4416 of the chunked certificate array. -/
def page4416 : RepresentativePage block root flagsPresent where
  representatives := Representatives4416.representativesPart
  coordinates := points4416
  checked := coordinatesOfList Representatives4416.representativesPart points4416 (by checked_rfl)
/-- The data at page 4448 of the chunked certificate array. -/
def page4448 : RepresentativePage block root flagsPresent where
  representatives := Representatives4448.representativesPart
  coordinates := points4448
  checked := coordinatesOfList Representatives4448.representativesPart points4448 (by checked_rfl)
/-- The data at page 4480 of the chunked certificate array. -/
def page4480 : RepresentativePage block root flagsPresent where
  representatives := Representatives4480.representativesPart
  coordinates := points4480
  checked := coordinatesOfList Representatives4480.representativesPart points4480 (by checked_rfl)
/-- The data at page 4512 of the chunked certificate array. -/
def page4512 : RepresentativePage block root flagsPresent where
  representatives := Representatives4512.representativesPart
  coordinates := points4512
  checked := coordinatesOfList Representatives4512.representativesPart points4512 (by checked_rfl)
/-- The data at page 4544 of the chunked certificate array. -/
def page4544 : RepresentativePage block root flagsPresent where
  representatives := Representatives4544.representativesPart
  coordinates := points4544
  checked := coordinatesOfList Representatives4544.representativesPart points4544 (by checked_rfl)
/-- The data at page 4576 of the chunked certificate array. -/
def page4576 : RepresentativePage block root flagsPresent where
  representatives := Representatives4576.representativesPart
  coordinates := points4576
  checked := coordinatesOfList Representatives4576.representativesPart points4576 (by checked_rfl)
/-- The data at page 4608 of the chunked certificate array. -/
def page4608 : RepresentativePage block root flagsPresent where
  representatives := Representatives4608.representativesPart
  coordinates := points4608
  checked := coordinatesOfList Representatives4608.representativesPart points4608 (by checked_rfl)
/-- The data at page 4640 of the chunked certificate array. -/
def page4640 : RepresentativePage block root flagsPresent where
  representatives := Representatives4640.representativesPart
  coordinates := points4640
  checked := coordinatesOfList Representatives4640.representativesPart points4640 (by checked_rfl)
/-- The data at page 4672 of the chunked certificate array. -/
def page4672 : RepresentativePage block root flagsPresent where
  representatives := Representatives4672.representativesPart
  coordinates := points4672
  checked := coordinatesOfList Representatives4672.representativesPart points4672 (by checked_rfl)
/-- The data at page 4704 of the chunked certificate array. -/
def page4704 : RepresentativePage block root flagsPresent where
  representatives := Representatives4704.representativesPart
  coordinates := points4704
  checked := coordinatesOfList Representatives4704.representativesPart points4704 (by checked_rfl)
/-- The data at page 4736 of the chunked certificate array. -/
def page4736 : RepresentativePage block root flagsPresent where
  representatives := Representatives4736.representativesPart
  coordinates := points4736
  checked := coordinatesOfList Representatives4736.representativesPart points4736 (by checked_rfl)
/-- The data at page 4768 of the chunked certificate array. -/
def page4768 : RepresentativePage block root flagsPresent where
  representatives := Representatives4768.representativesPart
  coordinates := points4768
  checked := coordinatesOfList Representatives4768.representativesPart points4768 (by checked_rfl)
/-- The data at page 4800 of the chunked certificate array. -/
def page4800 : RepresentativePage block root flagsPresent where
  representatives := Representatives4800.representativesPart
  coordinates := points4800
  checked := coordinatesOfList Representatives4800.representativesPart points4800 (by checked_rfl)
/-- The data at page 4832 of the chunked certificate array. -/
def page4832 : RepresentativePage block root flagsPresent where
  representatives := Representatives4832.representativesPart
  coordinates := points4832
  checked := coordinatesOfList Representatives4832.representativesPart points4832 (by checked_rfl)
/-- The data at page 4864 of the chunked certificate array. -/
def page4864 : RepresentativePage block root flagsPresent where
  representatives := Representatives4864.representativesPart
  coordinates := points4864
  checked := coordinatesOfList Representatives4864.representativesPart points4864 (by checked_rfl)
/-- The data at page 4896 of the chunked certificate array. -/
def page4896 : RepresentativePage block root flagsPresent where
  representatives := Representatives4896.representativesPart
  coordinates := points4896
  checked := coordinatesOfList Representatives4896.representativesPart points4896 (by checked_rfl)
/-- The data at page 4928 of the chunked certificate array. -/
def page4928 : RepresentativePage block root flagsPresent where
  representatives := Representatives4928.representativesPart
  coordinates := points4928
  checked := coordinatesOfList Representatives4928.representativesPart points4928 (by checked_rfl)
/-- The data at page 4960 of the chunked certificate array. -/
def page4960 : RepresentativePage block root flagsPresent where
  representatives := Representatives4960.representativesPart
  coordinates := points4960
  checked := coordinatesOfList Representatives4960.representativesPart points4960 (by checked_rfl)
/-- The data at page 4992 of the chunked certificate array. -/
def page4992 : RepresentativePage block root flagsPresent where
  representatives := Representatives4992.representativesPart
  coordinates := points4992
  checked := coordinatesOfList Representatives4992.representativesPart points4992 (by checked_rfl)
/-- The data at page 5024 of the chunked certificate array. -/
def page5024 : RepresentativePage block root flagsPresent where
  representatives := Representatives5024.representativesPart
  coordinates := points5024
  checked := coordinatesOfList Representatives5024.representativesPart points5024 (by checked_rfl)
/-- The data at page 5056 of the chunked certificate array. -/
def page5056 : RepresentativePage block root flagsPresent where
  representatives := Representatives5056.representativesPart
  coordinates := points5056
  checked := coordinatesOfList Representatives5056.representativesPart points5056 (by checked_rfl)
/-- The data at page 5088 of the chunked certificate array. -/
def page5088 : RepresentativePage block root flagsPresent where
  representatives := Representatives5088.representativesPart
  coordinates := points5088
  checked := coordinatesOfList Representatives5088.representativesPart points5088 (by checked_rfl)
/-- The data at page 5120 of the chunked certificate array. -/
def page5120 : RepresentativePage block root flagsPresent where
  representatives := Representatives5120.representativesPart
  coordinates := points5120
  checked := coordinatesOfList Representatives5120.representativesPart points5120 (by checked_rfl)
/-- The data at page 5152 of the chunked certificate array. -/
def page5152 : RepresentativePage block root flagsPresent where
  representatives := Representatives5152.representativesPart
  coordinates := points5152
  checked := coordinatesOfList Representatives5152.representativesPart points5152 (by checked_rfl)
/-- The data at page 5184 of the chunked certificate array. -/
def page5184 : RepresentativePage block root flagsPresent where
  representatives := Representatives5184.representativesPart
  coordinates := points5184
  checked := coordinatesOfList Representatives5184.representativesPart points5184 (by checked_rfl)
/-- The data at page 5216 of the chunked certificate array. -/
def page5216 : RepresentativePage block root flagsPresent where
  representatives := Representatives5216.representativesPart
  coordinates := points5216
  checked := coordinatesOfList Representatives5216.representativesPart points5216 (by checked_rfl)
/-- The data at page 5248 of the chunked certificate array. -/
def page5248 : RepresentativePage block root flagsPresent where
  representatives := Representatives5248.representativesPart
  coordinates := points5248
  checked := coordinatesOfList Representatives5248.representativesPart points5248 (by checked_rfl)
/-- The data at page 5280 of the chunked certificate array. -/
def page5280 : RepresentativePage block root flagsPresent where
  representatives := Representatives5280.representativesPart
  coordinates := points5280
  checked := coordinatesOfList Representatives5280.representativesPart points5280 (by checked_rfl)
/-- The data at page 5312 of the chunked certificate array. -/
def page5312 : RepresentativePage block root flagsPresent where
  representatives := Representatives5312.representativesPart
  coordinates := points5312
  checked := coordinatesOfList Representatives5312.representativesPart points5312 (by checked_rfl)
/-- The data at page 5344 of the chunked certificate array. -/
def page5344 : RepresentativePage block root flagsPresent where
  representatives := Representatives5344.representativesPart
  coordinates := points5344
  checked := coordinatesOfList Representatives5344.representativesPart points5344 (by checked_rfl)
/-- The data at page 5376 of the chunked certificate array. -/
def page5376 : RepresentativePage block root flagsPresent where
  representatives := Representatives5376.representativesPart
  coordinates := points5376
  checked := coordinatesOfList Representatives5376.representativesPart points5376 (by checked_rfl)
/-- The data at page 5408 of the chunked certificate array. -/
def page5408 : RepresentativePage block root flagsPresent where
  representatives := Representatives5408.representativesPart
  coordinates := points5408
  checked := coordinatesOfList Representatives5408.representativesPart points5408 (by checked_rfl)
/-- The data at page 5440 of the chunked certificate array. -/
def page5440 : RepresentativePage block root flagsPresent where
  representatives := Representatives5440.representativesPart
  coordinates := points5440
  checked := coordinatesOfList Representatives5440.representativesPart points5440 (by checked_rfl)
/-- The data at page 5472 of the chunked certificate array. -/
def page5472 : RepresentativePage block root flagsPresent where
  representatives := Representatives5472.representativesPart
  coordinates := points5472
  checked := coordinatesOfList Representatives5472.representativesPart points5472 (by checked_rfl)
/-- The data at page 5504 of the chunked certificate array. -/
def page5504 : RepresentativePage block root flagsPresent where
  representatives := Representatives5504.representativesPart
  coordinates := points5504
  checked := coordinatesOfList Representatives5504.representativesPart points5504 (by checked_rfl)
/-- The data at page 5536 of the chunked certificate array. -/
def page5536 : RepresentativePage block root flagsPresent where
  representatives := Representatives5536.representativesPart
  coordinates := points5536
  checked := coordinatesOfList Representatives5536.representativesPart points5536 (by checked_rfl)
/-- The data at page 5568 of the chunked certificate array. -/
def page5568 : RepresentativePage block root flagsPresent where
  representatives := Representatives5568.representativesPart
  coordinates := points5568
  checked := coordinatesOfList Representatives5568.representativesPart points5568 (by checked_rfl)
/-- The data at page 5600 of the chunked certificate array. -/
def page5600 : RepresentativePage block root flagsPresent where
  representatives := Representatives5600.representativesPart
  coordinates := points5600
  checked := coordinatesOfList Representatives5600.representativesPart points5600 (by checked_rfl)
/-- The data at page 5632 of the chunked certificate array. -/
def page5632 : RepresentativePage block root flagsPresent where
  representatives := Representatives5632.representativesPart
  coordinates := points5632
  checked := coordinatesOfList Representatives5632.representativesPart points5632 (by checked_rfl)
/-- The data at page 5664 of the chunked certificate array. -/
def page5664 : RepresentativePage block root flagsPresent where
  representatives := Representatives5664.representativesPart
  coordinates := points5664
  checked := coordinatesOfList Representatives5664.representativesPart points5664 (by checked_rfl)
/-- The data at page 5696 of the chunked certificate array. -/
def page5696 : RepresentativePage block root flagsPresent where
  representatives := Representatives5696.representativesPart
  coordinates := points5696
  checked := coordinatesOfList Representatives5696.representativesPart points5696 (by checked_rfl)
/-- The data at page 5728 of the chunked certificate array. -/
def page5728 : RepresentativePage block root flagsPresent where
  representatives := Representatives5728.representativesPart
  coordinates := points5728
  checked := coordinatesOfList Representatives5728.representativesPart points5728 (by checked_rfl)
/-- The data at page 5760 of the chunked certificate array. -/
def page5760 : RepresentativePage block root flagsPresent where
  representatives := Representatives5760.representativesPart
  coordinates := points5760
  checked := coordinatesOfList Representatives5760.representativesPart points5760 (by checked_rfl)
/-- The data at page 5792 of the chunked certificate array. -/
def page5792 : RepresentativePage block root flagsPresent where
  representatives := Representatives5792.representativesPart
  coordinates := points5792
  checked := coordinatesOfList Representatives5792.representativesPart points5792 (by checked_rfl)
/-- The data at page 5824 of the chunked certificate array. -/
def page5824 : RepresentativePage block root flagsPresent where
  representatives := Representatives5824.representativesPart
  coordinates := points5824
  checked := coordinatesOfList Representatives5824.representativesPart points5824 (by checked_rfl)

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
    page4320, page4352, page4384, page4416, page4448, page4480, page4512, page4544, page4576,
    page4608, page4640, page4672, page4704, page4736, page4768, page4800, page4832, page4864,
    page4896, page4928, page4960, page4992, page5024, page5056, page5088, page5120, page5152,
    page5184, page5216, page5248, page5280, page5312, page5344, page5376, page5408, page5440,
    page5472, page5504, page5536, page5568, page5600, page5632, page5664, page5696, page5728,
    page5760, page5792, page5824]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := by
  checked_rfl


theorem numericPages_eq : numericPages = representativePages.map (fun page => page.coordinates)
    := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block334
end
end

/- EN.Certificate.ReplayFlagActions.Block334.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block334



open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "182154620537867452685951124754058551129597224577878384940328197473374\
    5812681647679459680146873657130914180937203575687500475255521728960749953498571951971168\
    1899160867099352378650135012363257873104041424481192310014077905738758593851660730032240\
    5145094987987106164205322101965406604305454841004352472370923021786869726295645882768235\
    8447914377622790319156186297257803800256572053218128601276326831506407154486820132812162\
    1796657652799402028908203462083965784806314118370112272209196679834751482430055678975838\
    2438106452854777451805864371316390052436605598259361965905437196011596706142543707287272\
    9090389530798463953308540310741932421941194473559686687041141878885798122932731570569238\
    2312014272683758232015344983965388396534812392145262324284233901101798039654180849664701\
    5830943725042920859005039914709123986427635592303950003231013609913268926614212074116539\
    1180391263525645284083025118302071165213730872010024159744")
    ,
    (certificateNumeral% "182695680211356055649828576936858133022839670723319952565994189254268\
    9131769070888832600605638216818575139177025291388761046556720066665608718174505130905256\
    7999056085494965656715428800920975936067831986913828726182957442651988169780044182593885\
    1717511225978670673201576192798047311029351780209830650188156712441026977523792798642663\
    8675940910508967541605024381698376382727431052670858473125138781106730356700488024784081\
    4489883268763488821025270506737988811255110958646356553333868689933153262806179490115666\
    5564951686516986549386435780429248958218106089836624841894122271792688602687433294231623\
    3213994028180391255481808311977188247788156070007286645111496734948427849576653480556202\
    6481595838718375478997492217034264576862833985982702309714425451775211898544277054836824\
    5055290441730083913397680330465805900088442619547438713804787804563296974218589172448589\
    0417557989787870608734042290504938073843417585454722843136")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart17 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (17 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (17 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart18 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (18 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (18 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart19 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (19 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (19 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart20 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (20 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (20 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart21 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (21 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (21 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 339,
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
  · exact packedPart19 g
  · exact packedPart20 g
  · exact packedPart21 g

end EN.Certificate.ReplayFlagActions.Block334
end

/- EN.Certificate.ReplayFlagActions.Block334.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block334


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 91 then (if q < 45 then (if q < 22 then (if q < 11 then (if q < 5 then (if q < 2 then
    (if q < 1 then points0000 else points0032) else (if q < 3 then points0064 else (if q < 4
    then points0096 else points0128))) else (if q < 8 then (if q < 6 then points0160 else (if q
    < 7 then points0192 else points0224)) else (if q < 9 then points0256 else (if q < 10 then
    points0288 else points0320)))) else (if q < 16 then (if q < 13 then (if q < 12 then
    points0352 else points0384) else (if q < 14 then points0416 else (if q < 15 then points0448
    else points0480))) else (if q < 19 then (if q < 17 then points0512 else (if q < 18 then
    points0544 else points0576)) else (if q < 20 then points0608 else (if q < 21 then points0640
    else points0672))))) else (if q < 33 then (if q < 27 then (if q < 24 then (if q < 23 then
    points0704 else points0736) else (if q < 25 then points0768 else (if q < 26 then points0800
    else points0832))) else (if q < 30 then (if q < 28 then points0864 else (if q < 29 then
    points0896 else points0928)) else (if q < 31 then points0960 else (if q < 32 then points0992
    else points1024)))) else (if q < 39 then (if q < 36 then (if q < 34 then points1056 else (if
    q < 35 then points1088 else points1120)) else (if q < 37 then points1152 else (if q < 38
    then points1184 else points1216))) else (if q < 42 then (if q < 40 then points1248 else (if
    q < 41 then points1280 else points1312)) else (if q < 43 then points1344 else (if q < 44
    then points1376 else points1408)))))) else (if q < 68 then (if q < 56 then (if q < 50 then
    (if q < 47 then (if q < 46 then points1440 else points1472) else (if q < 48 then points1504
    else (if q < 49 then points1536 else points1568))) else (if q < 53 then (if q < 51 then
    points1600 else (if q < 52 then points1632 else points1664)) else (if q < 54 then points1696
    else (if q < 55 then points1728 else points1760)))) else (if q < 62 then (if q < 59 then (if
    q < 57 then points1792 else (if q < 58 then points1824 else points1856)) else (if q < 60
    then points1888 else (if q < 61 then points1920 else points1952))) else (if q < 65 then (if
    q < 63 then points1984 else (if q < 64 then points2016 else points2048)) else (if q < 66
    then points2080 else (if q < 67 then points2112 else points2144))))) else (if q < 79 then
    (if q < 73 then (if q < 70 then (if q < 69 then points2176 else points2208) else (if q < 71
    then points2240 else (if q < 72 then points2272 else points2304))) else (if q < 76 then (if
    q < 74 then points2336 else (if q < 75 then points2368 else points2400)) else (if q < 77
    then points2432 else (if q < 78 then points2464 else points2496)))) else (if q < 85 then (if
    q < 82 then (if q < 80 then points2528 else (if q < 81 then points2560 else points2592))
    else (if q < 83 then points2624 else (if q < 84 then points2656 else points2688))) else (if
    q < 88 then (if q < 86 then points2720 else (if q < 87 then points2752 else points2784))
    else (if q < 89 then points2816 else (if q < 90 then points2848 else points2880))))))) else
    (if q < 137 then (if q < 114 then (if q < 102 then (if q < 96 then (if q < 93 then (if q <
    92 then points2912 else points2944) else (if q < 94 then points2976 else (if q < 95 then
    points3008 else points3040))) else (if q < 99 then (if q < 97 then points3072 else (if q <
    98 then points3104 else points3136)) else (if q < 100 then points3168 else (if q < 101 then
    points3200 else points3232)))) else (if q < 108 then (if q < 105 then (if q < 103 then
    points3264 else (if q < 104 then points3296 else points3328)) else (if q < 106 then
    points3360 else (if q < 107 then points3392 else points3424))) else (if q < 111 then (if q <
    109 then points3456 else (if q < 110 then points3488 else points3520)) else (if q < 112 then
    points3552 else (if q < 113 then points3584 else points3616))))) else (if q < 125 then (if q
    < 119 then (if q < 116 then (if q < 115 then points3648 else points3680) else (if q < 117
    then points3712 else (if q < 118 then points3744 else points3776))) else (if q < 122 then
    (if q < 120 then points3808 else (if q < 121 then points3840 else points3872)) else (if q <
    123 then points3904 else (if q < 124 then points3936 else points3968)))) else (if q < 131
    then (if q < 128 then (if q < 126 then points4000 else (if q < 127 then points4032 else
    points4064)) else (if q < 129 then points4096 else (if q < 130 then points4128 else
    points4160))) else (if q < 134 then (if q < 132 then points4192 else (if q < 133 then
    points4224 else points4256)) else (if q < 135 then points4288 else (if q < 136 then
    points4320 else points4352)))))) else (if q < 160 then (if q < 148 then (if q < 142 then (if
    q < 139 then (if q < 138 then points4384 else points4416) else (if q < 140 then points4448
    else (if q < 141 then points4480 else points4512))) else (if q < 145 then (if q < 143 then
    points4544 else (if q < 144 then points4576 else points4608)) else (if q < 146 then
    points4640 else (if q < 147 then points4672 else points4704)))) else (if q < 154 then (if q
    < 151 then (if q < 149 then points4736 else (if q < 150 then points4768 else points4800))
    else (if q < 152 then points4832 else (if q < 153 then points4864 else points4896))) else
    (if q < 157 then (if q < 155 then points4928 else (if q < 156 then points4960 else
    points4992)) else (if q < 158 then points5024 else (if q < 159 then points5056 else
    points5088))))) else (if q < 171 then (if q < 165 then (if q < 162 then (if q < 161 then
    points5120 else points5152) else (if q < 163 then points5184 else (if q < 164 then
    points5216 else points5248))) else (if q < 168 then (if q < 166 then points5280 else (if q <
    167 then points5312 else points5344)) else (if q < 169 then points5376 else (if q < 170 then
    points5408 else points5440)))) else (if q < 177 then (if q < 174 then (if q < 172 then
    points5472 else (if q < 173 then points5504 else points5536)) else (if q < 175 then
    points5568 else (if q < 176 then points5600 else points5632))) else (if q < 180 then (if q <
    178 then points5664 else (if q < 179 then points5696 else points5728)) else (if q < 181 then
    points5760 else (if q < 182 then points5792 else points5824))))))))

theorem coordinatePage_table : (List.range 183).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 183 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 183
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block334

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:00;1:100;1:000;1:10;1:0;2:;3:;4:;5\
    :;4:00;5:00;4:100;5:100;6:;7:;8:;7:00;8:00;7:100;8:100;2:0;3:0;7:000;8:000;7:10;8:10;7:0;8\
    :0;4:000;5:000;4:10;5:10;4:0;5:0;6:0;9:;10:;10:00;10:100;11:;10:000;10:10;10:0;11:0;12:;13\
    :;14:;15:;16:;17:;16:1;17:1;14:000;15:000;16:000;17:000;16:1000;17:1000;18:;19:;20:;21:;21\
    :1;22:;23:;24:;24:1;25:;19:000;23:000;24:000;24:1000;20:000;21:000;21:1000;22:000;25:000;2\
    6:;27:;28:;28:1;29:;27:000;28:000;28:1000;29:000;30:;12:00;13:00;16:001;17:001;14:00;15:00\
    \x3b16:00;17:00;16:10;17:10;14:10;15:10;16:101;17:101;18:00;19:00;21:001;20:00;21:00;22:00\
    \x3b24:001;23:00;24:00;25:00;19:10;24:10;23:10;24:101;21:10;20:10;21:101;22:10;25:10;26:00\
    \x3b28:001;27:00;28:00;29:00;28:10;27:10;28:101;29:10;30:00;31:;32:;32:001;33:;32:000;32:1\
    0;33:10;34:;34:10;35:;36:;36:001;37:;38:;39:;39:001;40:;41:;41:001;35:10;39:000;39:10;40:1\
    0;36:000;36:10;37:10;38:10;41:000;41:10;42:;43:;43:001;44:;45:;43:000;43:10;44:10;45:10;46\
    :;46:10;12:0;13:0;16:0000;17:0000;16:100;17:100;14:100;15:100;16:0;17:0;16:01;17:01;14:0;1\
    5:0;18:0;19:100;21:0000;21:100;20:100;22:100;24:0000;24:100;23:100;25:100;19:0;24:0;24:01;\
    23:0;21:0;21:01;20:0;22:0;25:0;26:0;28:0000;28:100;27:100;29:100;28:0;28:01;27:0;29:0;30:0\
    \x3b31:0;32:1;33:1;32:0000;32:1000;33:0;32:0;34:1;34:0;35:1;36:1;37:1;36:0000;38:1;39:1;40\
    :1;39:0000;41:1;41:0000;35:0;39:1000;40:0;39:0;36:1000;37:0;36:0;38:0;41:1000;41:0;42:0;43\
    :1;44:1;43:0000;45:1;43:1000;44:0;43:0;45:0;46:1;46:0;31:00;33:00;32:00;32:100;33:01;32:10\
    1;32:01;34:00;34:01;35:00;37:00;36:00;36:100;38:00;40:00;39:00;39:100;41:00;41:100;35:01;4\
    0:01;39:101;39:01;37:01;36:101;36:01;38:01;41:101;41:01;42:00;44:00;43:00;43:100;45:00;44:\
    01;43:101;43:01;45:01;46:00;46:01;47:;48:;48:00;48:100;48:000;48:10;48:0;49:;49:00;49:0;50\
    :;51:;51:00;51:100;52:;53:;53:00;53:100;54:;54:00;54:100;50:0;53:000;53:10;53:0;51:000;51:\
    10;51:0;52:0;54:000;54:10;54:0;55:;56:;56:00;56:100;57:;56:000;56:10;56:0;57:0;58:;58:00;5\
    8:0"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 0

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 339) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 339, RouteRow000Check j :=
  Scan326337.checkRow (w := 339) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "59:;60:;60:1;61:;62:;62:0;63:;64:;65:;66:;\
    67:;68:;67:1;68:1;69:;70:;71:;72:;73:;72:1;73:1;74:;75:;76:;77:;78:;79:;78:1;79:1;80:;81:;\
    82:;83:;82:1;83:1;84:;85:;86:;87:;87:1;88:;89:;90:;90:1;91:;92:;93:;94:;95:;96:;97:;96:1;9\
    7:1;98:;99:;100:;101:;100:1;101:1;102:;103:;104:;105:;105:1;106:;107:;108:;108:1;109:;110:\
    \x3b111:;112:;112:1;113:;114:;114:1;115:;116:;117:;118:;119:;119:1;120:;121:;122:;122:1;12\
    3:;124:;125:;126:;127:;128:;129:;130:;131:;132:;133:;134:;135:;136:;137:;138:;139:;140:;14\
    1:;142:;143:;144:;145:;146:;147:;148:;149:;150:;151:;152:;153:;154:;155:;156:;157:;158:;15\
    9:;160:;161:;162:;163:;164:;165:;166:;167:;168:;169:;170:;171:;172:;173:;174:;175:;176:;17\
    7:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;188:;189:;190:;191:;192:;193:;194:;19\
    5:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;125:1;126:1;127:1;128:1;131\
    :1;132:1;129:1;130:1;133:1;134:1;137:1;138:1;135:1;136:1;139:1;140:1;141:1;143:1;142:1;144\
    :1;145:1;147:1;146:1;148:1;149:1;150:1;152:1;151:1;153:1;155:1;154:1;156:1;157:1;158:1;159\
    :1;161:1;160:1;162:1;163:1;165:1;164:1;166:1;167:1;168:1;169:1;171:1;170:1;172:1;174:1;173\
    :1;175:1;176:1;177:1;178:1;180:1;179:1;181:1;182:1;184:1;183:1;185:1;186:1;187:1;188:1;190\
    :1;189:1;191:1;193:1;192:1;194:1;195:1;196:1;197:1;198:1;200:1;199:1;201:1;202:1;204:1;203\
    :1;205:1;206:1;207:1;208:;209:;210:;210:1;211:;212:;212:1;213:;213:1;214:;215:;216:;216:1;\
    217:;218:;219:;219:1;220:;220:1;221:;222:;223:;223:1;224:;225:;225:1;226:;227:;227:1;228:;\
    229:;230:;230:1;231:;232:;233:;233:1;234:;235:;235:1;236:;237:;238:;238:1;239:;240:;240:1;\
    241:;242:;242:1;243:;244:;245:;245:1;246:;247:;248:;248:1;249:;250:;250:1;251:;252:;253:;2\
    53:1;254:;255:;255:1;256:;257:;258:;258:1;259:;260:;261:;261:1;262:;263:;264:;264:1;265:;2\
    66:;267:;267:1"
/-- The recorded number of reversed routes for row 001. -/
def RouteRow001Reversals : ℕ := 32

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 338) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow001Reversals j.val == 1)
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 338, RouteRow001Check j :=
  Scan326337.checkRow (w := 338) RouteRow001 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow001Reversals j == 1)
    (1, 1 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "268:;269:;270:;271:;270:00;271:00;270:100;\
    271:100;272:;273:;274:;273:00;274:00;273:100;274:100;275:;276:;277:;278:;277:00;278:00;277\
    :100;278:100;279:;280:;279:00;280:00;279:100;280:100;281:;282:;283:;283:00;283:100;284:;28\
    5:;285:00;285:100;286:;287:;288:;289:;290:;291:;292:;291:1;292:1;293:;294:;295:;296:;295:1\
    \x3b296:1;297:;298:;299:;300:;300:1;301:;302:;303:;303:1;304:;305:;306:;307:;307:1;308:;30\
    9:;309:1;310:;311:;312:;313:;314:;314:1;315:;316:;317:;317:1;318:;319:;287:00;288:00;291:0\
    01;292:001;289:00;290:00;291:00;292:00;295:001;296:001;293:00;294:00;295:00;296:00;297:00;\
    298:00;300:001;299:00;300:00;301:00;303:001;302:00;303:00;304:00;305:00;307:001;306:00;307\
    :00;309:001;308:00;309:00;310:00;311:00;312:00;314:001;313:00;314:00;315:00;317:001;316:00\
    \x3b317:00;318:00;319:00;320:;321:;321:001;322:;323:;323:001;324:;325:;325:001;326:;327:;3\
    27:001;328:;329:;330:;330:001;331:;332:;332:001;333:;334:;334:001;335:;336:;336:001;337:;3\
    38:;339:;339:001;340:;341:;341:001;342:;343:;344:;344:001;345:;346:;347:;347:001;287:100;2\
    88:100;291:0000;292:0000;291:100;292:100;289:100;290:100;295:0000;296:0000;295:100;296:100\
    \x3b293:100;294:100;297:100;298:100;300:0000;300:100;299:100;301:100;303:0000;303:100;302:\
    100;304:100;305:100;307:0000;307:100;306:100;309:0000;309:100;308:100;310:100;311:100;312:\
    100;314:0000;314:100;313:100;315:100;317:0000;317:100;316:100;318:100;319:100;320:1;321:1;\
    322:1;321:0000;323:1;324:1;323:0000;325:1;325:0000;326:1;327:1;328:1;327:0000;329:1;330:1;\
    331:1;330:0000;332:1;332:0000;333:1;334:1;335:1;334:0000;336:1;337:1;336:0000;338:1;339:1;\
    339:0000;340:1;341:1;342:1;341:0000;343:1;344:1;345:1;344:0000;346:1;347:1;347:0000;320:00\
    \x3b322:00;321:00;321:100;324:00;323:00;323:100;325:00;325:100;326:00;328:00;327:00;327:10\
    0;329:00;331:00;330:00;330:100;332:00;332:100;333:00;335:00;334:00;334:100;337:00;336:00;3\
    36:100;338:00;339:00;339:100;340:00;342:00;341:00;341:100;343:00;345:00;344:00;344:100;346\
    :00;347:00;347:100;348:;349:;349:00;349:100;350:;350:00;350:100;351:;351:00;351:100;352:;3\
    53:;353:00;353:100;354:;355:;355:00;355:100;356:;356:00;356:100;357:;358:;358:00;358:100;3\
    59:;359:00;359:100;360:;361:;361:00;361:100;362:;363:;363:00;363:100;364:;365:;365:00;365:\
    100;366:;367:;367:00;367:100"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 0

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 332) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 332, RouteRow007Check j :=
  Scan326337.checkRow (w := 332) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 7 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "368:;369:;370:;369:00;370:00;369:100;370:1\
    00;371:;372:;373:;372:00;373:00;372:100;373:100;276:0;374:;375:;376:;375:00;376:00;375:100\
    \x3b376:100;377:;378:;377:00;378:00;377:100;378:100;379:;380:;381:;381:00;381:100;382:;383\
    :;383:00;383:100;384:;385:;386:;387:;388:;389:;390:;389:1;390:1;391:;392:;393:;394:;393:1;\
    394:1;395:;396:;397:;398:;398:1;399:;400:;401:;401:1;402:;403:;404:;405:;405:1;406:;407:;4\
    07:1;408:;409:;410:;411:;412:;412:1;413:;414:;415:;415:1;416:;417:;385:00;386:00;389:001;3\
    90:001;387:00;388:00;389:00;390:00;393:001;394:001;391:00;392:00;393:00;394:00;395:00;396:\
    00;398:001;397:00;398:00;399:00;401:001;400:00;401:00;402:00;403:00;405:001;404:00;405:00;\
    407:001;406:00;407:00;408:00;409:00;410:00;412:001;411:00;412:00;413:00;415:001;414:00;415\
    :00;416:00;417:00;418:;419:;419:001;420:;421:;421:001;422:;423:;423:001;424:;425:;425:001;\
    426:;427:;428:;428:001;429:;430:;430:001;431:;432:;432:001;433:;434:;434:001;435:;436:;437\
    :;437:001;438:;439:;439:001;440:;441:;442:;442:001;443:;444:;445:;445:001;385:100;386:100;\
    389:0000;390:0000;389:100;390:100;387:100;388:100;393:0000;394:0000;393:100;394:100;391:10\
    0;392:100;395:100;396:100;398:0000;398:100;397:100;399:100;401:0000;401:100;400:100;402:10\
    0;403:100;405:0000;405:100;404:100;407:0000;407:100;406:100;408:100;409:100;410:100;412:00\
    00;412:100;411:100;413:100;415:0000;415:100;414:100;416:100;417:100;418:1;419:1;420:1;419:\
    0000;421:1;422:1;421:0000;423:1;423:0000;424:1;425:1;426:1;425:0000;427:1;428:1;429:1;428:\
    0000;430:1;430:0000;431:1;432:1;433:1;432:0000;434:1;435:1;434:0000;436:1;437:1;437:0000;4\
    38:1;439:1;440:1;439:0000;441:1;442:1;443:1;442:0000;444:1;445:1;445:0000;418:00;420:00;41\
    9:00;419:100;422:00;421:00;421:100;423:00;423:100;424:00;426:00;425:00;425:100;427:00;429:\
    00;428:00;428:100;430:00;430:100;431:00;433:00;432:00;432:100;435:00;434:00;434:100;436:00\
    \x3b437:00;437:100;438:00;440:00;439:00;439:100;441:00;443:00;442:00;442:100;444:00;445:00\
    \x3b445:100;446:;447:;447:00;447:100;448:;448:00;448:100;449:;449:00;449:100;450:;451:;451\
    :00;451:100;452:;453:;453:00;453:100;454:;454:00;454:100;455:;456:;456:00;456:100;457:;457\
    :00;457:100;458:;459:;459:00;459:100;460:;461:;461:00;461:100;462:;463:;463:00;463:100;464\
    :;465:;465:00;465:100"
/-- The recorded number of reversed routes for row 008. -/
def RouteRow008Reversals : ℕ := 16384

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 331) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow008Reversals j.val == 1)
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 331, RouteRow008Check j :=
  Scan326337.checkRow (w := 331) RouteRow008 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow008Reversals j == 1)
    (8, 8 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "466:;467:;468:;469:;468:1;469:1;470:;471:;\
    472:;473:;474:;473:1;474:1;279:000;377:000;475:;476:;477:;478:;477:1;478:1;479:;480:;481:;\
    482:;481:0;482:1;483:;484:;485:;486:;486:1;487:;488:;489:;489:1;490:;491:;492:;493:;494:;4\
    95:;496:;495:1;496:1;497:;498:;499:;500:;499:1;500:1;501:;502:;503:;504:;504:1;505:;506:;5\
    07:;507:1;508:;509:;510:;511:;511:1;512:;513:;513:1;514:;515:;516:;517:;518:;518:1;519:;52\
    0:;521:;521:1;522:;523:;524:;525:;526:;527:;528:;529:;530:;531:;532:;533:;534:;535:;536:;5\
    37:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;549:;550:;551:;552:;553:;554:;5\
    55:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;567:;568:;569:;570:;571:;572:;5\
    73:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;588:;589:;590:;5\
    91:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;602:;603:;604:;605:;606:;524:1;525:1\
    \x3b526:1;527:1;530:1;531:1;528:1;529:1;532:1;533:1;536:1;537:1;534:1;535:1;538:1;539:1;54\
    0:1;542:1;541:1;543:1;544:1;546:1;545:1;547:1;548:1;549:1;551:1;550:1;552:1;554:1;553:1;55\
    5:1;556:1;557:1;558:1;560:1;559:1;561:1;562:1;564:1;563:1;565:1;566:1;567:1;568:1;570:1;56\
    9:1;571:1;573:1;572:1;574:1;575:1;576:1;577:1;579:1;578:1;580:1;581:1;583:1;582:1;584:1;58\
    5:1;586:1;587:1;589:1;588:1;590:1;592:1;591:1;593:1;594:1;595:1;596:1;597:1;599:1;598:1;60\
    0:1;601:1;603:1;602:1;604:1;605:1;606:1;607:;608:;609:;609:1;610:;611:;611:1;612:;612:1;61\
    3:;614:;615:;615:1;616:;617:;618:;618:1;619:;619:1;620:;621:;622:;622:1;623:;624:;624:1;62\
    5:;626:;626:1;627:;628:;629:;629:1;630:;631:;632:;632:1;633:;634:;634:1;635:;636:;637:;637\
    :1;638:;639:;639:1;640:;641:;641:1;642:;643:;644:;644:1;645:;646:;647:;647:1;648:;649:;649\
    :1;650:;651:;652:;652:1;653:;654:;654:1;655:;656:;657:;657:1;658:;659:;660:;660:1;661:;662\
    :;663:;663:1;664:;665:;666:;666:1"
/-- The recorded number of reversed routes for row 009. -/
def RouteRow009Reversals : ℕ := 33579008

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 330) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow009Reversals j.val == 1)
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 330, RouteRow009Check j :=
  Scan326337.checkRow (w := 330) RouteRow009 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow009Reversals j == 1)
    (9, 9 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "667:;469:001;668:;469:0000;668:1;669:;670:\
    \x3b671:;672:;673:;672:1;673:1;280:000;378:000;674:;675:;676:;677:;676:1;677:1;480:000;678\
    :;482:10;679:;482:0;679:0;680:;681:;682:;683:;683:1;684:;685:;686:;686:1;687:;688:;689:;69\
    0:;691:;692:;693:;692:1;693:1;694:;695:;696:;697:;696:1;697:1;698:;699:;700:;701:;701:1;70\
    2:;703:;704:;704:1;705:;706:;707:;708:;708:1;709:;710:;710:1;711:;712:;713:;714:;715:;715:\
    1;716:;717:;718:;718:1;719:;720:;721:;722:;723:;724:;725:;726:;727:;728:;729:;730:;731:;73\
    2:;733:;734:;735:;736:;737:;738:;739:;740:;741:;742:;743:;744:;745:;746:;747:;748:;749:;75\
    0:;751:;752:;753:;754:;755:;756:;757:;758:;759:;760:;761:;762:;763:;764:;765:;766:;767:;76\
    8:;769:;770:;771:;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;784:;785:;78\
    6:;787:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;798:;799:;800:;801:;802:;803:;72\
    1:1;722:1;723:1;724:1;727:1;728:1;725:1;726:1;729:1;730:1;733:1;734:1;731:1;732:1;735:1;73\
    6:1;737:1;739:1;738:1;740:1;741:1;743:1;742:1;744:1;745:1;746:1;748:1;747:1;749:1;751:1;75\
    0:1;752:1;753:1;754:1;755:1;757:1;756:1;758:1;759:1;761:1;760:1;762:1;763:1;764:1;765:1;76\
    7:1;766:1;768:1;770:1;769:1;771:1;772:1;773:1;774:1;776:1;775:1;777:1;778:1;780:1;779:1;78\
    1:1;782:1;783:1;784:1;786:1;785:1;787:1;789:1;788:1;790:1;791:1;792:1;793:1;794:1;796:1;79\
    5:1;797:1;798:1;800:1;799:1;801:1;802:1;803:1;804:;805:;806:;806:1;807:;808:;808:1;809:;80\
    9:1;810:;811:;812:;812:1;813:;814:;815:;815:1;816:;816:1;817:;818:;819:;819:1;820:;821:;82\
    1:1;822:;823:;823:1;824:;825:;826:;826:1;827:;828:;829:;829:1;830:;831:;831:1;832:;833:;83\
    4:;834:1;835:;836:;836:1;837:;838:;838:1;839:;840:;841:;841:1;842:;843:;844:;844:1;845:;84\
    6:;846:1;847:;848:;849:;849:1;850:;851:;851:1;852:;853:;854:;854:1;855:;856:;857:;857:1;85\
    8:;859:;860:;860:1;861:;862:;863:;863:1"
/-- The recorded number of reversed routes for row 010. -/
def RouteRow010Reversals : ℕ := 55586826

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 329) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow010Reversals j.val == 1)
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 329, RouteRow010Check j :=
  Scan326337.checkRow (w := 329) RouteRow010 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow010Reversals j == 1)
    (10, 10 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "864:;865:;866:;865:00;866:00;865:100;866:1\
    00;281:0;379:0;867:;868:;867:00;868:00;867:100;868:100;483:000;680:000;483:10;680:10;483:0\
    \x3b680:0;869:;870:;871:;871:00;871:100;872:;873:;873:00;873:100;874:;875:;876:;877:;878:;\
    879:;880:;879:1;880:1;881:;882:;883:;884:;883:1;884:1;885:;886:;887:;888:;888:1;889:;890:;\
    891:;891:1;892:;893:;894:;895:;895:1;896:;897:;897:1;898:;899:;900:;901:;902:;902:1;903:;9\
    04:;905:;905:1;906:;907:;875:00;876:00;879:001;880:001;877:00;878:00;879:00;880:00;883:001\
    \x3b884:001;881:00;882:00;883:00;884:00;885:00;886:00;888:001;887:00;888:00;889:00;891:001\
    \x3b890:00;891:00;892:00;893:00;895:001;894:00;895:00;897:001;896:00;897:00;898:00;899:00;\
    900:00;902:001;901:00;902:00;903:00;905:001;904:00;905:00;906:00;907:00;908:;909:;909:001;\
    910:;911:;911:001;912:;913:;913:001;914:;915:;915:001;916:;917:;918:;918:001;919:;920:;920\
    :001;921:;922:;922:001;923:;924:;924:001;925:;926:;927:;927:001;928:;929:;929:001;930:;931\
    :;932:;932:001;933:;934:;935:;935:001;875:100;876:100;879:0000;880:0000;879:100;880:100;87\
    7:100;878:100;883:0000;884:0000;883:100;884:100;881:100;882:100;885:100;886:100;888:0000;8\
    88:100;887:100;889:100;891:0000;891:100;890:100;892:100;893:100;895:0000;895:100;894:100;8\
    97:0000;897:100;896:100;898:100;899:100;900:100;902:0000;902:100;901:100;903:100;905:0000;\
    905:100;904:100;906:100;907:100;908:1;909:1;910:1;909:0000;911:1;912:1;911:0000;913:1;913:\
    0000;914:1;915:1;916:1;915:0000;917:1;918:1;919:1;918:0000;920:1;920:0000;921:1;922:1;923:\
    1;922:0000;924:1;925:1;924:0000;926:1;927:1;927:0000;928:1;929:1;930:1;929:0000;931:1;932:\
    1;933:1;932:0000;934:1;935:1;935:0000;908:00;910:00;909:00;909:100;912:00;911:00;911:100;9\
    13:00;913:100;914:00;916:00;915:00;915:100;917:00;919:00;918:00;918:100;920:00;920:100;921\
    :00;923:00;922:00;922:100;925:00;924:00;924:100;926:00;927:00;927:100;928:00;930:00;929:00\
    \x3b929:100;931:00;933:00;932:00;932:100;934:00;935:00;935:100;936:;937:;937:00;937:100;93\
    8:;938:00;938:100;939:;939:00;939:100;940:;941:;941:00;941:100;942:;943:;943:00;943:100;94\
    4:;944:00;944:100;945:;946:;946:00;946:100;947:;947:00;947:100;948:;949:;949:00;949:100;95\
    0:;951:;951:00;951:100;952:;953:;953:00;953:100;954:;955:;955:00;955:100"
/-- The recorded number of reversed routes for row 015. -/
def RouteRow015Reversals : ℕ := 2064768

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 324) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow015Reversals j.val == 1)
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 324, RouteRow015Check j :=
  Scan326337.checkRow (w := 324) RouteRow015 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow015Reversals j == 1)
    (15, 15 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "956:;957:;958:;959:;958:1;959:1;277:000;37\
    5:000;960:;961:;962:;963:;962:0;963:1;475:000;674:000;477:10;676:10;477:0;676:0;867:000;96\
    4:;965:;966:;966:1;967:;968:;969:;969:1;970:;971:;972:;973:;974:;975:;976:;975:1;976:1;977\
    :;978:;979:;980:;979:1;980:1;981:;982:;983:;984:;984:1;985:;986:;987:;987:1;988:;989:;990:\
    \x3b991:;991:1;992:;993:;993:1;994:;995:;996:;997:;998:;998:1;999:;1000:;1001:;1001:1;1002\
    :;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;1014:;1015:;1016:;1017\
    :;1018:;1019:;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1029:;1030:;1031:;1032\
    :;1033:;1034:;1035:;1036:;1037:;1038:;1039:;1040:;1041:;1042:;1043:;1044:;1045:;1046:;1047\
    :;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;1056:;1057:;1058:;1059:;1060:;1061:;1062\
    :;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071:;1072:;1073:;1074:;1075:;1076:;1077\
    :;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1004:1;1005:1;1006:1;1007:1;1010:1\
    \x3b1011:1;1008:1;1009:1;1012:1;1013:1;1016:1;1017:1;1014:1;1015:1;1018:1;1019:1;1020:1;10\
    22:1;1021:1;1023:1;1024:1;1026:1;1025:1;1027:1;1028:1;1029:1;1031:1;1030:1;1032:1;1034:1;1\
    033:1;1035:1;1036:1;1037:1;1038:1;1040:1;1039:1;1041:1;1042:1;1044:1;1043:1;1045:1;1046:1;\
    1047:1;1048:1;1050:1;1049:1;1051:1;1053:1;1052:1;1054:1;1055:1;1056:1;1057:1;1059:1;1058:1\
    \x3b1060:1;1061:1;1063:1;1062:1;1064:1;1065:1;1066:1;1067:1;1069:1;1068:1;1070:1;1072:1;10\
    71:1;1073:1;1074:1;1075:1;1076:1;1077:1;1079:1;1078:1;1080:1;1081:1;1083:1;1082:1;1084:1;1\
    085:1;1086:1;1087:;1088:;1089:;1089:1;1090:;1091:;1091:1;1092:;1092:1;1093:;1094:;1095:;10\
    95:1;1096:;1097:;1098:;1098:1;1099:;1099:1;1100:;1101:;1102:;1102:1;1103:;1104:;1104:1;110\
    5:;1106:;1106:1;1107:;1108:;1109:;1109:1;1110:;1111:;1112:;1112:1;1113:;1114:;1114:1;1115:\
    \x3b1116:;1117:;1117:1;1118:;1119:;1119:1;1120:;1121:;1121:1;1122:;1123:;1124:;1124:1;1125\
    :;1126:;1127:;1127:1;1128:;1129:;1129:1;1130:;1131:;1132:;1132:1;1133:;1134:;1134:1;1135:;\
    1136:;1137:;1137:1;1138:;1139:;1140:;1140:1;1141:;1142:;1143:;1143:1;1144:;1145:;1146:;114\
    6:1"
/-- The recorded number of reversed routes for row 016. -/
def RouteRow016Reversals : ℕ := 2085056

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 323) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow016Reversals j.val == 1)
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 323, RouteRow016Check j :=
  Scan326337.checkRow (w := 323) RouteRow016 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow016Reversals j == 1)
    (16, 16 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "1147:;959:001;1148:;959:0000;1148:1;278:00\
    0;376:000;961:000;1149:;963:10;1150:;963:0;1150:0;476:000;675:000;478:10;677:10;478:0;677:\
    0;868:000;1151:;1152:;1153:;1153:1;1154:;1155:;1156:;1156:1;1157:;1158:;1159:;1160:;1161:;\
    1162:;1163:;1162:1;1163:1;1164:;1165:;1166:;1167:;1166:1;1167:1;1168:;1169:;1170:;1171:;11\
    71:1;1172:;1173:;1174:;1174:1;1175:;1176:;1177:;1178:;1178:1;1179:;1180:;1180:1;1181:;1182\
    :;1183:;1184:;1185:;1185:1;1186:;1187:;1188:;1188:1;1189:;1190:;1191:;1192:;1193:;1194:;11\
    95:;1196:;1197:;1198:;1199:;1200:;1201:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;12\
    10:;1211:;1212:;1213:;1214:;1215:;1216:;1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;12\
    25:;1226:;1227:;1228:;1229:;1230:;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;12\
    40:;1241:;1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;12\
    55:;1256:;1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;12\
    70:;1271:;1272:;1273:;1191:1;1192:1;1193:1;1194:1;1197:1;1198:1;1195:1;1196:1;1199:1;1200:\
    1;1203:1;1204:1;1201:1;1202:1;1205:1;1206:1;1207:1;1209:1;1208:1;1210:1;1211:1;1213:1;1212\
    :1;1214:1;1215:1;1216:1;1218:1;1217:1;1219:1;1221:1;1220:1;1222:1;1223:1;1224:1;1225:1;122\
    7:1;1226:1;1228:1;1229:1;1231:1;1230:1;1232:1;1233:1;1234:1;1235:1;1237:1;1236:1;1238:1;12\
    40:1;1239:1;1241:1;1242:1;1243:1;1244:1;1246:1;1245:1;1247:1;1248:1;1250:1;1249:1;1251:1;1\
    252:1;1253:1;1254:1;1256:1;1255:1;1257:1;1259:1;1258:1;1260:1;1261:1;1262:1;1263:1;1264:1;\
    1266:1;1265:1;1267:1;1268:1;1270:1;1269:1;1271:1;1272:1;1273:1;1274:;1275:;1276:;1276:1;12\
    77:;1278:;1278:1;1279:;1279:1;1280:;1281:;1282:;1282:1;1283:;1284:;1285:;1285:1;1286:;1286\
    :1;1287:;1288:;1289:;1289:1;1290:;1291:;1291:1;1292:;1293:;1293:1;1294:;1295:;1296:;1296:1\
    \x3b1297:;1298:;1299:;1299:1;1300:;1301:;1301:1;1302:;1303:;1304:;1304:1;1305:;1306:;1306:\
    1;1307:;1308:;1308:1;1309:;1310:;1311:;1311:1;1312:;1313:;1314:;1314:1;1315:;1316:;1316:1;\
    1317:;1318:;1319:;1319:1;1320:;1321:;1321:1;1322:;1323:;1324:;1324:1;1325:;1326:;1327:;132\
    7:1;1328:;1329:;1330:;1330:1;1331:;1332:;1333:;1333:1"
/-- The recorded number of reversed routes for row 017. -/
def RouteRow017Reversals : ℕ := 1047274

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 322) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow017Reversals j.val == 1)
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 322, RouteRow017Check j :=
  Scan326337.checkRow (w := 322) RouteRow017 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow017Reversals j == 1)
    (17, 17 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "1334:;1335:;1335:00;1335:100;1336:;1335:00\
    0;1335:10;1335:0;1336:0;1337:;1338:;1339:;1340:;1341:;1342:;1341:1;1342:1;1339:000;1340:00\
    0;1341:000;1342:000;1341:1000;1342:1000;1343:;1344:;1345:;1346:;1346:1;1347:;1348:;1349:;1\
    349:1;1350:;1344:000;1348:000;1349:000;1349:1000;1345:000;1346:000;1346:1000;1347:000;1350\
    :000;1351:;1352:;1353:;1353:1;1354:;1352:000;1353:000;1353:1000;1354:000;1355:;1337:00;133\
    8:00;1341:001;1342:001;1339:00;1340:00;1341:00;1342:00;1341:10;1342:10;1339:10;1340:10;134\
    1:101;1342:101;1343:00;1344:00;1346:001;1345:00;1346:00;1347:00;1349:001;1348:00;1349:00;1\
    350:00;1344:10;1349:10;1348:10;1349:101;1346:10;1345:10;1346:101;1347:10;1350:10;1351:00;1\
    353:001;1352:00;1353:00;1354:00;1353:10;1352:10;1353:101;1354:10;1355:00;1356:;1357:;1357:\
    001;1358:;1357:000;1357:10;1358:10;1359:;1359:10;1360:;1361:;1361:001;1362:;1363:;1364:;13\
    64:001;1365:;1366:;1366:001;1360:10;1364:000;1364:10;1365:10;1361:000;1361:10;1362:10;1363\
    :10;1366:000;1366:10;1367:;1368:;1368:001;1369:;1370:;1368:000;1368:10;1369:10;1370:10;137\
    1:;1371:10;1337:0;1338:0;1341:0000;1342:0000;1341:100;1342:100;1339:100;1340:100;1341:0;13\
    42:0;1341:01;1342:01;1339:0;1340:0;1343:0;1344:100;1346:0000;1346:100;1345:100;1347:100;13\
    49:0000;1349:100;1348:100;1350:100;1344:0;1349:0;1349:01;1348:0;1346:0;1346:01;1345:0;1347\
    :0;1350:0;1351:0;1353:0000;1353:100;1352:100;1354:100;1353:0;1353:01;1352:0;1354:0;1355:0;\
    1356:0;1357:1;1358:1;1357:0000;1357:1000;1358:0;1357:0;1359:1;1359:0;1360:1;1361:1;1362:1;\
    1361:0000;1363:1;1364:1;1365:1;1364:0000;1366:1;1366:0000;1360:0;1364:1000;1365:0;1364:0;1\
    361:1000;1362:0;1361:0;1363:0;1366:1000;1366:0;1367:0;1368:1;1369:1;1368:0000;1370:1;1368:\
    1000;1369:0;1368:0;1370:0;1371:1;1371:0;1356:00;1358:00;1357:00;1357:100;1358:01;1357:101;\
    1357:01;1359:00;1359:01;1360:00;1362:00;1361:00;1361:100;1363:00;1365:00;1364:00;1364:100;\
    1366:00;1366:100;1360:01;1365:01;1364:101;1364:01;1362:01;1361:101;1361:01;1363:01;1366:10\
    1;1366:01;1367:00;1369:00;1368:00;1368:100;1370:00;1369:01;1368:101;1368:01;1370:01;1371:0\
    0;1371:01;1372:;1373:;1373:00;1373:100;1373:000;1373:10;1373:0;1374:;1374:00;1374:0;1375:;\
    1376:;1376:00;1376:100;1377:;1378:;1378:00;1378:100;1379:;1379:00;1379:100;1375:0;1378:000\
    \x3b1378:10;1378:0;1376:000;1376:10;1376:0;1377:0;1379:000;1379:10;1379:0;1380:;1381:;1381\
    :00;1381:100;1382:;1381:000;1381:10;1381:0;1382:0;1383:;1383:00;1383:0"
/-- The recorded number of reversed routes for row 037. -/
def RouteRow037Reversals : ℕ := 0

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 302) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow037Reversals j.val == 1)
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 302, RouteRow037Check j :=
  Scan326337.checkRow (w := 302) RouteRow037 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow037Reversals j == 1)
    (37, 37 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "1384:;1385:;1385:1;1386:;1387:;1388:;1388:\
    0;1389:;1390:;1391:;1392:;1393:;1394:;1395:;1394:1;1395:1;1396:;1397:;1398:;1399:;1398:1;1\
    399:1;1400:;1401:;1402:;1403:;1403:1;1404:;1405:;1406:;1406:1;1407:;1408:;1409:;1410:;1410\
    :1;1411:;1412:;1412:1;1413:;1414:;1415:;1416:;1417:;1417:1;1418:;1419:;1420:;1420:1;1421:;\
    1422:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;1433:;1434:;1435:;1436:;\
    1437:;1438:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;1446:;1447:;1448:;1449:;1450:;1451:;\
    1452:;1453:;1454:;1455:;1456:;1457:;1458:;1459:;1460:;1461:;1462:;1463:;1464:;1465:;1466:;\
    1467:;1468:;1469:;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477:;1478:;1479:;1480:;1481:;\
    1482:;1483:;1484:;1485:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;\
    1497:;1498:;1499:;1500:;1501:;1502:;1503:;1504:;1505:;1423:1;1424:1;1425:1;1426:1;1429:1;1\
    430:1;1427:1;1428:1;1431:1;1432:1;1435:1;1436:1;1433:1;1434:1;1437:1;1438:1;1439:1;1441:1;\
    1440:1;1442:1;1443:1;1445:1;1444:1;1446:1;1447:1;1448:1;1450:1;1449:1;1451:1;1453:1;1452:1\
    \x3b1454:1;1455:1;1456:1;1457:1;1459:1;1458:1;1460:1;1461:1;1463:1;1462:1;1464:1;1465:1;14\
    66:1;1467:1;1469:1;1468:1;1470:1;1472:1;1471:1;1473:1;1474:1;1475:1;1476:1;1478:1;1477:1;1\
    479:1;1480:1;1482:1;1481:1;1483:1;1484:1;1485:1;1486:1;1488:1;1487:1;1489:1;1491:1;1490:1;\
    1492:1;1493:1;1494:1;1495:1;1496:1;1498:1;1497:1;1499:1;1500:1;1502:1;1501:1;1503:1;1504:1\
    \x3b1505:1;1506:;1507:;1508:;1508:1;1509:;1510:;1510:1;1511:;1511:1;1512:;1513:;1514:;1514\
    :1;1515:;1516:;1517:;1517:1;1518:;1518:1;1519:;1520:;1521:;1521:1;1522:;1523:;1523:1;1524:\
    \x3b1525:;1525:1;1526:;1527:;1528:;1528:1;1529:;1530:;1531:;1531:1;1532:;1533:;1533:1;1534\
    :;1535:;1536:;1536:1;1537:;1538:;1538:1;1539:;1540:;1540:1;1541:;1542:;1543:;1543:1;1544:;\
    1545:;1546:;1546:1;1547:;1548:;1548:1;1549:;1550:;1551:;1551:1;1552:;1553:;1553:1;1554:;15\
    55:;1556:;1556:1;1557:;1558:;1559:;1559:1;1560:;1561:;1562:;1562:1;1563:;1564:;1565:;1565:\
    1"
/-- The recorded number of reversed routes for row 038. -/
def RouteRow038Reversals : ℕ := 64

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 301) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow038Reversals j.val == 1)
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 301, RouteRow038Check j :=
  Scan326337.checkRow (w := 301) RouteRow038 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow038Reversals j == 1)
    (38, 38 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "1566:;1389:000;1389:10;1389:0;1567:;1568:;\
    1569:;1570:;1571:;1572:;1573:;1572:1;1573:1;1574:;1575:;1576:;1577:;1576:1;1577:1;1578:;15\
    79:;1580:;1581:;1581:1;1582:;1583:;1584:;1584:1;1585:;1586:;1587:;1588:;1588:1;1589:;1590:\
    \x3b1590:1;1591:;1592:;1593:;1594:;1595:;1595:1;1596:;1597:;1598:;1598:1;1599:;1600:;1568:\
    00;1569:00;1572:001;1573:001;1570:00;1571:00;1572:00;1573:00;1576:001;1577:001;1574:00;157\
    5:00;1576:00;1577:00;1578:00;1579:00;1581:001;1580:00;1581:00;1582:00;1584:001;1583:00;158\
    4:00;1585:00;1586:00;1588:001;1587:00;1588:00;1590:001;1589:00;1590:00;1591:00;1592:00;159\
    3:00;1595:001;1594:00;1595:00;1596:00;1598:001;1597:00;1598:00;1599:00;1600:00;1601:;1602:\
    \x3b1602:001;1603:;1604:;1604:001;1605:;1606:;1606:001;1607:;1608:;1608:001;1609:;1610:;16\
    11:;1611:001;1612:;1613:;1613:001;1614:;1615:;1615:001;1616:;1617:;1617:001;1618:;1619:;16\
    20:;1620:001;1621:;1622:;1622:001;1623:;1624:;1625:;1625:001;1626:;1627:;1628:;1628:001;15\
    68:100;1569:100;1572:0000;1573:0000;1572:100;1573:100;1570:100;1571:100;1576:0000;1577:000\
    0;1576:100;1577:100;1574:100;1575:100;1578:100;1579:100;1581:0000;1581:100;1580:100;1582:1\
    00;1584:0000;1584:100;1583:100;1585:100;1586:100;1588:0000;1588:100;1587:100;1590:0000;159\
    0:100;1589:100;1591:100;1592:100;1593:100;1595:0000;1595:100;1594:100;1596:100;1598:0000;1\
    598:100;1597:100;1599:100;1600:100;1601:1;1602:1;1603:1;1602:0000;1604:1;1605:1;1604:0000;\
    1606:1;1606:0000;1607:1;1608:1;1609:1;1608:0000;1610:1;1611:1;1612:1;1611:0000;1613:1;1613\
    :0000;1614:1;1615:1;1616:1;1615:0000;1617:1;1618:1;1617:0000;1619:1;1620:1;1620:0000;1621:\
    1;1622:1;1623:1;1622:0000;1624:1;1625:1;1626:1;1625:0000;1627:1;1628:1;1628:0000;1601:00;1\
    603:00;1602:00;1602:100;1605:00;1604:00;1604:100;1606:00;1606:100;1607:00;1609:00;1608:00;\
    1608:100;1610:00;1612:00;1611:00;1611:100;1613:00;1613:100;1614:00;1616:00;1615:00;1615:10\
    0;1618:00;1617:00;1617:100;1619:00;1620:00;1620:100;1621:00;1623:00;1622:00;1622:100;1624:\
    00;1626:00;1625:00;1625:100;1627:00;1628:00;1628:100;1629:;1630:;1630:00;1630:100;1631:;16\
    31:00;1631:100;1632:;1632:00;1632:100;1633:;1634:;1634:00;1634:100;1635:;1636:;1636:00;163\
    6:100;1637:;1637:00;1637:100;1638:;1639:;1639:00;1639:100;1640:;1640:00;1640:100;1641:;164\
    2:;1642:00;1642:100;1643:;1644:;1644:00;1644:100;1645:;1646:;1646:00;1646:100;1647:;1648:;\
    1648:00;1648:100"
/-- The recorded number of reversed routes for row 041. -/
def RouteRow041Reversals : ℕ := 14

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 298) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow041Reversals j.val == 1)
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 298, RouteRow041Check j :=
  Scan326337.checkRow (w := 298) RouteRow041 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow041Reversals j == 1)
    (41, 41 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "1649:;1650:;1651:;1652:;1653:;1654:;1653:1\
    \x3b1654:1;1651:000;1652:000;1653:000;1654:000;1653:1000;1654:1000;1655:;1656:;1657:;1658:\
    \x3b1658:1;1659:;1660:;1661:;1661:1;1662:;1656:000;1660:000;1661:000;1661:1000;1657:000;16\
    58:000;1658:1000;1659:000;1662:000;1663:;1664:;1665:;1665:1;1666:;1664:000;1665:000;1665:1\
    000;1666:000;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674:;1675:;1670:000;1671:000;1672:\
    000;1673:000;1674:000;1675:000;1676:;1677:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:\
    \x3b1677:000;1682:000;1683:000;1684:000;1678:000;1679:000;1680:000;1681:000;1685:000;1686:\
    \x3b1687:;1688:;1689:;1690:;1687:000;1688:000;1689:000;1690:000;1691:;1692:;1693:;1694:;16\
    95:;1693:000;1694:000;1695:000;1696:;1697:;1698:;1699:;1700:;1701:;1702:;1703:;1704:;1705:\
    \x3b1706:;1707:;1698:000;1703:000;1704:000;1705:000;1699:000;1700:000;1701:000;1702:000;17\
    06:000;1707:000;1708:;1709:;1710:;1711:;1712:;1709:000;1710:000;1711:000;1712:000;1713:;17\
    14:;1668:0;1669:1;1670:1;1671:1;1674:1;1675:1;1672:1;1673:1;1670:1000;1671:1000;1674:1000;\
    1675:1000;1672:1000;1673:1000;1676:1;1677:1;1678:1;1680:1;1679:1;1681:1;1682:1;1684:1;1683\
    :1;1685:1;1677:1000;1682:1000;1684:1000;1683:1000;1678:1000;1680:1000;1679:1000;1681:1000;\
    1685:1000;1686:1;1687:1;1689:1;1688:1;1690:1;1687:1000;1689:1000;1688:1000;1690:1000;1691:\
    1;1692:1;1693:1;1695:1;1694:1;1693:1000;1695:1000;1694:1000;1696:1;1697:1;1698:1;1699:1;17\
    01:1;1700:1;1702:1;1703:1;1705:1;1704:1;1706:1;1707:1;1698:1000;1703:1000;1705:1000;1704:1\
    000;1699:1000;1701:1000;1700:1000;1702:1000;1706:1000;1707:1000;1708:1;1709:1;1711:1;1710:\
    1;1712:1;1709:1000;1711:1000;1710:1000;1712:1000;1713:1;1714:1;1715:;1716:;1717:;1717:1;17\
    16:000;1717:000;1717:1000;1718:;1718:1;1719:;1720:;1721:;1721:1;1722:;1723:;1724:;1724:1;1\
    725:;1725:1;1719:000;1723:000;1724:000;1724:1000;1720:000;1721:000;1721:1000;1722:000;1725\
    :000;1725:1000;1726:;1727:;1728:;1728:1;1729:;1727:000;1728:000;1728:1000;1729:000;1730:;1\
    730:1;1731:;1732:;1733:;1733:1;1732:000;1733:000;1733:1000;1734:;1735:;1735:1;1736:;1737:;\
    1738:;1738:1;1739:;1740:;1741:;1741:1;1742:;1743:;1743:1;1736:000;1740:000;1741:000;1741:1\
    000;1737:000;1738:000;1738:1000;1739:000;1742:000;1743:000;1743:1000;1744:;1745:;1746:;174\
    6:1;1747:;1745:000;1746:000;1746:1000;1747:000;1748:;1749:;1749:1"
/-- The recorded number of reversed routes for row 046. -/
def RouteRow046Reversals : ℕ := 85070591730234615865843651857942052864

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 293) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow046Reversals j.val == 1)
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 293, RouteRow046Check j :=
  Scan326337.checkRow (w := 293) RouteRow046 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow046Reversals j == 1)
    (46, 46 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "1750:;1751:;1752:;1753:;1754:;1753:1;1754:\
    1;1751:000;1752:000;1753:000;1754:000;1753:1000;1754:1000;1755:;1756:;1757:;1758:;1758:1;1\
    759:;1760:;1761:;1761:1;1762:;1756:000;1760:000;1761:000;1761:1000;1757:000;1758:000;1758:\
    1000;1759:000;1762:000;1763:;1764:;1765:;1765:1;1766:;1764:000;1765:000;1765:1000;1766:000\
    \x3b1767:;1669:10;1768:;1769:;1770:;1771:;1772:;1773:;1774:;1769:000;1770:000;1771:000;177\
    2:000;1773:000;1774:000;1775:;1776:;1777:;1778:;1779:;1780:;1781:;1782:;1783:;1784:;1776:0\
    00;1781:000;1782:000;1783:000;1777:000;1778:000;1779:000;1780:000;1784:000;1785:;1786:;178\
    7:;1788:;1789:;1786:000;1787:000;1788:000;1789:000;1790:;1791:;1792:;1793:;1794:;1792:000;\
    1793:000;1794:000;1795:;1796:;1797:;1798:;1799:;1800:;1801:;1802:;1803:;1804:;1805:;1806:;\
    1797:000;1802:000;1803:000;1804:000;1798:000;1799:000;1800:000;1801:000;1805:000;1806:000;\
    1807:;1808:;1809:;1810:;1811:;1808:000;1809:000;1810:000;1811:000;1812:;1813:;1669:0;1768:\
    0;1769:1;1770:1;1773:1;1774:1;1771:1;1772:1;1769:1000;1770:1000;1773:1000;1774:1000;1771:1\
    000;1772:1000;1775:1;1776:1;1777:1;1779:1;1778:1;1780:1;1781:1;1783:1;1782:1;1784:1;1776:1\
    000;1781:1000;1783:1000;1782:1000;1777:1000;1779:1000;1778:1000;1780:1000;1784:1000;1785:1\
    \x3b1786:1;1788:1;1787:1;1789:1;1786:1000;1788:1000;1787:1000;1789:1000;1790:1;1791:1;1792\
    :1;1794:1;1793:1;1792:1000;1794:1000;1793:1000;1795:1;1796:1;1797:1;1798:1;1800:1;1799:1;1\
    801:1;1802:1;1804:1;1803:1;1805:1;1806:1;1797:1000;1802:1000;1804:1000;1803:1000;1798:1000\
    \x3b1800:1000;1799:1000;1801:1000;1805:1000;1806:1000;1807:1;1808:1;1810:1;1809:1;1811:1;1\
    808:1000;1810:1000;1809:1000;1811:1000;1812:1;1813:1;1814:;1815:;1816:;1816:1;1815:000;181\
    6:000;1816:1000;1817:;1817:1;1818:;1819:;1820:;1820:1;1821:;1822:;1823:;1823:1;1824:;1824:\
    1;1818:000;1822:000;1823:000;1823:1000;1819:000;1820:000;1820:1000;1821:000;1824:000;1824:\
    1000;1825:;1826:;1827:;1827:1;1828:;1826:000;1827:000;1827:1000;1828:000;1829:;1829:1;1830\
    :;1831:;1832:;1832:1;1831:000;1832:000;1832:1000;1833:;1834:;1834:1;1835:;1836:;1837:;1837\
    :1;1838:;1839:;1840:;1840:1;1841:;1842:;1842:1;1835:000;1839:000;1840:000;1840:1000;1836:0\
    00;1837:000;1837:1000;1838:000;1841:000;1842:000;1842:1000;1843:;1844:;1845:;1845:1;1846:;\
    1844:000;1845:000;1845:1000;1846:000;1847:;1848:;1848:1"
/-- The recorded number of reversed routes for row 047. -/
def RouteRow047Reversals : ℕ := 127605887595351923798765482184959590400

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 292) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow047Reversals j.val == 1)
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 292, RouteRow047Check j :=
  Scan326337.checkRow (w := 292) RouteRow047 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow047Reversals j == 1)
    (47, 47 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "1849:;1850:;1851:;1852:;1851:1;1852:1;1853\
    :;1854:;1855:;1856:;1855:1;1856:1;1857:;1858:;1859:;1860:;1860:1;1861:;1862:;1863:;1863:1;\
    1864:;1865:;1866:;1867:;1867:1;1868:;1869:;1869:1;1870:;1871:;1872:;1873:;1874:;1874:1;187\
    5:;1876:;1877:;1877:1;1878:;1879:;1672:001;1771:001;1880:;1881:;1882:;1883:;1884:;1885:;18\
    86:;1887:;1888:;1889:;1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897:;1898:;1899:;1900:;19\
    01:;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;1913:;1914:;1915:;19\
    16:;1917:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;1929:;1930:;19\
    31:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1939:;1940:;1941:;1942:;1943:;1944:;1945:;19\
    46:;1947:;1948:;1949:;1950:;1951:;1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959:;1960:;16\
    72:0000;1771:0000;1880:1;1881:1;1884:1;1885:1;1882:1;1883:1;1886:1;1887:1;1890:1;1891:1;18\
    88:0;1889:1;1892:1;1893:1;1894:1;1896:1;1895:1;1897:1;1898:1;1900:1;1899:1;1901:1;1902:1;1\
    903:1;1905:1;1904:1;1906:1;1908:1;1907:1;1909:1;1910:1;1911:1;1912:1;1914:1;1913:1;1915:1;\
    1916:1;1918:1;1917:1;1919:1;1920:1;1921:1;1922:1;1924:1;1923:1;1925:1;1927:1;1926:1;1928:1\
    \x3b1929:1;1930:1;1931:1;1933:1;1932:1;1934:1;1935:1;1937:1;1936:1;1938:1;1939:1;1940:1;19\
    41:1;1943:1;1942:1;1944:1;1946:1;1945:1;1947:1;1948:1;1949:1;1950:1;1951:1;1953:1;1952:1;1\
    954:1;1955:1;1957:1;1956:1;1958:1;1959:1;1960:1;1961:;1962:;1963:;1963:1;1964:;1965:;1965:\
    1;1966:;1966:1;1967:;1968:;1969:;1969:1;1970:;1971:;1972:;1972:1;1973:;1973:1;1974:;1975:;\
    1976:;1976:1;1977:;1978:;1978:1;1979:;1980:;1980:1;1981:;1982:;1983:;1983:1;1984:;1985:;19\
    86:;1986:1;1987:;1988:;1988:1;1989:;1990:;1991:;1991:1;1992:;1993:;1993:1;1994:;1995:;1995\
    :1;1996:;1997:;1998:;1998:1;1999:;2000:;2001:;2001:1;2002:;2003:;2003:1;2004:;2005:;2006:;\
    2006:1;2007:;2008:;2008:1;2009:;2010:;2011:;2011:1;2012:;2013:;2014:;2014:1;2015:;2016:;20\
    17:;2017:1;2018:;2019:;2020:;2020:1"
/-- The recorded number of reversed routes for row 048. -/
def RouteRow048Reversals : ℕ := 87176088875557922608523282248023188439040

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 291) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow048Reversals j.val == 1)
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 291, RouteRow048Check j :=
  Scan326337.checkRow (w := 291) RouteRow048 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow048Reversals j == 1)
    (48, 48 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "2021:;2022:;2023:;2022:1;2023:1;1854:000;2\
    024:;2025:;2026:;2025:1;2026:1;2027:;2028:;2029:;2030:;2030:1;2031:;2032:;2033:;2033:1;203\
    4:;2035:;2036:;2037:;2037:1;2038:;2039:;2039:1;2040:;2041:;2042:;2043:;2044:;2044:1;2045:;\
    2046:;2047:;2047:1;2048:;2049:;1673:001;1772:001;2050:;2051:;1883:001;2052:;2053:;2054:;20\
    55:;2056:;1889:10;2057:;2058:;2059:;2060:;2061:;2062:;2063:;2064:;2065:;2066:;2067:;2068:;\
    2069:;2070:;2071:;2072:;2073:;2074:;2075:;2076:;2077:;2078:;2079:;2080:;2081:;2082:;2083:;\
    2084:;2085:;2086:;2087:;2088:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;\
    2099:;2100:;2101:;2102:;2103:;2104:;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;\
    2114:;2115:;2116:;2117:;2118:;2119:;2120:;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;\
    1673:0000;1772:0000;2050:1;2051:1;2053:1;2054:1;1883:0000;2052:1;2055:1;2056:1;2058:1;2059\
    :1;1889:0;2057:0;2060:1;2061:1;2062:1;2064:1;2063:1;2065:1;2066:1;2068:1;2067:1;2069:1;207\
    0:1;2071:1;2073:1;2072:1;2074:1;2076:1;2075:1;2077:1;2078:1;2079:1;2080:1;2082:1;2081:1;20\
    83:1;2084:1;2086:1;2085:1;2087:1;2088:1;2089:1;2090:1;2092:1;2091:1;2093:1;2095:1;2094:1;2\
    096:1;2097:1;2098:1;2099:1;2101:1;2100:1;2102:1;2103:1;2105:1;2104:1;2106:1;2107:1;2108:1;\
    2109:1;2111:1;2110:1;2112:1;2114:1;2113:1;2115:1;2116:1;2117:1;2118:1;2119:1;2121:1;2120:1\
    \x3b2122:1;2123:1;2125:1;2124:1;2126:1;2127:1;2128:1;2129:;2130:;2131:;2131:1;2132:;2133:;\
    2133:1;2134:;2134:1;2135:;2136:;2137:;2137:1;2138:;2139:;2140:;2140:1;2141:;2141:1;2142:;2\
    143:;2144:;2144:1;2145:;2146:;2146:1;2147:;2148:;2148:1;2149:;2150:;2151:;2151:1;2152:;215\
    3:;2154:;2154:1;2155:;2156:;2156:1;2157:;2158:;2159:;2159:1;2160:;2161:;2161:1;2162:;2163:\
    \x3b2163:1;2164:;2165:;2166:;2166:1;2167:;2168:;2169:;2169:1;2170:;2171:;2171:1;2172:;2173\
    :;2174:;2174:1;2175:;2176:;2176:1;2177:;2178:;2179:;2179:1;2180:;2181:;2182:;2182:1;2183:;\
    2184:;2185:;2185:1;2186:;2187:;2188:;2188:1"
/-- The recorded number of reversed routes for row 049. -/
def RouteRow049Reversals : ℕ := 131380895103381084877812290984899885662240

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 290) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow049Reversals j.val == 1)
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 290, RouteRow049Check j :=
  Scan326337.checkRow (w := 290) RouteRow049 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow049Reversals j == 1)
    (49, 49 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "2189:;2190:;2191:;2192:;1855:000;2025:000;\
    2193:;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;2202:;2203:;2204:;2205:;2206:;2207:;\
    2208:;2209:;2210:;2211:;2212:;2213:;2214:;2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222:;\
    2223:;2224:;2225:;1670:001;1769:001;2226:;2227:;1880:001;2050:001;2228:;2229:;2230:;2231:;\
    1886:10;2055:10;2232:;2233:;2234:;2235:;2236:;2237:;2238:;2239:;2240:;2241:;2242:;2243:;22\
    44:;2245:;2246:;2247:;2248:;2249:;2250:;2251:;2252:;2253:;2254:;2255:;2256:;2257:;2258:;22\
    59:;2260:;2261:;2262:;2263:;2264:;2265:;2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;22\
    74:;2275:;2276:;2277:;2278:;2279:;2280:;2281:;2282:;2283:;2284:;2285:;2286:;2287:;2288:;22\
    89:;2290:;2291:;2292:;2293:;2294:;2295:;2296:;2297:;2298:;2299:;2300:;2301:;2302:;1674:000\
    0;1773:0000;2228:0000;2303:;2304:;2305:;1884:0000;2053:0000;2232:0;2306:;2307:;2308:;1890:\
    0;2058:0;2309:;2310:;2311:;2312:;2313:;2314:;2315:;2316:;2317:;2318:;2319:;2320:;2321:;232\
    2:;2323:;2324:;2325:;2326:;2327:;2328:;2329:;2330:;2331:;2332:;2333:;2334:;2335:;2336:;233\
    7:;2338:;2339:;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2347:;2348:;2349:;2350:;2351:;235\
    2:;2353:;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;2362:;2363:;2364:;2365:;2366:;236\
    7:;2368:;2369:;2370:;2371:;2372:;2373:;2374:;2375:;2376:;2377:;2378:;2379:;2380:;2381:;238\
    2:;2383:;2384:;2385:;2386:;2387:;2388:;2389:;2390:;2391:;2392:;2393:;2394:;2395:;2396:;239\
    7:;2398:;2399:;2400:;2401:;2402:;2403:;2404:;2405:;2406:;2407:;2408:;2409:;2410:;2411:;241\
    2:;2413:;2414:;2415:;2416:;2417:;2418:;2419:;2420:;2421:;2422:;2423:;2424:;2425:;2426:;242\
    7:;2428:;2429:;2430:;2431:;2432:;2433:;2434:;2435:;2436:;2437:;2438:;2439:;2440:;2441:;244\
    2:;2443:;2444:;2445:;2446:;2447:;2448:;2449:;2450:;2451:;2452:;2453:;2454:;2455:;2456:;245\
    7:;2458:;2459:;2460:;2461:"
/-- The recorded number of reversed routes for row 050. -/
def RouteRow050Reversals : ℕ := 67753409401148731873652855193497130500144

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 289) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow050Reversals j.val == 1)
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 289, RouteRow050Check j :=
  Scan326337.checkRow (w := 289) RouteRow050 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow050Reversals j == 1)
    (50, 50 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "2462:;2192:1;2463:;1856:000;2026:000;2194:\
    000;2464:;2196:1000;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473:;2474:;2475:;2476\
    :;2477:;2478:;2479:;2480:;2481:;2482:;2483:;2484:;2485:;2486:;2487:;2488:;2489:;2490:;2491\
    :;2492:;2493:;2494:;1671:001;1770:001;2227:001;2495:;1881:001;2051:001;2303:00;2496:;2231:\
    10;2497:;1887:10;2056:10;2306:101;2498:;2499:;2500:;2501:;2502:;2503:;2504:;2505:;2506:;25\
    07:;2508:;2509:;2510:;2511:;2512:;2513:;2514:;2515:;2516:;2517:;2518:;2519:;2520:;2521:;25\
    22:;2523:;2524:;2525:;2526:;2527:;2528:;2529:;2530:;2531:;2532:;2533:;2534:;2535:;2536:;25\
    37:;2538:;2539:;2540:;2541:;2542:;2543:;2544:;2545:;2546:;2547:;2548:;2549:;2550:;2551:;25\
    52:;2553:;2554:;2555:;2556:;2557:;2558:;2559:;2560:;2561:;2562:;2563:;2564:;2565:;2566:;25\
    67:;1675:0000;1774:0000;2229:0000;2496:0000;2305:100;2568:;1885:0000;2054:0000;2233:0;2498\
    :0;2308:01;2569:;1891:0;2059:0;2570:;2571:;2572:;2573:;2574:;2575:;2576:;2577:;2578:;2579:\
    \x3b2580:;2581:;2582:;2583:;2584:;2585:;2586:;2587:;2588:;2589:;2590:;2591:;2592:;2593:;25\
    94:;2595:;2596:;2597:;2598:;2599:;2600:;2601:;2602:;2603:;2604:;2605:;2606:;2607:;2608:;26\
    09:;2610:;2611:;2612:;2613:;2614:;2615:;2616:;2617:;2618:;2619:;2620:;2621:;2622:;2623:;26\
    24:;2625:;2626:;2627:;2628:;2629:;2630:;2631:;2632:;2633:;2634:;2635:;2636:;2637:;2638:;26\
    39:;2640:;2641:;2642:;2643:;2644:;2645:;2646:;2647:;2648:;2649:;2650:;2651:;2652:;2653:;26\
    54:;2655:;2656:;2657:;2658:;2659:;2660:;2661:;2662:;2663:;2664:;2665:;2666:;2667:;2668:;26\
    69:;2670:;2671:;2672:;2673:;2674:;2675:;2676:;2677:;2678:;2679:;2680:;2681:;2682:;2683:;26\
    84:;2685:;2686:;2687:;2688:;2689:;2690:;2691:;2692:;2693:;2694:;2695:;2696:;2697:;2698:;26\
    99:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707:;2708:;2709:;2710:;2711:;2712:;2713:;27\
    14:;2715:;2716:;2717:;2718:;2719:;2720:;2721:;2722:"
/-- The recorded number of reversed routes for row 051. -/
def RouteRow051Reversals : ℕ := 38023896047423303460286306839783589019834

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 288) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow051Reversals j.val == 1)
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 288, RouteRow051Check j :=
  Scan326337.checkRow (w := 288) RouteRow051 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow051Reversals j == 1)
    (51, 51 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "2723:;2724:;2725:;2726:;2726:1;2727:;2728:\
    \x3b2729:;2729:1;2730:;2724:000;2728:000;2729:000;2729:1000;2725:000;2726:000;2726:1000;27\
    27:000;2730:000;2731:;2732:;2733:;2733:1;2734:;2732:000;2733:000;2733:1000;2734:000;2735:;\
    1676:10;1775:10;2234:001;2499:001;1892:001;2060:001;2309:00;2570:00;2234:10;2499:10;1892:1\
    0;2060:10;2309:101;2570:101;2736:;2737:;2738:;2739:;2740:;2741:;2742:;2743:;2744:;2745:;27\
    37:000;2742:000;2743:000;2744:000;2738:000;2739:000;2740:000;2741:000;2745:000;2746:;2747:\
    \x3b2748:;2749:;2750:;2747:000;2748:000;2749:000;2750:000;2751:;2752:;2753:;2754:;2755:;27\
    53:000;2754:000;2755:000;2756:;2757:;2758:;2759:;2760:;2761:;2762:;2763:;2764:;2765:;2766:\
    \x3b2767:;2758:000;2763:000;2764:000;2765:000;2759:000;2760:000;2761:000;2762:000;2766:000\
    \x3b2767:000;2768:;2769:;2770:;2771:;2772:;2769:000;2770:000;2771:000;2772:000;2773:;2774:\
    \x3b1676:0;1775:0;2234:0000;2499:0000;2309:100;2570:100;1892:0000;2060:0000;2234:0;2499:0;\
    2309:01;2570:01;1892:0;2060:0;2736:0;2737:1;2738:1;2740:1;2739:1;2741:1;2742:1;2744:1;2743\
    :1;2745:1;2737:1000;2742:1000;2744:1000;2743:1000;2738:1000;2740:1000;2739:1000;2741:1000;\
    2745:1000;2746:1;2747:1;2749:1;2748:1;2750:1;2747:1000;2749:1000;2748:1000;2750:1000;2751:\
    1;2752:1;2753:1;2755:1;2754:1;2753:1000;2755:1000;2754:1000;2756:1;2757:1;2758:1;2759:1;27\
    61:1;2760:1;2762:1;2763:1;2765:1;2764:1;2766:1;2767:1;2758:1000;2763:1000;2765:1000;2764:1\
    000;2759:1000;2761:1000;2760:1000;2762:1000;2766:1000;2767:1000;2768:1;2769:1;2771:1;2770:\
    1;2772:1;2769:1000;2771:1000;2770:1000;2772:1000;2773:1;2774:1;2775:;2776:;2777:;2777:1;27\
    76:000;2777:000;2777:1000;2778:;2778:1;2779:;2780:;2781:;2781:1;2782:;2783:;2784:;2784:1;2\
    785:;2785:1;2779:000;2783:000;2784:000;2784:1000;2780:000;2781:000;2781:1000;2782:000;2785\
    :000;2785:1000;2786:;2787:;2788:;2788:1;2789:;2787:000;2788:000;2788:1000;2789:000;2790:;2\
    790:1;2791:;2792:;2793:;2793:1;2792:000;2793:000;2793:1000;2794:;2795:;2795:1;2796:;2797:;\
    2798:;2798:1;2799:;2800:;2801:;2801:1;2802:;2803:;2803:1;2796:000;2800:000;2801:000;2801:1\
    000;2797:000;2798:000;2798:1000;2799:000;2802:000;2803:000;2803:1000;2804:;2805:;2806:;280\
    6:1;2807:;2805:000;2806:000;2806:1000;2807:000;2808:;2809:;2809:1"
/-- The recorded number of reversed routes for row 060. -/
def RouteRow060Reversals : ℕ := 170135991163610696904058782015111036928

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 279) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow060Reversals j.val == 1)
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 279, RouteRow060Check j :=
  Scan326337.checkRow (w := 279) RouteRow060 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow060Reversals j == 1)
    (60, 60 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "2810:;2811:;2812:;2812:1;2813:;2814:;2815:\
    \x3b2815:1;2816:;2817:;2818:;2819:;2819:1;2820:;2821:;2821:1;2822:;2823:;2824:;2825:;2826:\
    \x3b2826:1;2827:;2828:;2829:;2829:1;2830:;2831:;1677:001;1776:001;2235:001;2500:001;1893:0\
    01;2061:001;2310:00;2571:00;2244:10;2509:10;1902:10;2070:10;2319:101;2580:101;2737:001;283\
    2:;2833:;2834:;2835:;2836:;2837:;2838:;2839:;2840:;2841:;2842:;2843:;2844:;2845:;2846:;284\
    7:;2848:;2849:;2850:;2851:;2852:;2853:;2854:;2855:;2856:;2857:;2858:;2859:;2860:;2861:;286\
    2:;2863:;2864:;2865:;2866:;2867:;2868:;2869:;2870:;2871:;2872:;2873:;2874:;2875:;2876:;287\
    7:;2878:;2879:;2880:;2881:;2882:;2883:;2884:;2885:;2886:;2887:;2888:;2889:;2890:;2891:;289\
    2:;2893:;2894:;2895:;2896:;2897:;2898:;2899:;1677:0000;1776:0000;2235:0000;2500:0000;2310:\
    100;2571:100;1893:0000;2061:0000;2244:0;2509:0;2319:01;2580:01;1902:0;2070:0;2737:0000;283\
    2:1;2833:1;2835:1;2834:1;2836:1;2837:1;2839:1;2838:1;2840:1;2841:0;2842:1;2844:1;2843:1;28\
    45:1;2847:1;2846:1;2848:1;2849:1;2850:1;2851:1;2853:1;2852:1;2854:1;2855:1;2857:1;2856:1;2\
    858:1;2859:1;2860:1;2861:1;2863:1;2862:1;2864:1;2866:1;2865:1;2867:1;2868:1;2869:1;2870:1;\
    2872:1;2871:1;2873:1;2874:1;2876:1;2875:1;2877:1;2878:1;2879:1;2880:1;2882:1;2881:1;2883:1\
    \x3b2885:1;2884:1;2886:1;2887:1;2888:1;2889:1;2890:1;2892:1;2891:1;2893:1;2894:1;2896:1;28\
    95:1;2897:1;2898:1;2899:1;2900:;2901:;2902:;2902:1;2903:;2904:;2904:1;2905:;2905:1;2906:;2\
    907:;2908:;2908:1;2909:;2910:;2911:;2911:1;2912:;2912:1;2913:;2914:;2915:;2915:1;2916:;291\
    7:;2917:1;2918:;2919:;2919:1;2920:;2921:;2922:;2922:1;2923:;2924:;2925:;2925:1;2926:;2927:\
    \x3b2927:1;2928:;2929:;2930:;2930:1;2931:;2932:;2932:1;2933:;2934:;2934:1;2935:;2936:;2937\
    :;2937:1;2938:;2939:;2940:;2940:1;2941:;2942:;2942:1;2943:;2944:;2945:;2945:1;2946:;2947:;\
    2947:1;2948:;2949:;2950:;2950:1;2951:;2952:;2953:;2953:1;2954:;2955:;2956:;2956:1;2957:;29\
    58:;2959:;2959:1"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ := 43641210961461928671763979146671933095936

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 278) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 278, RouteRow061Check j :=
  Scan326337.checkRow (w := 278) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 61 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "2960:;2961:;2961:1;2962:;2963:;2964:;2964:\
    1;2965:;2820:000;2966:;2967:;2967:1;2968:;2969:;2969:1;2970:;2971:;2972:;2973:;2974:;2974:\
    1;2975:;2976:;2977:;2977:1;2978:;2979:;1679:001;1778:001;2237:001;2502:001;1895:001;2063:0\
    01;2313:00;2574:00;2249:10;2514:10;1907:10;2075:10;2325:101;2586:101;2739:001;2834:001;298\
    0:;2981:;2982:;2983:;2984:;2985:;2986:;2987:;2846:10;2988:;2989:;2990:;2991:;2992:;2993:;2\
    994:;2995:;2996:;2997:;2998:;2999:;3000:;3001:;3002:;3003:;3004:;3005:;3006:;3007:;3008:;3\
    009:;3010:;3011:;3012:;3013:;3014:;3015:;3016:;3017:;3018:;3019:;3020:;3021:;3022:;3023:;3\
    024:;3025:;3026:;3027:;3028:;3029:;3030:;3031:;3032:;3033:;3034:;3035:;3036:;3037:;3038:;3\
    039:;3040:;3041:;3042:;3043:;3044:;3045:;1679:0000;1778:0000;2237:0000;2502:0000;2313:100;\
    2574:100;1895:0000;2063:0000;2249:0;2514:0;2325:01;2586:01;1907:0;2075:0;2739:0000;2834:00\
    00;2980:1;2982:1;2981:1;2983:1;2984:1;2986:1;2985:1;2987:1;2846:0;2988:1;2990:1;2989:1;299\
    1:1;2993:1;2992:0;2994:1;2995:1;2996:1;2997:1;2999:1;2998:1;3000:1;3001:1;3003:1;3002:1;30\
    04:1;3005:1;3006:1;3007:1;3009:1;3008:1;3010:1;3012:1;3011:1;3013:1;3014:1;3015:1;3016:1;3\
    018:1;3017:1;3019:1;3020:1;3022:1;3021:1;3023:1;3024:1;3025:1;3026:1;3028:1;3027:1;3029:1;\
    3031:1;3030:1;3032:1;3033:1;3034:1;3035:1;3036:1;3038:1;3037:1;3039:1;3040:1;3042:1;3041:1\
    \x3b3043:1;3044:1;3045:1;3046:;3047:;3048:;3048:1;3049:;3050:;3050:1;3051:;3051:1;3052:;30\
    53:;3054:;3054:1;3055:;3056:;3057:;3057:1;3058:;3058:1;3059:;3060:;3061:;3061:1;3062:;3063\
    :;3063:1;3064:;3065:;3065:1;3066:;3067:;3068:;3068:1;3069:;3070:;3071:;3071:1;3072:;3073:;\
    3073:1;3074:;3075:;3076:;3076:1;3077:;3078:;3078:1;3079:;3080:;3080:1;3081:;3082:;3083:;30\
    83:1;3084:;3085:;3086:;3086:1;3087:;3088:;3088:1;3089:;3090:;3091:;3091:1;3092:;3093:;3093\
    :1;3094:;3095:;3096:;3096:1;3097:;3098:;3099:;3099:1;3100:;3101:;3102:;3102:1;3103:;3104:;\
    3105:;3105:1"
/-- The recorded number of reversed routes for row 062. -/
def RouteRow062Reversals : ℕ := 1415659715684760027989797305695985391894784

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 277) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow062Reversals j.val == 1)
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 277, RouteRow062Check j :=
  Scan326337.checkRow (w := 277) RouteRow062 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow062Reversals j == 1)
    (62, 62 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "3106:;3107:;3108:;3109:;3110:;3111:;3112:;\
    2821:000;3113:;3114:;3115:;2969:000;3116:;3117:;3118:;3119:;3120:;3121:;3122:;3123:;3124:;\
    3125:;3126:;3127:;3128:;3129:;1678:001;1777:001;2236:001;2501:001;1894:001;2062:001;2311:0\
    0;2572:00;2248:10;2513:10;1906:10;2074:10;2323:101;2584:101;2738:001;2833:001;3130:;2980:0\
    01;3131:;3132:;3133:;3134:;3135:;3136:;2845:10;3137:;3138:;3139:;3140:;2991:10;3141:;3142:\
    \x3b3143:;3144:;3145:;3146:;3147:;3148:;3149:;3150:;3151:;3152:;3153:;3154:;3155:;3156:;31\
    57:;3158:;3159:;3160:;3161:;3162:;3163:;3164:;3165:;3166:;3167:;3168:;3169:;3170:;3171:;31\
    72:;3173:;3174:;3175:;3176:;3177:;3178:;3179:;3180:;3181:;3182:;3183:;3184:;3185:;3186:;31\
    87:;3188:;3189:;3190:;3191:;3192:;3193:;1680:0000;1779:0000;2238:0000;2503:0000;2312:100;2\
    573:100;1896:0000;2064:0000;2250:0;2515:0;2324:01;2585:01;1908:0;2076:0;2740:0000;2835:000\
    0;3131:0000;3194:;2982:0000;3195:;3196:;3197:;3198:;3199:;2847:0;3200:;3201:;3202:;3141:0;\
    3203:;2993:0;3204:;3205:;3206:;3207:;3208:;3209:;3210:;3211:;3212:;3213:;3214:;3215:;3216:\
    \x3b3217:;3218:;3219:;3220:;3221:;3222:;3223:;3224:;3225:;3226:;3227:;3228:;3229:;3230:;32\
    31:;3232:;3233:;3234:;3235:;3236:;3237:;3238:;3239:;3240:;3241:;3242:;3243:;3244:;3245:;32\
    46:;3247:;3248:;3249:;3250:;3251:;3252:;3253:;3254:;3255:;3256:;3257:;3258:;3259:;3260:;32\
    61:;3262:;3263:;3264:;3265:;3266:;3267:;3268:;3269:;3270:;3271:;3272:;3273:;3274:;3275:;32\
    76:;3277:;3278:;3279:;3280:;3281:;3282:;3283:;3284:;3285:;3286:;3287:;3288:;3289:;3290:;32\
    91:;3292:;3293:;3294:;3295:;3296:;3297:;3298:;3299:;3300:;3301:;3302:;3303:;3304:;3305:;33\
    06:;3307:;3308:;3309:;3310:;3311:;3312:;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;33\
    21:;3322:;3323:;3324:;3325:;3326:;3327:;3328:;3329:;3330:;3331:;3332:;3333:;3334:;3335:;33\
    36:;3337:;3338:;3339:"
/-- The recorded number of reversed routes for row 063. -/
def RouteRow063Reversals : ℕ := 882267106185226093827811097020295987333248

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 276) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 276, RouteRow063Check j :=
  Scan326337.checkRow (w := 276) RouteRow063 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow063Reversals j == 1)
    (63, 63 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "3340:;3341:;3342:;3342:1;3343:;2822:000;33\
    44:;3345:;3345:1;2970:000;3118:000;3118:1000;3346:;3347:;3348:;3349:;3350:;3350:1;3351:;33\
    52:;3353:;3353:1;3354:;3355:;1681:001;1780:001;2239:001;2504:001;1897:001;2065:001;2314:00\
    \x3b2575:00;2251:10;2516:10;1909:10;2077:10;2326:101;2587:101;2741:001;2836:001;3132:001;2\
    983:001;3195:00;3356:;3357:;3358:;3359:;3360:;2848:10;3361:;3362:;3363:;3142:10;2994:10;32\
    04:101;3364:;3365:;3366:;3367:;3368:;3369:;3370:;3371:;3372:;3373:;3374:;3375:;3376:;3377:\
    \x3b3378:;3379:;3380:;3381:;3382:;3383:;3384:;3385:;3386:;3387:;3388:;3389:;3390:;3391:;33\
    92:;3393:;3394:;3395:;3396:;3397:;3398:;3399:;3400:;3401:;3402:;3403:;3404:;3405:;3406:;34\
    07:;3408:;3409:;3410:;3411:;3412:;3413:;3414:;3415:;1681:0000;1780:0000;2239:0000;2504:000\
    0;2314:100;2575:100;1897:0000;2065:0000;2251:0;2516:0;2326:01;2587:01;1909:0;2077:0;2741:0\
    000;2836:0000;3132:0000;3195:100;2983:0000;3356:1;3357:1;3359:1;3358:1;3360:1;2848:0;3361:\
    1;3363:1;3362:1;3142:0;3204:01;2994:0;3364:0;3365:1;3366:1;3367:1;3369:1;3368:1;3370:1;337\
    1:1;3373:1;3372:1;3374:1;3375:1;3376:1;3377:1;3379:1;3378:1;3380:1;3382:1;3381:1;3383:1;33\
    84:1;3385:1;3386:1;3388:1;3387:1;3389:1;3390:1;3392:1;3391:1;3393:1;3394:1;3395:1;3396:1;3\
    398:1;3397:1;3399:1;3401:1;3400:1;3402:1;3403:1;3404:1;3405:1;3406:1;3408:1;3407:1;3409:1;\
    3410:1;3412:1;3411:1;3413:1;3414:1;3415:1;3416:;3417:;3418:;3418:1;3419:;3420:;3420:1;3421\
    :;3421:1;3422:;3423:;3424:;3424:1;3425:;3426:;3427:;3427:1;3428:;3428:1;3429:;3430:;3431:;\
    3431:1;3432:;3433:;3433:1;3434:;3435:;3435:1;3436:;3437:;3438:;3438:1;3439:;3440:;3441:;34\
    41:1;3442:;3443:;3443:1;3444:;3445:;3446:;3446:1;3447:;3448:;3448:1;3449:;3450:;3450:1;345\
    1:;3452:;3453:;3453:1;3454:;3455:;3456:;3456:1;3457:;3458:;3458:1;3459:;3460:;3461:;3461:1\
    \x3b3462:;3463:;3463:1;3464:;3465:;3466:;3466:1;3467:;3468:;3469:;3469:1;3470:;3471:;3472:\
    \x3b3472:1;3473:;3474:;3475:;3475:1"
/-- The recorded number of reversed routes for row 065. -/
def RouteRow065Reversals : ℕ := 656149473853040315344038755204197488004640

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 274) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow065Reversals j.val == 1)
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 274, RouteRow065Check j :=
  Scan326337.checkRow (w := 274) RouteRow065 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow065Reversals j == 1)
    (65, 65 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "3476:;3477:;3477:1;3478:;2818:000;3479:;34\
    80:;3480:1;2966:000;3113:000;3113:1000;3344:000;3481:;3482:;3483:;3484:;3484:1;3485:;3486:\
    \x3b3487:;3487:1;3488:;3489:;1683:001;1782:001;2241:001;2506:001;1899:001;2067:001;2317:00\
    \x3b2578:00;2246:10;2511:10;1904:10;2072:10;2322:101;2583:101;2743:001;2838:001;3134:001;2\
    985:001;3198:00;3358:001;3490:;3491:;3492:;3493:;2843:10;3494:;3495:;3496:;3138:10;2989:10\
    \x3b3202:101;3362:10;3497:;3498:;3499:;3500:;3501:;3502:;3503:;3504:;3505:;3506:;3507:;350\
    8:;3509:;3510:;3511:;3512:;3513:;3514:;3515:;3516:;3517:;3518:;3519:;3520:;3521:;3522:;352\
    3:;3524:;3525:;3526:;3527:;3528:;3529:;3530:;3531:;3532:;3533:;3534:;3535:;3536:;3537:;353\
    8:;3539:;3540:;3541:;3542:;3543:;3544:;3545:;3546:;3547:;1683:0000;1782:0000;2241:0000;250\
    6:0000;2317:100;2578:100;1899:0000;2067:0000;2246:0;2511:0;2322:01;2583:01;1904:0;2072:0;2\
    743:0000;2838:0000;3134:0000;3198:100;2985:0000;3358:0000;3490:1;3492:1;3491:1;3493:1;2843\
    :0;3494:1;3496:1;3495:0;3138:0;3202:01;2989:0;3362:0;3497:1;3498:1;3499:1;3501:1;3500:1;35\
    02:1;3503:1;3505:1;3504:1;3506:1;3507:1;3508:1;3509:1;3511:1;3510:1;3512:1;3514:1;3513:1;3\
    515:1;3516:1;3517:1;3518:1;3520:1;3519:1;3521:1;3522:1;3524:1;3523:1;3525:1;3526:1;3527:1;\
    3528:1;3530:1;3529:1;3531:1;3533:1;3532:1;3534:1;3535:1;3536:1;3537:1;3538:1;3540:1;3539:1\
    \x3b3541:1;3542:1;3544:1;3543:1;3545:1;3546:1;3547:1;3548:;3549:;3550:;3550:1;3551:;3552:;\
    3552:1;3553:;3553:1;3554:;3555:;3556:;3556:1;3557:;3558:;3559:;3559:1;3560:;3560:1;3561:;3\
    562:;3563:;3563:1;3564:;3565:;3565:1;3566:;3567:;3567:1;3568:;3569:;3570:;3570:1;3571:;357\
    2:;3573:;3573:1;3574:;3575:;3575:1;3576:;3577:;3578:;3578:1;3579:;3580:;3580:1;3581:;3582:\
    \x3b3582:1;3583:;3584:;3585:;3585:1;3586:;3587:;3588:;3588:1;3589:;3590:;3590:1;3591:;3592\
    :;3593:;3593:1;3594:;3595:;3595:1;3596:;3597:;3598:;3598:1;3599:;3600:;3601:;3601:1;3602:;\
    3603:;3604:;3604:1;3605:;3606:;3607:;3607:1"
/-- The recorded number of reversed routes for row 066. -/
def RouteRow066Reversals : ℕ := 339006307963855305810780304884640853790480

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 273) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 273, RouteRow066Check j :=
  Scan326337.checkRow (w := 273) RouteRow066 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow066Reversals j == 1)
    (66, 66 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 067. -/
def RouteRow067 : Array (Route 2) := doubleRoutes% "3608:;3609:;3610:;2819:000;3480:000;3611:;\
    3612:;2967:000;3114:000;3115:1000;3345:000;3613:;3614:;3615:;3616:;3617:;3618:;3619:;3620:\
    \x3b3621:;3622:;3623:;1682:001;1781:001;2240:001;2505:001;1898:001;2066:001;2315:00;2576:0\
    0;2245:10;2510:10;1903:10;2071:10;2320:101;2581:101;2742:001;2837:001;3133:001;2984:001;31\
    96:00;3357:001;3624:;3490:001;3625:;3626:;2842:10;3627:;3494:10;3628:;3137:10;2988:10;3200\
    :101;3361:10;3629:;3630:;3631:;3632:;3633:;3634:;3635:;3636:;3637:;3638:;3639:;3640:;3641:\
    \x3b3642:;3643:;3644:;3645:;3646:;3647:;3648:;3649:;3650:;3651:;3652:;3653:;3654:;3655:;36\
    56:;3657:;3658:;3659:;3660:;3661:;3662:;3663:;3664:;3665:;3666:;3667:;3668:;3669:;3670:;36\
    71:;3672:;3673:;3674:;3675:;3676:;3677:;3678:;3679:;1684:0000;1783:0000;2242:0000;2507:000\
    0;2316:100;2577:100;1900:0000;2068:0000;2247:0;2512:0;2321:01;2582:01;1905:0;2073:0;2744:0\
    000;2839:0000;3135:0000;3197:100;2986:0000;3359:0000;3625:0000;3680:;3492:0000;3681:;2844:\
    0;3628:0;3682:;3496:0;3139:0;3201:01;2990:0;3363:0;3683:;3684:;3685:;3686:;3687:;3688:;368\
    9:;3690:;3691:;3692:;3693:;3694:;3695:;3696:;3697:;3698:;3699:;3700:;3701:;3702:;3703:;370\
    4:;3705:;3706:;3707:;3708:;3709:;3710:;3711:;3712:;3713:;3714:;3715:;3716:;3717:;3718:;371\
    9:;3720:;3721:;3722:;3723:;3724:;3725:;3726:;3727:;3728:;3729:;3730:;3731:;3732:;3733:;373\
    4:;3735:;3736:;3737:;3738:;3739:;3740:;3741:;3742:;3743:;3744:;3745:;3746:;3747:;3748:;374\
    9:;3750:;3751:;3752:;3753:;3754:;3755:;3756:;3757:;3758:;3759:;3760:;3761:;3762:;3763:;376\
    4:;3765:;3766:;3767:;3768:;3769:;3770:;3771:;3772:;3773:;3774:;3775:;3776:;3777:;3778:;377\
    9:;3780:;3781:;3782:;3783:;3784:;3785:;3786:;3787:;3788:;3789:;3790:;3791:;3792:;3793:;379\
    4:;3795:;3796:;3797:;3798:;3799:;3800:;3801:;3802:;3803:;3804:;3805:;3806:;3807:;3808:;380\
    9:;3810:;3811:;3812:;3813:;3814:;3815:;3816:;3817:"
/-- The recorded number of reversed routes for row 067. -/
def RouteRow067Reversals : ℕ := 171076959928936993298908260291963424606104

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 272) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow067Reversals j.val == 1)
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 272, RouteRow067Check j :=
  Scan326337.checkRow (w := 272) RouteRow067 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow067Reversals j == 1)
    (67, 67 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "3818:;2823:000;3481:000;3613:000;3613:1000\
    \x3b2971:000;3119:000;3119:1000;3347:000;3819:;3820:;3821:;3822:;3822:1;3823:;3824:;3825:;\
    3825:1;3826:;3827:;1685:001;1784:001;2243:001;2508:001;1901:001;2069:001;2318:00;2579:00;2\
    252:10;2517:10;1910:10;2078:10;2327:101;2588:101;2745:001;2840:001;3136:001;2987:001;3199:\
    00;3360:001;3626:001;3493:001;3681:00;3828:;2849:10;3629:10;3497:10;3683:101;3143:10;2995:\
    10;3205:101;3365:10;3829:;3830:;3831:;3832:;3833:;3834:;3835:;3836:;3837:;3838:;3839:;3840\
    :;3841:;3842:;3843:;3844:;3845:;3846:;3847:;3848:;3849:;3850:;3851:;3852:;3853:;3854:;3855\
    :;3856:;3857:;3858:;3859:;3860:;3861:;3862:;3863:;3864:;3865:;3866:;3867:;3868:;3869:;3870\
    :;3871:;3872:;3873:;3874:;3875:;3876:;3877:;3878:;3879:;1685:0000;1784:0000;2243:0000;2508\
    :0000;2318:100;2579:100;1901:0000;2069:0000;2252:0;2517:0;2327:01;2588:01;1910:0;2078:0;27\
    45:0000;2840:0000;3136:0000;3199:100;2987:0000;3360:0000;3626:0000;3681:100;3493:0000;3828\
    :1;2849:0;3629:0;3683:01;3497:0;3143:0;3205:01;2995:0;3365:0;3829:0;3830:1;3831:1;3833:1;3\
    832:1;3834:1;3835:1;3837:1;3836:1;3838:1;3839:1;3840:1;3841:1;3843:1;3842:1;3844:1;3846:1;\
    3845:1;3847:1;3848:1;3849:1;3850:1;3852:1;3851:1;3853:1;3854:1;3856:1;3855:1;3857:1;3858:1\
    \x3b3859:1;3860:1;3862:1;3861:1;3863:1;3865:1;3864:1;3866:1;3867:1;3868:1;3869:1;3870:1;38\
    72:1;3871:1;3873:1;3874:1;3876:1;3875:1;3877:1;3878:1;3879:1;3880:;3881:;3882:;3882:1;3883\
    :;3884:;3884:1;3885:;3885:1;3886:;3887:;3888:;3888:1;3889:;3890:;3891:;3891:1;3892:;3892:1\
    \x3b3893:;3894:;3895:;3895:1;3896:;3897:;3897:1;3898:;3899:;3899:1;3900:;3901:;3902:;3902:\
    1;3903:;3904:;3905:;3905:1;3906:;3907:;3907:1;3908:;3909:;3910:;3910:1;3911:;3912:;3912:1;\
    3913:;3914:;3914:1;3915:;3916:;3917:;3917:1;3918:;3919:;3920:;3920:1;3921:;3922:;3922:1;39\
    23:;3924:;3925:;3925:1;3926:;3927:;3927:1;3928:;3929:;3930:;3930:1;3931:;3932:;3933:;3933:\
    1;3934:;3935:;3936:;3936:1;3937:;3938:;3939:;3939:1"
/-- The recorded number of reversed routes for row 069. -/
def RouteRow069Reversals : ℕ := 87027215329888807228932225133504627737086

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 270) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 270, RouteRow069Check j :=
  Scan326337.checkRow (w := 270) RouteRow069 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow069Reversals j == 1)
    (69, 69 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 079. -/
def RouteRow079 : Array (Route 2) := doubleRoutes% "3940:;3941:;3942:;3942:1;3943:;3941:000;39\
    42:000;3942:1000;3943:000;3944:;1686:10;1785:10;2253:001;2518:001;1911:001;2079:001;2328:0\
    0;2589:00;2253:10;2518:10;1911:10;2079:10;2328:101;2589:101;2746:10;2850:001;3144:001;2996\
    :001;3206:00;3366:001;3630:001;3498:001;3684:00;3830:001;2850:10;3630:10;3498:10;3684:101;\
    3144:10;2996:10;3206:101;3366:10;3830:10;3945:;3946:;3947:;3948:;3949:;3946:000;3947:000;3\
    948:000;3949:000;3950:;3951:;3952:;3953:;3954:;3952:000;3953:000;3954:000;3955:;3956:;3957\
    :;3958:;3959:;3960:;3961:;3962:;3963:;3964:;3965:;3966:;3957:000;3962:000;3963:000;3964:00\
    0;3958:000;3959:000;3960:000;3961:000;3965:000;3966:000;3967:;3968:;3969:;3970:;3971:;3968\
    :000;3969:000;3970:000;3971:000;3972:;3973:;1686:0;1785:0;2253:0000;2518:0000;2328:100;258\
    9:100;1911:0000;2079:0000;2253:0;2518:0;2328:01;2589:01;1911:0;2079:0;2746:0;2850:0000;314\
    4:0000;3206:100;2996:0000;3366:0000;3630:0000;3684:100;3498:0000;3830:0000;2850:0;3630:0;3\
    684:01;3498:0;3144:0;3206:01;2996:0;3366:0;3830:0;3945:0;3946:1;3948:1;3947:1;3949:1;3946:\
    1000;3948:1000;3947:1000;3949:1000;3950:1;3951:1;3952:1;3954:1;3953:1;3952:1000;3954:1000;\
    3953:1000;3955:1;3956:1;3957:1;3958:1;3960:1;3959:1;3961:1;3962:1;3964:1;3963:1;3965:1;396\
    6:1;3957:1000;3962:1000;3964:1000;3963:1000;3958:1000;3960:1000;3959:1000;3961:1000;3965:1\
    000;3966:1000;3967:1;3968:1;3970:1;3969:1;3971:1;3968:1000;3970:1000;3969:1000;3971:1000;3\
    972:1;3973:1;3974:;3975:;3976:;3976:1;3975:000;3976:000;3976:1000;3977:;3977:1;3978:;3979:\
    \x3b3980:;3980:1;3981:;3982:;3983:;3983:1;3984:;3984:1;3978:000;3982:000;3983:000;3983:100\
    0;3979:000;3980:000;3980:1000;3981:000;3984:000;3984:1000;3985:;3986:;3987:;3987:1;3988:;3\
    986:000;3987:000;3987:1000;3988:000;3989:;3989:1;3990:;3991:;3992:;3992:1;3991:000;3992:00\
    0;3992:1000;3993:;3994:;3994:1;3995:;3996:;3997:;3997:1;3998:;3999:;4000:;4000:1;4001:;400\
    2:;4002:1;3995:000;3999:000;4000:000;4000:1000;3996:000;3997:000;3997:1000;3998:000;4001:0\
    00;4002:000;4002:1000;4003:;4004:;4005:;4005:1;4006:;4004:000;4005:000;4005:1000;4006:000;\
    4007:;4008:;4008:1"
/-- The recorded number of reversed routes for row 079. -/
def RouteRow079Reversals : ℕ := 170141183450565711417404270312784133120

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 260) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow079Reversals j.val == 1)
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 260, RouteRow079Check j :=
  Scan326337.checkRow (w := 260) RouteRow079 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow079Reversals j == 1)
    (79, 79 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 2) := doubleRoutes% "4009:;4010:;4010:1;4011:;4012:;4013:;4013:\
    1;4014:;4015:;1688:001;1787:001;2255:001;2520:001;1913:001;2081:001;2331:00;2592:00;2259:1\
    0;2524:10;1917:10;2085:10;2335:101;2596:101;2748:001;2852:001;3146:001;2998:001;3209:00;33\
    68:001;3632:001;3500:001;3687:00;3832:001;2856:10;3636:10;3504:10;3691:101;3150:10;3002:10\
    \x3b3213:101;3372:10;3836:10;3947:001;4016:;4017:;4018:;4019:;4020:;4021:;4022:;4023:;4024\
    :;4025:;4026:;4027:;4028:;4029:;4030:;4031:;4032:;4033:;4034:;4035:;4036:;4037:;4038:;4039\
    :;4040:;4041:;4042:;4043:;4044:;4045:;4046:;4047:;4048:;4049:;4050:;4051:;4052:;4053:;4054\
    :;4055:;4056:;4057:;4058:;4059:;4060:;4061:;4062:;4063:;4064:;1688:0000;1787:0000;2255:000\
    0;2520:0000;2331:100;2592:100;1913:0000;2081:0000;2259:0;2524:0;2335:01;2596:01;1917:0;208\
    5:0;2748:0000;2852:0000;3146:0000;3209:100;2998:0000;3368:0000;3632:0000;3687:100;3500:000\
    0;3832:0000;2856:0;3636:0;3691:01;3504:0;3150:0;3213:01;3002:0;3372:0;3836:0;3947:0000;401\
    6:1;4018:1;4017:1;4019:1;4020:1;4022:1;4021:0;4023:1;4024:1;4025:1;4026:1;4028:1;4027:1;40\
    29:1;4031:1;4030:1;4032:1;4033:1;4034:1;4035:1;4037:1;4036:1;4038:1;4039:1;4041:1;4040:1;4\
    042:1;4043:1;4044:1;4045:1;4047:1;4046:1;4048:1;4050:1;4049:1;4051:1;4052:1;4053:1;4054:1;\
    4055:1;4057:1;4056:1;4058:1;4059:1;4061:1;4060:1;4062:1;4063:1;4064:1;4065:;4066:;4067:;40\
    67:1;4068:;4069:;4069:1;4070:;4070:1;4071:;4072:;4073:;4073:1;4074:;4075:;4076:;4076:1;407\
    7:;4077:1;4078:;4079:;4080:;4080:1;4081:;4082:;4082:1;4083:;4084:;4084:1;4085:;4086:;4087:\
    \x3b4087:1;4088:;4089:;4090:;4090:1;4091:;4092:;4092:1;4093:;4094:;4095:;4095:1;4096:;4097\
    :;4097:1;4098:;4099:;4099:1;4100:;4101:;4102:;4102:1;4103:;4104:;4105:;4105:1;4106:;4107:;\
    4107:1;4108:;4109:;4110:;4110:1;4111:;4112:;4112:1;4113:;4114:;4115:;4115:1;4116:;4117:;41\
    18:;4118:1;4119:;4120:;4121:;4121:1;4122:;4123:;4124:;4124:1"
/-- The recorded number of reversed routes for row 080. -/
def RouteRow080Reversals : ℕ := 5529588462460298271122695858462729960960

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 259) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow080Reversals j.val == 1)
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 259, RouteRow080Check j :=
  Scan326337.checkRow (w := 259) RouteRow080 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow080Reversals j == 1)
    (80, 80 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 081. -/
def RouteRow081 : Array (Route 2) := doubleRoutes% "4125:;4126:;4127:;4013:000;4128:;4129:;413\
    0:;4131:;1687:001;1786:001;2254:001;2519:001;1912:001;2080:001;2329:00;2590:00;2258:10;252\
    3:10;1916:10;2084:10;2333:101;2594:101;2747:001;2851:001;3145:001;2997:001;3207:00;3367:00\
    1;3631:001;3499:001;3685:00;3831:001;2855:10;3635:10;3503:10;3689:101;3149:10;3001:10;3211\
    :101;3371:10;3835:10;3946:001;4132:;4016:001;4133:;4134:;4135:;4020:10;4136:;4137:;4138:;4\
    139:;4140:;4141:;4142:;4143:;4144:;4145:;4146:;4147:;4148:;4149:;4150:;4151:;4152:;4153:;4\
    154:;4155:;4156:;4157:;4158:;4159:;4160:;4161:;4162:;4163:;4164:;4165:;4166:;4167:;4168:;4\
    169:;4170:;4171:;4172:;4173:;4174:;4175:;4176:;4177:;4178:;1689:0000;1788:0000;2256:0000;2\
    521:0000;2330:100;2591:100;1914:0000;2082:0000;2260:0;2525:0;2334:01;2595:01;1918:0;2086:0\
    \x3b2749:0000;2853:0000;3147:0000;3208:100;2999:0000;3369:0000;3633:0000;3686:100;3501:000\
    0;3833:0000;2857:0;3637:0;3690:01;3505:0;3151:0;3212:01;3003:0;3373:0;3837:0;3948:0000;413\
    3:0000;4179:;4018:0000;4180:;4136:0;4181:;4022:0;4182:;4183:;4184:;4185:;4186:;4187:;4188:\
    \x3b4189:;4190:;4191:;4192:;4193:;4194:;4195:;4196:;4197:;4198:;4199:;4200:;4201:;4202:;42\
    03:;4204:;4205:;4206:;4207:;4208:;4209:;4210:;4211:;4212:;4213:;4214:;4215:;4216:;4217:;42\
    18:;4219:;4220:;4221:;4222:;4223:;4224:;4225:;4226:;4227:;4228:;4229:;4230:;4231:;4232:;42\
    33:;4234:;4235:;4236:;4237:;4238:;4239:;4240:;4241:;4242:;4243:;4244:;4245:;4246:;4247:;42\
    48:;4249:;4250:;4251:;4252:;4253:;4254:;4255:;4256:;4257:;4258:;4259:;4260:;4261:;4262:;42\
    63:;4264:;4265:;4266:;4267:;4268:;4269:;4270:;4271:;4272:;4273:;4274:;4275:;4276:;4277:;42\
    78:;4279:;4280:;4281:;4282:;4283:;4284:;4285:;4286:;4287:;4288:;4289:;4290:;4291:;4292:;42\
    93:;4294:;4295:;4296:;4297:;4298:;4299:;4300:;4301:;4302:;4303:;4304:;4305:;4306:;4307:"
/-- The recorded number of reversed routes for row 081. -/
def RouteRow081Reversals : ℕ := 3658035444397612602152706423273337913096

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 258) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow081Reversals j.val == 1)
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 258, RouteRow081Check j :=
  Scan326337.checkRow (w := 258) RouteRow081 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow081Reversals j == 1)
    (81, 81 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 083. -/
def RouteRow083 : Array (Route 2) := doubleRoutes% "4308:;4014:000;4130:000;4130:1000;4309:;43\
    10:;1690:001;1789:001;2257:001;2522:001;1915:001;2083:001;2332:00;2593:00;2261:10;2526:10;\
    1919:10;2087:10;2336:101;2597:101;2750:001;2854:001;3148:001;3000:001;3210:00;3370:001;363\
    4:001;3502:001;3688:00;3834:001;2858:10;3638:10;3506:10;3692:101;3152:10;3004:10;3214:101;\
    3374:10;3838:10;3949:001;4134:001;4019:001;4180:00;4311:;4137:10;4023:10;4182:101;4312:;43\
    13:;4314:;4315:;4316:;4317:;4318:;4319:;4320:;4321:;4322:;4323:;4324:;4325:;4326:;4327:;43\
    28:;4329:;4330:;4331:;4332:;4333:;4334:;4335:;4336:;4337:;4338:;4339:;4340:;4341:;4342:;43\
    43:;4344:;4345:;4346:;4347:;4348:;4349:;4350:;4351:;4352:;4353:;1690:0000;1789:0000;2257:0\
    000;2522:0000;2332:100;2593:100;1915:0000;2083:0000;2261:0;2526:0;2336:01;2597:01;1919:0;2\
    087:0;2750:0000;2854:0000;3148:0000;3210:100;3000:0000;3370:0000;3634:0000;3688:100;3502:0\
    000;3834:0000;2858:0;3638:0;3692:01;3506:0;3152:0;3214:01;3004:0;3374:0;3838:0;3949:0000;4\
    134:0000;4180:100;4019:0000;4311:1;4137:0;4182:01;4023:0;4312:0;4313:1;4314:1;4315:1;4317:\
    1;4316:1;4318:1;4320:1;4319:1;4321:1;4322:1;4323:1;4324:1;4326:1;4325:1;4327:1;4328:1;4330\
    :1;4329:1;4331:1;4332:1;4333:1;4334:1;4336:1;4335:1;4337:1;4339:1;4338:1;4340:1;4341:1;434\
    2:1;4343:1;4344:1;4346:1;4345:1;4347:1;4348:1;4350:1;4349:1;4351:1;4352:1;4353:1;4354:;435\
    5:;4356:;4356:1;4357:;4358:;4358:1;4359:;4359:1;4360:;4361:;4362:;4362:1;4363:;4364:;4365:\
    \x3b4365:1;4366:;4366:1;4367:;4368:;4369:;4369:1;4370:;4371:;4371:1;4372:;4373:;4373:1;437\
    4:;4375:;4376:;4376:1;4377:;4378:;4379:;4379:1;4380:;4381:;4381:1;4382:;4383:;4384:;4384:1\
    \x3b4385:;4386:;4386:1;4387:;4388:;4388:1;4389:;4390:;4391:;4391:1;4392:;4393:;4394:;4394:\
    1;4395:;4396:;4396:1;4397:;4398:;4399:;4399:1;4400:;4401:;4401:1;4402:;4403:;4404:;4404:1;\
    4405:;4406:;4407:;4407:1;4408:;4409:;4410:;4410:1;4411:;4412:;4413:;4413:1"
/-- The recorded number of reversed routes for row 083. -/
def RouteRow083Reversals : ℕ := 2637188343636654121821510649400149409742

/-- The route validity condition for a column of row 083. -/
abbrev RouteRow083Check (j : Fin 256) : Prop :=
  let route := (RouteRow083[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow083Reversals j.val == 1)
    (83, 83 + j.val) = true

theorem RouteRow083OK : ∀ j : Fin 256, RouteRow083Check j :=
  Scan326337.checkRow (w := 256) RouteRow083 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow083Reversals j == 1)
    (83, 83 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 2) := doubleRoutes% "4414:;1691:10;1790:10;2262:001;2527:001;19\
    20:001;2088:001;2337:00;2598:00;2262:10;2527:10;1920:10;2088:10;2337:101;2598:101;2751:10;\
    2859:001;3153:001;3005:001;3215:00;3375:001;3639:001;3507:001;3693:00;3839:001;2859:10;363\
    9:10;3507:10;3693:101;3153:10;3005:10;3215:101;3375:10;3839:10;3950:10;4138:001;4024:001;4\
    183:00;4313:001;4138:10;4024:10;4183:101;4313:10;4415:;4416:;4417:;4418:;4419:;4417:000;44\
    18:000;4419:000;4420:;4421:;4422:;4423:;4424:;4425:;4426:;4427:;4428:;4429:;4430:;4431:;44\
    22:000;4427:000;4428:000;4429:000;4423:000;4424:000;4425:000;4426:000;4430:000;4431:000;44\
    32:;4433:;4434:;4435:;4436:;4433:000;4434:000;4435:000;4436:000;4437:;4438:;1691:0;1790:0;\
    2262:0000;2527:0000;2337:100;2598:100;1920:0000;2088:0000;2262:0;2527:0;2337:01;2598:01;19\
    20:0;2088:0;2751:0;2859:0000;3153:0000;3215:100;3005:0000;3375:0000;3639:0000;3693:100;350\
    7:0000;3839:0000;2859:0;3639:0;3693:01;3507:0;3153:0;3215:01;3005:0;3375:0;3839:0;3950:0;4\
    138:0000;4183:100;4024:0000;4313:0000;4138:0;4183:01;4024:0;4313:0;4415:0;4416:1;4417:1;44\
    19:1;4418:1;4417:1000;4419:1000;4418:1000;4420:1;4421:1;4422:1;4423:1;4425:1;4424:1;4426:1\
    \x3b4427:1;4429:1;4428:1;4430:1;4431:1;4422:1000;4427:1000;4429:1000;4428:1000;4423:1000;4\
    425:1000;4424:1000;4426:1000;4430:1000;4431:1000;4432:1;4433:1;4435:1;4434:1;4436:1;4433:1\
    000;4435:1000;4434:1000;4436:1000;4437:1;4438:1;4439:;4440:;4441:;4441:1;4440:000;4441:000\
    \x3b4441:1000;4442:;4442:1;4443:;4444:;4445:;4445:1;4446:;4447:;4448:;4448:1;4449:;4449:1;\
    4443:000;4447:000;4448:000;4448:1000;4444:000;4445:000;4445:1000;4446:000;4449:000;4449:10\
    00;4450:;4451:;4452:;4452:1;4453:;4451:000;4452:000;4452:1000;4453:000;4454:;4454:1;4455:;\
    4456:;4457:;4457:1;4456:000;4457:000;4457:1000;4458:;4459:;4459:1;4460:;4461:;4462:;4462:1\
    \x3b4463:;4464:;4465:;4465:1;4466:;4467:;4467:1;4460:000;4464:000;4465:000;4465:1000;4461:\
    000;4462:000;4462:1000;4463:000;4466:000;4467:000;4467:1000;4468:;4469:;4470:;4470:1;4471:\
    \x3b4469:000;4470:000;4470:1000;4471:000;4472:;4473:;4473:1"
/-- The recorded number of reversed routes for row 088. -/
def RouteRow088Reversals : ℕ := 170141183460449888918573478445181829118

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 251) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow088Reversals j.val == 1)
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 251, RouteRow088Check j :=
  Scan326337.checkRow (w := 251) RouteRow088 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow088Reversals j == 1)
    (88, 88 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 132. -/
def RouteRow132 : Array (Route 2) := doubleRoutes% "4474:;4475:;4475:001;4476:;4475:000;4475:1\
    0;4476:10;4477:;4477:10;4478:;4479:;4479:001;4480:;4481:;4482:;4482:001;4483:;4484:;4484:0\
    01;4478:10;4482:000;4482:10;4483:10;4479:000;4479:10;4480:10;4481:10;4484:000;4484:10;4485\
    :;4486:;4486:001;4487:;4488:;4486:000;4486:10;4487:10;4488:10;4489:;4489:10;1715:0;1814:0;\
    2378:0000;2639:0000;2378:100;2639:100;1961:100;2129:100;2378:0;2639:0;2378:01;2639:01;1961\
    :0;2129:0;2775:0;2900:100;3256:0000;3256:100;3046:100;3416:100;3734:0000;3734:100;3548:100\
    \x3b3880:100;2900:0;3734:0;3734:01;3548:0;3256:0;3256:01;3046:0;3416:0;3880:0;3974:0;4224:\
    0000;4224:100;4065:100;4354:100;4224:0;4224:01;4065:0;4354:0;4439:0;4490:;4491:;4492:;4493\
    :;4491:000;4492:000;4493:000;4494:;4495:;4496:;4497:;4498:;4499:;4500:;4501:;4502:;4503:;4\
    504:;4505:;4496:000;4501:000;4502:000;4503:000;4497:000;4498:000;4499:000;4500:000;4504:00\
    0;4505:000;4506:;4507:;4508:;4509:;4510:;4507:000;4508:000;4509:000;4510:000;4511:;4512:;4\
    490:00;4492:001;4491:001;4493:001;4492:10;4491:10;4493:10;4494:10;4495:10;4496:001;4498:00\
    1;4497:001;4499:001;4500:001;4502:001;4501:001;4503:001;4504:001;4505:001;4496:10;4502:10;\
    4501:10;4503:10;4498:10;4497:10;4499:10;4500:10;4504:10;4505:10;4506:10;4508:001;4507:001;\
    4509:001;4510:001;4508:10;4507:10;4509:10;4510:10;4511:10;4512:10;4513:;4514:;4514:001;451\
    5:;4514:000;4514:10;4515:10;4516:;4516:10;4517:;4518:;4519:;4519:001;4520:;4521:;4522:;452\
    2:001;4523:;4524:;4524:001;4525:;4518:10;4522:000;4522:10;4523:10;4519:000;4519:10;4520:10\
    \x3b4521:10;4524:000;4524:10;4525:10;4526:;4527:;4527:001;4528:;4529:;4527:000;4527:10;452\
    8:10;4529:10;4530:;4530:10;4531:"
/-- The recorded number of reversed routes for row 132. -/
def RouteRow132Reversals : ℕ := 10633823966288998389787372416128778240

/-- The route validity condition for a column of row 132. -/
abbrev RouteRow132Check (j : Fin 207) : Prop :=
  let route := (RouteRow132[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow132Reversals j.val == 1)
    (132, 132 + j.val) = true

theorem RouteRow132OK : ∀ j : Fin 207, RouteRow132Check j :=
  Scan326337.checkRow (w := 207) RouteRow132 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow132Reversals j == 1)
    (132, 132 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 133. -/
def RouteRow133 : Array (Route 2) := doubleRoutes% "4532:;4533:;4534:;4535:;4536:;4537:;4538:;\
    4539:;4540:;4541:;4542:;4543:;4544:;4545:;4546:;4547:;4548:;4549:;4550:;4551:;4552:;4553:;\
    4554:;4555:;4556:;4557:;4558:;4559:;4560:;4561:;4562:;4563:;4564:;4565:;4566:;4567:;4568:;\
    4569:;4570:;1717:0000;1816:0000;2380:0000;2641:0000;2381:100;2642:100;1963:0000;2131:0000;\
    2383:0;2644:0;2384:01;2645:01;1965:0;2133:0;2777:0000;2902:0000;3258:0000;3259:100;3048:00\
    00;3418:0000;3736:0000;3737:100;3550:0000;3882:0000;2904:0;3739:0;3740:01;3552:0;3261:0;32\
    62:01;3050:0;3420:0;3884:0;3976:0000;4226:0000;4227:100;4067:0000;4356:0000;4229:0;4230:01\
    \x3b4069:0;4358:0;4441:0000;4491:1;4571:;4572:;4573:;4574:;4575:;4576:;4577:;4578:;4579:;4\
    580:;4581:;4582:;4583:;4584:;4585:;4586:;4587:;4588:;4589:;4590:;4591:;4592:;4593:;4594:;4\
    595:;4596:;4597:;4598:;4599:;4600:;4601:;4602:;4603:;4604:;4605:;4606:;4607:;4608:;4609:;4\
    493:00;4610:;4573:00;4611:;4612:;4576:101;4613:;4614:;4615:;4616:;4617:;4618:;4619:;4620:;\
    4621:;4622:;4623:;4624:;4625:;4626:;4627:;4628:;4629:;4630:;4631:;4632:;4633:;4634:;4635:;\
    4636:;4637:;4638:;4639:;4640:;4641:;4642:;4643:;4644:;4645:;4646:;4647:;4648:;4649:;4650:;\
    4651:;4652:;4653:;4654:;4655:;4656:;4657:;4658:;4659:;4660:;4661:;4662:;4663:;4664:;4665:;\
    4666:;4667:;4668:;4669:;4670:;4671:;4672:;4673:;4674:;4675:;4676:;4677:;4678:;4679:;4680:;\
    4681:;4682:;4683:;4684:;4685:;4686:;4687:;4688:;4689:;4690:"
/-- The recorded number of reversed routes for row 133. -/
def RouteRow133Reversals : ℕ := 196725743376177220596320361405132832768

/-- The route validity condition for a column of row 133. -/
abbrev RouteRow133Check (j : Fin 206) : Prop :=
  let route := (RouteRow133[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow133Reversals j.val == 1)
    (133, 133 + j.val) = true

theorem RouteRow133OK : ∀ j : Fin 206, RouteRow133Check j :=
  Scan326337.checkRow (w := 206) RouteRow133 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow133Reversals j == 1)
    (133, 133 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 135. -/
def RouteRow135 : Array (Route 2) := doubleRoutes% "4691:;4537:000;4537:10;4692:;4693:;4693:00\
    1;4694:;4695:;4695:001;4696:;4697:;4698:;4698:001;4699:;4700:;4700:001;4701:;4702:;4702:00\
    1;4703:;4704:;4704:001;4705:;4706:;4707:;4707:001;4708:;4709:;4709:001;4710:;4711:;4712:;4\
    712:001;4713:;4714:;4715:;4715:001;1716:100;1815:100;2379:0000;2640:0000;2379:100;2640:100\
    \x3b1962:100;2130:100;2382:0;2643:0;2382:01;2643:01;1964:0;2132:0;2776:100;2901:100;3257:0\
    000;3257:100;3047:100;3417:100;3735:0000;3735:100;3549:100;3881:100;2903:0;3738:0;3738:01;\
    3551:0;3260:0;3260:01;3049:0;3419:0;3883:0;3975:100;4225:0000;4225:100;4066:100;4355:100;4\
    228:0;4228:01;4068:0;4357:0;4440:100;4492:1;4572:1;4716:;4610:0000;4575:1000;4717:;4612:0;\
    4718:;4719:;4720:;4721:;4722:;4723:;4724:;4725:;4726:;4727:;4728:;4729:;4730:;4731:;4732:;\
    4733:;4734:;4735:;4736:;4737:;4738:;4739:;4740:;4741:;4742:;4743:;4744:;4745:;4746:;4747:;\
    4748:;4749:;4750:;4492:00;4716:00;4572:00;4610:100;4717:001;4575:101;4612:01;4718:001;4719\
    :001;4720:001;4722:001;4721:001;4723:001;4724:001;4726:001;4725:001;4727:001;4728:001;4729\
    :001;4730:001;4732:001;4731:001;4733:001;4735:001;4734:001;4736:001;4737:001;4738:001;4739\
    :001;4740:001;4742:001;4741:001;4743:001;4744:001;4746:001;4745:001;4747:001;4748:001;4749\
    :001;4750:001;4751:;4752:;4752:001;4753:;4754:;4754:001;4755:;4756:;4756:001;4757:;4758:;4\
    759:;4759:001;4760:;4761:;4762:;4762:001;4763:;4764:;4764:001;4765:;4766:;4767:;4767:001;4\
    768:;4769:;4769:001;4770:;4771:;4772:;4772:001;4773:;4774:;4775:;4775:001;4776:;4777:;4778\
    :;4778:001;4779:;4780:;4781:;4781:001;4782:"
/-- The recorded number of reversed routes for row 135. -/
def RouteRow135Reversals : ℕ := 147544307532236883067727129437752262662

/-- The route validity condition for a column of row 135. -/
abbrev RouteRow135Check (j : Fin 204) : Prop :=
  let route := (RouteRow135[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow135Reversals j.val == 1)
    (135, 135 + j.val) = true

theorem RouteRow135OK : ∀ j : Fin 204, RouteRow135Check j :=
  Scan326337.checkRow (w := 204) RouteRow135 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow135Reversals j == 1)
    (135, 135 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 139. -/
def RouteRow139 : Array (Route 2) := doubleRoutes% "4783:;4784:;4785:;4786:;4787:;4788:;4789:;\
    4790:;4791:;4792:;4793:;4794:;4785:000;4790:000;4791:000;4792:000;4786:000;4787:000;4788:0\
    00;4789:000;4793:000;4794:000;4795:;4796:;4797:;4798:;4799:;4796:000;4797:000;4798:000;479\
    9:000;4800:;4801:;1718:0;1817:0;2385:0000;2646:0000;2386:100;2647:100;1966:0000;2134:0000;\
    2385:0;2646:0;2386:01;2647:01;1966:0;2134:0;2778:0;2905:0000;3263:0000;3264:100;3051:0000;\
    3421:0000;3741:0000;3742:100;3553:0000;3885:0000;2905:0;3741:0;3742:01;3553:0;3263:0;3264:\
    01;3051:0;3421:0;3885:0;3977:0;4231:0000;4232:100;4070:0000;4359:0000;4231:0;4232:01;4070:\
    0;4359:0;4442:0;4494:1;4577:1;4718:1;4614:0000;4577:1000;4718:1000;4614:0;4802:;4803:;4804\
    :;4805:;4806:;4807:;4808:;4809:;4810:;4811:;4812:;4813:;4804:000;4809:000;4810:000;4811:00\
    0;4805:000;4806:000;4807:000;4808:000;4812:000;4813:000;4814:;4815:;4816:;4817:;4818:;4815\
    :000;4816:000;4817:000;4818:000;4819:;4820:;4495:00;4719:00;4578:00;4615:100;4719:101;4578\
    :101;4615:01;4803:00;4821:;4822:;4823:;4824:;4825:;4826:;4827:;4828:;4829:;4830:;4831:;482\
    2:000;4827:000;4828:000;4829:000;4823:000;4824:000;4825:000;4826:000;4830:000;4831:000;483\
    2:;4833:;4834:;4835:;4836:;4833:000;4834:000;4835:000;4836:000;4837:;4838:;4839:;4840:;484\
    1:;4842:;4840:000;4841:000;4842:000;4843:;4844:;4845:;4846:;4847:;4848:;4849:;4850:;4851:;\
    4852:;4853:;4854:;4855:;4856:;4846:000;4851:000;4852:000;4853:000;4847:000;4848:000;4849:0\
    00;4850:000;4854:000;4855:000;4856:000;4857:;4858:;4859:;4860:;4861:;4858:000;4859:000;486\
    0:000;4861:000;4862:;4863:;4864:"
/-- The recorded number of reversed routes for row 139. -/
def RouteRow139Reversals : ℕ := 21184571182831768130961342048025706496

/-- The route validity condition for a column of row 139. -/
abbrev RouteRow139Check (j : Fin 200) : Prop :=
  let route := (RouteRow139[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow139Reversals j.val == 1)
    (139, 139 + j.val) = true

theorem RouteRow139OK : ∀ j : Fin 200, RouteRow139Check j :=
  Scan326337.checkRow (w := 200) RouteRow139 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow139Reversals j == 1)
    (139, 139 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 141. -/
def RouteRow141 : Array (Route 2) := doubleRoutes% "4865:;4866:;4866:001;4867:;4868:;4869:;486\
    9:001;4870:;4871:;4871:001;4872:;4873:;4873:001;4874:;4875:;4875:001;4876:;4877:;4878:;487\
    8:001;4879:;4880:;4880:001;4881:;4882:;4883:;4883:001;4884:;4885:;4886:;4886:001;1719:100;\
    1818:100;2387:0000;2648:0000;2387:100;2648:100;1967:100;2135:100;2397:0;2658:0;2397:01;265\
    8:01;1974:0;2142:0;2779:100;2906:100;3265:0000;3265:100;3052:100;3422:100;3743:0000;3743:1\
    00;3554:100;3886:100;2913:0;3753:0;3753:01;3561:0;3275:0;3275:01;3059:0;3429:0;3893:0;3978\
    :100;4233:0000;4233:100;4071:100;4360:100;4243:0;4243:01;4078:0;4367:0;4443:100;4496:1;457\
    9:1;4720:1;4616:0000;4589:1000;4730:1000;4626:0;4804:1;4822:0000;4887:;4888:;4889:;4890:;4\
    891:;4892:;4893:;4894:;4895:;4896:;4897:;4898:;4899:;4900:;4901:;4902:;4903:;4904:;4905:;4\
    906:;4907:;4908:;4909:;4910:;4911:;4912:;4913:;4914:;4915:;4916:;4917:;4496:00;4720:00;457\
    9:00;4616:100;4730:101;4589:101;4626:01;4804:00;4822:100;4887:00;4889:001;4888:001;4890:00\
    1;4891:001;4893:001;4892:001;4894:001;4895:001;4896:001;4897:001;4899:001;4898:001;4900:00\
    1;4902:001;4901:001;4903:001;4904:001;4905:001;4906:001;4907:001;4909:001;4908:001;4910:00\
    1;4911:001;4913:001;4912:001;4914:001;4915:001;4916:001;4917:001;4918:;4919:;4919:001;4920\
    :;4921:;4921:001;4922:;4923:;4923:001;4924:;4925:;4926:;4926:001;4927:;4928:;4929:;4929:00\
    1;4930:;4931:;4931:001;4932:;4933:;4934:;4934:001;4935:;4936:;4936:001;4937:;4938:;4939:;4\
    939:001;4940:;4941:;4942:;4942:001;4943:;4944:;4945:;4945:001;4946:;4947:;4948:;4948:001;4\
    949:"
/-- The recorded number of reversed routes for row 141. -/
def RouteRow141Reversals : ℕ := 21246878745134186062503708010418798592

/-- The route validity condition for a column of row 141. -/
abbrev RouteRow141Check (j : Fin 198) : Prop :=
  let route := (RouteRow141[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow141Reversals j.val == 1)
    (141, 141 + j.val) = true

theorem RouteRow141OK : ∀ j : Fin 198, RouteRow141Check j :=
  Scan326337.checkRow (w := 198) RouteRow141 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow141Reversals j == 1)
    (141, 141 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 142. -/
def RouteRow142 : Array (Route 2) := doubleRoutes% "4950:;4951:;4952:;4953:;4954:;4955:;4956:;\
    4957:;4958:;4875:000;4959:;4960:;4961:;4962:;4963:;4964:;4965:;4966:;4967:;4968:;4969:;497\
    0:;4971:;4972:;4973:;4974:;4975:;4976:;4977:;4978:;1721:0000;1820:0000;2389:0000;2650:0000\
    \x3b2390:100;2651:100;1969:0000;2137:0000;2402:0;2663:0;2403:01;2664:01;1978:0;2146:0;2781\
    :0000;2908:0000;3267:0000;3268:100;3054:0000;3424:0000;3745:0000;3746:100;3556:0000;3888:0\
    000;2917:0;3758:0;3759:01;3565:0;3280:0;3281:01;3063:0;3433:0;3897:0;3980:0000;4235:0000;4\
    236:100;4073:0000;4362:0000;4248:0;4249:01;4082:0;4371:0;4445:0000;4497:1;4580:1;4721:1;46\
    18:0000;4593:1000;4734:1000;4631:0;4805:1;4824:0000;4888:1;4979:;4980:;4981:;4982:;4983:;4\
    984:;4985:;4986:;4987:;4901:1000;4988:;4989:;4990:;4991:;4992:;4993:;4994:;4995:;4996:;499\
    7:;4998:;4999:;5000:;5001:;5002:;5003:;5004:;5005:;5006:;5007:;4499:00;4723:00;4582:00;461\
    9:100;4736:101;4595:101;4632:01;4807:00;4825:100;4890:00;5008:;4981:00;5009:;5010:;5011:;5\
    012:;5013:;5014:;5015:;4903:101;5016:;5017:;5018:;5019:;4993:101;5020:;5021:;5022:;5023:;5\
    024:;5025:;5026:;5027:;5028:;5029:;5030:;5031:;5032:;5033:;5034:;5035:;5036:;5037:;5038:;5\
    039:;5040:;5041:;5042:;5043:;5044:;5045:;5046:;5047:;5048:;5049:;5050:;5051:;5052:;5053:;5\
    054:;5055:;5056:;5057:;5058:;5059:;5060:;5061:;5062:;5063:;5064:;5065:;5066:;5067:;5068:;5\
    069:;5070:;5071:;5072:;5073:;5074:;5075:;5076:;5077:;5078:"
/-- The recorded number of reversed routes for row 142. -/
def RouteRow142Reversals : ℕ := 179700980821565591051519925470559605883392

/-- The route validity condition for a column of row 142. -/
abbrev RouteRow142Check (j : Fin 197) : Prop :=
  let route := (RouteRow142[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow142Reversals j.val == 1)
    (142, 142 + j.val) = true

theorem RouteRow142OK : ∀ j : Fin 197, RouteRow142Check j :=
  Scan326337.checkRow (w := 197) RouteRow142 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow142Reversals j == 1)
    (142, 142 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 144. -/
def RouteRow144 : Array (Route 2) := doubleRoutes% "5079:;5080:;5081:;5081:001;5082:;5083:;508\
    3:001;4876:10;5084:;5084:001;5085:;4964:000;4964:10;5086:;5087:;5088:;5088:001;5089:;5090:\
    \x3b5090:001;5091:;5092:;5093:;5093:001;5094:;5095:;5096:;5096:001;1720:100;1819:100;2388:\
    0000;2649:0000;2388:100;2649:100;1968:100;2136:100;2401:0;2662:0;2401:01;2662:01;1977:0;21\
    45:0;2780:100;2907:100;3266:0000;3266:100;3053:100;3423:100;3744:0000;3744:100;3555:100;38\
    87:100;2916:0;3757:0;3757:01;3564:0;3279:0;3279:01;3062:0;3432:0;3896:0;3979:100;4234:0000\
    \x3b4234:100;4072:100;4361:100;4247:0;4247:01;4081:0;4370:0;4444:100;4498:1;4581:1;4722:1;\
    4617:0000;4594:1000;4735:1000;4630:0;4806:1;4823:0000;4889:1;4980:1;5097:;5008:0000;5098:;\
    5099:;5100:;5101:;5102:;5103:;4902:1000;5104:;5105:;5106:;4992:1000;5107:;5019:0;5108:;510\
    9:;5110:;5111:;5112:;5113:;5114:;5115:;5116:;5117:;5118:;5119:;5120:;5121:;4498:00;4722:00\
    \x3b4581:00;4617:100;4735:101;4594:101;4630:01;4806:00;4823:100;4889:00;5097:00;4980:00;50\
    08:100;5098:001;5100:001;5099:001;5101:001;5102:001;5103:001;4902:101;5105:001;5104:001;51\
    06:001;5107:001;4992:101;5019:01;5108:001;5109:001;5110:001;5111:001;5113:001;5112:001;511\
    4:001;5115:001;5117:001;5116:001;5118:001;5119:001;5120:001;5121:001;5122:;5123:;5123:001;\
    5124:;5125:;5125:001;5126:;5127:;5127:001;5128:;5129:;5130:;5130:001;5131:;5132:;5133:;513\
    3:001;5134:;5135:;5135:001;5136:;5137:;5138:;5138:001;5139:;5140:;5140:001;5141:;5142:;514\
    3:;5143:001;5144:;5145:;5146:;5146:001;5147:;5148:;5149:;5149:001;5150:;5151:;5152:;5152:0\
    01;5153:"
/-- The recorded number of reversed routes for row 144. -/
def RouteRow144Reversals : ℕ := 132050823417208540860633945509059044055168

/-- The route validity condition for a column of row 144. -/
abbrev RouteRow144Check (j : Fin 195) : Prop :=
  let route := (RouteRow144[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow144Reversals j.val == 1)
    (144, 144 + j.val) = true

theorem RouteRow144OK : ∀ j : Fin 195, RouteRow144Check j :=
  Scan326337.checkRow (w := 195) RouteRow144 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow144Reversals j == 1)
    (144, 144 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "5154:;5155:;5155:001;5156:;5157:;5157:001;4877\
    :10;5158:;5158:001;5159:;4965:000;4965:10;5087:10;5160:;5161:;5161:001;5162:;5163:;5163:001;51\
    64:;5165:;5166:;5166:001;5167:;5168:;5169:;5169:001;1722:100;1821:100;2391:0000;2652:0000;2391\
    :100;2652:100;1970:100;2138:100;2404:0;2665:0;2404:01;2665:01;1979:0;2147:0;2782:100;2909:100;\
    3269:0000;3269:100;3055:100;3425:100;3747:0000;3747:100;3557:100;3889:100;2918:0;3760:0;3760:0\
    1;3566:0;3282:0;3282:01;3064:0;3434:0;3898:0;3981:100;4237:0000;4237:100;4074:100;4363:100;425\
    0:0;4250:01;4083:0;4372:0;4446:100;4500:1;4583:1;4724:1;4620:0000;4596:1000;4737:1000;4633:0;4\
    808:1;4826:0000;4891:1;4982:1;5098:1;5010:0000;5170:;5171:;5172:;5173:;5174:;5175:;4904:1000;5\
    176:;5177:;5178:;4994:1000;5108:1000;5021:0;5179:;5180:;5181:;5182:;5183:;5184:;5185:;5186:;51\
    87:;5188:;5189:;5190:;5191:;5192:;4500:00;4724:00;4583:00;4620:100;4737:101;4596:101;4633:01;4\
    808:00;4826:100;4891:00;5098:00;4982:00;5010:100;5170:00;5172:001;5171:001;5173:001;5174:001;5\
    175:001;4904:101;5177:001;5176:001;5178:001;5108:101;4994:101;5021:01;5179:001;5180:001;5181:0\
    01;5182:001;5184:001;5183:001;5185:001;5186:001;5188:001;5187:001;5189:001;5190:001;5191:001;5\
    192:001;5193:;5194:;5194:001;5195:;5196:;5196:001;5197:;5198:;5198:001;5199:;5200:;5201:;5201:\
    001;5202:;5203:;5204:;5204:001;5205:;5206:;5206:001;5207:;5208:;5209:;5209:001;5210:;5211:;521\
    1:001;5212:;5213:;5214:;5214:001;5215:;5216:;5217:;5217:001;5218:;5219:;5220:;5220:001;5221:;5\
    222:;5223:;5223:001;5224:"
/-- The recorded number of reversed routes for row 145. -/
def RouteRow145Reversals : ℕ := 76925081274060390046608395962485082954816

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 194) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (145, 145 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 194, RouteRow145Check j :=
  Scan326337.checkRow (w := 194) RouteRow145 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow145Reversals j == 1)
    (145, 145 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 146. -/
def RouteRow146 : Array (Route 2) := doubleRoutes% "5225:;5226:;5227:;5228:;5229:;4873:000;523\
    0:;5231:;5232:;4959:000;4960:10;5084:000;5158:000;5233:;5234:;5235:;5236:;5237:;5238:;5239\
    :;5240:;5241:;5242:;5243:;5244:;5245:;1724:0000;1823:0000;2393:0000;2654:0000;2394:100;265\
    5:100;1972:0000;2140:0000;2399:0;2660:0;2400:01;2661:01;1976:0;2144:0;2784:0000;2911:0000;\
    3271:0000;3272:100;3057:0000;3427:0000;3749:0000;3750:100;3559:0000;3891:0000;2915:0;3755:\
    0;3756:01;3563:0;3277:0;3278:01;3061:0;3431:0;3895:0;3983:0000;4239:0000;4240:100;4076:000\
    0;4365:0000;4245:0;4246:01;4080:0;4369:0;4448:0000;4501:1;4584:1;4725:1;4622:0000;4590:100\
    0;4731:1000;4628:0;4809:1;4828:0000;4892:1;4983:1;5099:1;5012:0000;5171:1;5246:;5247:;5248\
    :;5249:;5250:;4898:1000;5251:;5252:;5253:;4988:1000;5104:1000;5017:0;5176:1000;5254:;5255:\
    \x3b5256:;5257:;5258:;5259:;5260:;5261:;5262:;5263:;5264:;5265:;5266:;4503:00;4727:00;4586\
    :00;4623:100;4733:101;4592:101;4629:01;4811:00;4829:100;4894:00;5101:00;4985:00;5013:100;5\
    173:00;5267:;5248:00;5268:;5269:;5270:;4900:101;5271:;5253:101;5272:;5106:101;4990:101;501\
    8:01;5178:101;5273:;5274:;5275:;5276:;5277:;5278:;5279:;5280:;5281:;5282:;5283:;5284:;5285\
    :;5286:;5287:;5288:;5289:;5290:;5291:;5292:;5293:;5294:;5295:;5296:;5297:;5298:;5299:;5300\
    :;5301:;5302:;5303:;5304:;5305:;5306:;5307:;5308:;5309:;5310:;5311:;5312:;5313:;5314:;5315\
    :;5316:;5317:;5318:;5319:;5320:;5321:;5322:;5323:;5324:;5325:;5326:;5327:;5328:;5329:"
/-- The recorded number of reversed routes for row 146. -/
def RouteRow146Reversals : ℕ := 83401080718566249771396517702513901706784

/-- The route validity condition for a column of row 146. -/
abbrev RouteRow146Check (j : Fin 193) : Prop :=
  let route := (RouteRow146[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow146Reversals j.val == 1)
    (146, 146 + j.val) = true

theorem RouteRow146OK : ∀ j : Fin 193, RouteRow146Check j :=
  Scan326337.checkRow (w := 193) RouteRow146 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow146Reversals j == 1)
    (146, 146 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 148. -/
def RouteRow148 : Array (Route 2) := doubleRoutes% "5330:;5331:;5331:001;4874:10;5232:000;5232\
    :10;5332:;4961:000;4961:10;5085:10;5159:10;5333:;5333:001;5334:;5335:;5335:001;5336:;5337:\
    \x3b5338:;5338:001;5339:;5340:;5341:;5341:001;1723:100;1822:100;2392:0000;2653:0000;2392:1\
    00;2653:100;1971:100;2139:100;2398:0;2659:0;2398:01;2659:01;1975:0;2143:0;2783:100;2910:10\
    0;3270:0000;3270:100;3056:100;3426:100;3748:0000;3748:100;3558:100;3890:100;2914:0;3754:0;\
    3754:01;3562:0;3276:0;3276:01;3060:0;3430:0;3894:0;3982:100;4238:0000;4238:100;4075:100;43\
    64:100;4244:0;4244:01;4079:0;4368:0;4447:100;4502:1;4585:1;4726:1;4621:0000;4591:1000;4732\
    :1000;4627:0;4810:1;4827:0000;4893:1;4984:1;5100:1;5011:0000;5172:1;5247:1;5342:;5267:0000\
    \x3b5343:;5344:;4899:1000;5252:1000;5345:;5271:0;4989:1000;5105:1000;5016:0;5177:1000;5346\
    :;5347:;5348:;5349:;5350:;5351:;5352:;5353:;5354:;5355:;5356:;5357:;5358:;4502:00;4726:00;\
    4585:00;4621:100;4732:101;4591:101;4627:01;4810:00;4827:100;4893:00;5100:00;4984:00;5011:1\
    00;5172:00;5342:00;5247:00;5267:100;5343:001;5344:001;4899:101;5345:001;5252:101;5271:01;5\
    105:101;4989:101;5016:01;5177:101;5346:001;5347:001;5348:001;5350:001;5349:001;5351:001;53\
    52:001;5354:001;5353:001;5355:001;5356:001;5357:001;5358:001;5359:;5360:;5360:001;5361:;53\
    62:;5362:001;5363:;5364:;5364:001;5365:;5366:;5367:;5367:001;5368:;5369:;5370:;5370:001;53\
    71:;5372:;5372:001;5373:;5374:;5375:;5375:001;5376:;5377:;5377:001;5378:;5379:;5380:;5380:\
    001;5381:;5382:;5383:;5383:001;5384:;5385:;5386:;5386:001;5387:;5388:;5389:;5389:001;5390:"
/-- The recorded number of reversed routes for row 148. -/
def RouteRow148Reversals : ℕ := 21544127193442074330287666220058374309816

/-- The route validity condition for a column of row 148. -/
abbrev RouteRow148Check (j : Fin 191) : Prop :=
  let route := (RouteRow148[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow148Reversals j.val == 1)
    (148, 148 + j.val) = true

theorem RouteRow148OK : ∀ j : Fin 191, RouteRow148Check j :=
  Scan326337.checkRow (w := 191) RouteRow148 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow148Reversals j == 1)
    (148, 148 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 149. -/
def RouteRow149 : Array (Route 2) := doubleRoutes% "5391:;5392:;4878:000;5233:000;5234:10;5333\
    :000;4966:000;4967:10;5088:000;5161:000;5393:;5394:;5395:;5396:;5397:;5398:;5399:;5400:;54\
    01:;5402:;5403:;5404:;5405:;1725:0000;1824:0000;2395:0000;2656:0000;2396:100;2657:100;1973\
    :0000;2141:0000;2405:0;2666:0;2406:01;2667:01;1980:0;2148:0;2785:0000;2912:0000;3273:0000;\
    3274:100;3058:0000;3428:0000;3751:0000;3752:100;3560:0000;3892:0000;2919:0;3761:0;3762:01;\
    3567:0;3283:0;3284:01;3065:0;3435:0;3899:0;3984:0000;4241:0000;4242:100;4077:0000;4366:000\
    0;4251:0;4252:01;4084:0;4373:0;4449:0000;4504:1;4587:1;4728:1;4624:0000;4597:1000;4738:100\
    0;4634:0;4812:1;4830:0000;4895:1;4986:1;5102:1;5014:0000;5174:1;5249:1;5343:1;5269:0000;54\
    06:;5407:;4905:1000;5254:1000;5346:1000;5273:0;4995:1000;5109:1000;5022:0;5180:1000;5408:;\
    5409:;5410:;5411:;5412:;5413:;5414:;5415:;5416:;5417:;5418:;5419:;5420:;4505:00;4729:00;45\
    88:00;4625:100;4739:101;4598:101;4635:01;4813:00;4831:100;4896:00;5103:00;4987:00;5015:100\
    \x3b5175:00;5344:00;5250:00;5270:100;5407:00;5421:;4906:101;5347:101;5255:101;5274:01;5110\
    :101;4996:101;5023:01;5181:101;5409:101;5422:;5423:;5424:;5425:;5426:;5427:;5428:;5429:;54\
    30:;5431:;5432:;5433:;5434:;5435:;5436:;5437:;5438:;5439:;5440:;5441:;5442:;5443:;5444:;54\
    45:;5446:;5447:;5448:;5449:;5450:;5451:;5452:;5453:;5454:;5455:;5456:;5457:;5458:;5459:;54\
    60:;5461:;5462:;5463:;5464:;5465:;5466:;5467:;5468:;5469:;5470:;5471:;5472:;5473:;5474:;54\
    75:;5476:;5477:"
/-- The recorded number of reversed routes for row 149. -/
def RouteRow149Reversals : ℕ := 21756803753887739099177444557978666533884

/-- The route validity condition for a column of row 149. -/
abbrev RouteRow149Check (j : Fin 190) : Prop :=
  let route := (RouteRow149[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow149Reversals j.val == 1)
    (149, 149 + j.val) = true

theorem RouteRow149OK : ∀ j : Fin 190, RouteRow149Check j :=
  Scan326337.checkRow (w := 190) RouteRow149 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow149Reversals j == 1)
    (149, 149 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 161. -/
def RouteRow161 : Array (Route 2) := doubleRoutes% "5478:;5479:;5479:001;5480:;5481:;5479:000;\
    5479:10;5480:10;5481:10;5482:;5482:10;1726:0;1825:0;2407:0000;2668:0000;2407:100;2668:100;\
    1981:100;2149:100;2407:0;2668:0;2407:01;2668:01;1981:0;2149:0;2786:0;2920:100;3285:0000;32\
    85:100;3066:100;3436:100;3763:0000;3763:100;3568:100;3900:100;2920:0;3763:0;3763:01;3568:0\
    \x3b3285:0;3285:01;3066:0;3436:0;3900:0;3985:0;4253:0000;4253:100;4085:100;4374:100;4253:0\
    \x3b4253:01;4085:0;4374:0;4450:0;4506:1;4599:1;4740:1;4636:0000;4599:1000;4740:1000;4636:0\
    \x3b4814:1;4832:0;4907:1;4997:1;5111:1;5024:0000;5182:1;5256:1;5348:1;5275:0000;5410:1;542\
    3:0000;4907:1000;5256:1000;5348:1000;5275:0;4997:1000;5111:1000;5024:0;5182:1000;5410:1000\
    \x3b5423:0;5483:;5484:;5485:;5486:;5487:;5484:000;5485:000;5486:000;5487:000;5488:;5489:;4\
    506:00;4740:00;4599:00;4636:100;4740:101;4599:101;4636:01;4814:00;4832:01;4907:00;5111:00;\
    4997:00;5024:100;5182:00;5348:00;5256:00;5275:100;5410:00;5423:100;4907:101;5348:101;5256:\
    101;5275:01;5111:101;4997:101;5024:01;5182:101;5410:101;5423:01;5483:00;5485:001;5484:001;\
    5486:001;5487:001;5485:10;5484:10;5486:10;5487:10;5488:10;5489:10;5490:;5491:;5491:001;549\
    2:;5491:000;5491:10;5492:10;5493:;5493:10;5494:;5495:;5496:;5496:001;5497:;5498:;5499:;549\
    9:001;5500:;5501:;5501:001;5502:;5495:10;5499:000;5499:10;5500:10;5496:000;5496:10;5497:10\
    \x3b5498:10;5501:000;5501:10;5502:10;5503:;5504:;5504:001;5505:;5506:;5504:000;5504:10;550\
    5:10;5506:10;5507:;5507:10;5508:"
/-- The recorded number of reversed routes for row 161. -/
def RouteRow161Reversals : ℕ := 21267647912761284744451745599497172992

/-- The route validity condition for a column of row 161. -/
abbrev RouteRow161Check (j : Fin 178) : Prop :=
  let route := (RouteRow161[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow161Reversals j.val == 1)
    (161, 161 + j.val) = true

theorem RouteRow161OK : ∀ j : Fin 178, RouteRow161Check j :=
  Scan326337.checkRow (w := 178) RouteRow161 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow161Reversals j == 1)
    (161, 161 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 162. -/
def RouteRow162 : Array (Route 2) := doubleRoutes% "5509:;5510:;5511:;5512:;5513:;5514:;5515:;\
    5516:;5517:;5518:;1728:0000;1827:0000;2409:0000;2670:0000;2410:100;2671:100;1983:0000;2151\
    :0000;2413:0;2674:0;2414:01;2675:01;1986:0;2154:0;2788:0000;2922:0000;3287:0000;3288:100;3\
    068:0000;3438:0000;3765:0000;3766:100;3570:0000;3902:0000;2925:0;3769:0;3770:01;3573:0;329\
    1:0;3292:01;3071:0;3441:0;3905:0;3987:0000;4255:0000;4256:100;4087:0000;4376:0000;4259:0;4\
    260:01;4090:0;4379:0;4452:0000;4507:1;4600:1;4741:1;4638:0000;4604:1000;4745:1000;4642:0;4\
    815:1;4834:0000;4908:1;4998:1;5112:1;5026:0000;5183:1;5257:1;5349:1;5277:0000;5411:1;5425:\
    0000;4912:1000;5261:1000;5353:1000;5281:0;5002:1000;5116:1000;5030:0;5187:1000;5415:1000;5\
    429:0;5484:1;5519:;5520:;5521:;5522:;5523:;5524:;5525:;5526:;5527:;5528:;4509:00;4743:00;4\
    602:00;4639:100;4747:101;4606:101;4643:01;4817:00;4835:100;4910:00;5114:00;5000:00;5027:10\
    0;5185:00;5351:00;5259:00;5278:100;5413:00;5426:100;4914:101;5355:101;5263:101;5282:01;511\
    8:101;5004:101;5031:01;5189:101;5417:101;5430:01;5486:00;5529:;5521:00;5530:;5531:;5532:;5\
    525:101;5533:;5534:;5535:;5536:;5537:;5538:;5539:;5540:;5541:;5542:;5543:;5544:;5545:;5546\
    :;5547:;5548:;5549:;5550:;5551:;5552:;5553:;5554:;5555:;5556:;5557:;5558:;5559:;5560:;5561\
    :;5562:;5563:;5564:;5565:;5566:;5567:;5568:;5569:;5570:;5571:;5572:;5573:;5574:;5575:;5576\
    :;5577:;5578:;5579:;5580:"
/-- The recorded number of reversed routes for row 162. -/
def RouteRow162Reversals : ℕ := 372183838809882595505339851712701135872

/-- The route validity condition for a column of row 162. -/
abbrev RouteRow162Check (j : Fin 177) : Prop :=
  let route := (RouteRow162[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow162Reversals j.val == 1)
    (162, 162 + j.val) = true

theorem RouteRow162OK : ∀ j : Fin 177, RouteRow162Check j :=
  Scan326337.checkRow (w := 177) RouteRow162 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow162Reversals j == 1)
    (162, 162 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 164. -/
def RouteRow164 : Array (Route 2) := doubleRoutes% "5581:;5582:;5515:000;5515:10;5583:;5584:;5\
    585:;5585:001;1727:100;1826:100;2408:0000;2669:0000;2408:100;2669:100;1982:100;2150:100;24\
    12:0;2673:0;2412:01;2673:01;1985:0;2153:0;2787:100;2921:100;3286:0000;3286:100;3067:100;34\
    37:100;3764:0000;3764:100;3569:100;3901:100;2924:0;3768:0;3768:01;3572:0;3290:0;3290:01;30\
    70:0;3440:0;3904:0;3986:100;4254:0000;4254:100;4086:100;4375:100;4258:0;4258:01;4089:0;437\
    8:0;4451:100;4508:1;4601:1;4742:1;4637:0000;4605:1000;4746:1000;4641:0;4816:1;4833:0000;49\
    09:1;4999:1;5113:1;5025:0000;5184:1;5258:1;5350:1;5276:0000;5412:1;5424:0000;4913:1000;526\
    2:1000;5354:1000;5280:0;5003:1000;5117:1000;5029:0;5188:1000;5416:1000;5428:0;5485:1;5520:\
    1;5586:;5529:0000;5587:;5524:1000;5588:;5532:0;5589:;5590:;5591:;4508:00;4742:00;4601:00;4\
    637:100;4746:101;4605:101;4641:01;4816:00;4833:100;4909:00;5113:00;4999:00;5025:100;5184:0\
    0;5350:00;5258:00;5276:100;5412:00;5424:100;4913:101;5354:101;5262:101;5280:01;5117:101;50\
    03:101;5029:01;5188:101;5416:101;5428:01;5485:00;5586:00;5520:00;5529:100;5587:001;5588:00\
    1;5524:101;5532:01;5589:001;5590:001;5591:001;5592:;5593:;5593:001;5594:;5595:;5595:001;55\
    96:;5597:;5597:001;5598:;5599:;5600:;5600:001;5601:;5602:;5603:;5603:001;5604:;5605:;5605:\
    001;5606:;5607:;5608:;5608:001;5609:;5610:;5610:001;5611:;5612:;5613:;5613:001;5614:;5615:\
    \x3b5616:;5616:001;5617:;5618:;5619:;5619:001;5620:;5621:;5622:;5622:001;5623:"
/-- The recorded number of reversed routes for row 164. -/
def RouteRow164Reversals : ℕ := 276479423120994556726394824206562885388

/-- The route validity condition for a column of row 164. -/
abbrev RouteRow164Check (j : Fin 175) : Prop :=
  let route := (RouteRow164[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow164Reversals j.val == 1)
    (164, 164 + j.val) = true

theorem RouteRow164OK : ∀ j : Fin 175, RouteRow164Check j :=
  Scan326337.checkRow (w := 175) RouteRow164 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow164Reversals j == 1)
    (164, 164 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 165. -/
def RouteRow165 : Array (Route 2) := doubleRoutes% "5624:;5516:000;5516:10;5584:10;5625:;5626:\
    \x3b5626:001;1729:100;1828:100;2411:0000;2672:0000;2411:100;2672:100;1984:100;2152:100;241\
    5:0;2676:0;2415:01;2676:01;1987:0;2155:0;2789:100;2923:100;3289:0000;3289:100;3069:100;343\
    9:100;3767:0000;3767:100;3571:100;3903:100;2926:0;3771:0;3771:01;3574:0;3293:0;3293:01;307\
    2:0;3442:0;3906:0;3988:100;4257:0000;4257:100;4088:100;4377:100;4261:0;4261:01;4091:0;4380\
    :0;4453:100;4510:1;4603:1;4744:1;4640:0000;4607:1000;4748:1000;4644:0;4818:1;4836:0000;491\
    1:1;5001:1;5115:1;5028:0000;5186:1;5260:1;5352:1;5279:0000;5414:1;5427:0000;4915:1000;5264\
    :1000;5356:1000;5283:0;5005:1000;5119:1000;5032:0;5190:1000;5418:1000;5431:0;5487:1;5522:1\
    \x3b5587:1;5531:0000;5627:;5526:1000;5589:1000;5534:0;5628:;5629:;5630:;4510:00;4744:00;46\
    03:00;4640:100;4748:101;4607:101;4644:01;4818:00;4836:100;4911:00;5115:00;5001:00;5028:100\
    \x3b5186:00;5352:00;5260:00;5279:100;5414:00;5427:100;4915:101;5356:101;5264:101;5283:01;5\
    119:101;5005:101;5032:01;5190:101;5418:101;5431:01;5487:00;5587:00;5522:00;5531:100;5627:0\
    0;5589:101;5526:101;5534:01;5628:001;5629:001;5630:001;5631:;5632:;5632:001;5633:;5634:;56\
    34:001;5635:;5636:;5636:001;5637:;5638:;5639:;5639:001;5640:;5641:;5642:;5642:001;5643:;56\
    44:;5644:001;5645:;5646:;5647:;5647:001;5648:;5649:;5649:001;5650:;5651:;5652:;5652:001;56\
    53:;5654:;5655:;5655:001;5656:;5657:;5658:;5658:001;5659:;5660:;5661:;5661:001;5662:"
/-- The recorded number of reversed routes for row 165. -/
def RouteRow165Reversals : ℕ := 170141183459376362790755678941949722510

/-- The route validity condition for a column of row 165. -/
abbrev RouteRow165Check (j : Fin 174) : Prop :=
  let route := (RouteRow165[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow165Reversals j.val == 1)
    (165, 165 + j.val) = true

theorem RouteRow165OK : ∀ j : Fin 174, RouteRow165Check j :=
  Scan326337.checkRow (w := 174) RouteRow165 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow165Reversals j == 1)
    (165, 165 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 170. -/
def RouteRow170 : Array (Route 2) := doubleRoutes% "5663:;5664:;1730:0;1829:0;2416:0000;2677:0000;\
    2417:100;2678:100;1988:0000;2156:0000;2416:0;2677:0;2417:01;2678:01;1988:0;2156:0;2790:0;2927:\
    0000;3294:0000;3295:100;3073:0000;3443:0000;3772:0000;3773:100;3575:0000;3907:0000;2927:0;3772\
    :0;3773:01;3575:0;3294:0;3295:01;3073:0;3443:0;3907:0;3989:0;4262:0000;4263:100;4092:0000;4381\
    :0000;4262:0;4263:01;4092:0;4381:0;4454:0;4511:1;4608:1;4749:1;4645:0000;4608:1000;4749:1000;4\
    645:0;4819:1;4837:0;4916:1;5006:1;5120:1;5033:0000;5191:1;5265:1;5357:1;5284:0000;5419:1;5432:\
    0000;4916:1000;5265:1000;5357:1000;5284:0;5006:1000;5120:1000;5033:0;5191:1000;5419:1000;5432:\
    0;5488:1;5527:1;5590:1;5535:0000;5629:1;5527:1000;5590:1000;5535:0;5629:1000;5665:;5666:;4512:\
    00;4750:00;4609:00;4646:100;4750:101;4609:101;4646:01;4820:00;4838:01;4917:00;5121:00;5007:00;\
    5034:100;5192:00;5358:00;5266:00;5285:100;5420:00;5433:100;4917:101;5358:101;5266:101;5285:01;\
    5121:101;5007:101;5034:01;5192:101;5420:101;5433:01;5489:00;5591:00;5528:00;5536:100;5630:00;5\
    591:101;5528:101;5536:01;5630:101;5666:00;5667:;5668:;5669:;5670:;5671:;5669:000;5670:000;5671\
    :000;5672:;5673:;5674:;5675:;5676:;5677:;5678:;5679:;5680:;5681:;5682:;5683:;5684:;5685:;5675:\
    000;5680:000;5681:000;5682:000;5676:000;5677:000;5678:000;5679:000;5683:000;5684:000;5685:000;\
    5686:;5687:;5688:;5689:;5690:;5687:000;5688:000;5689:000;5690:000;5691:;5692:;5693:"
/-- The recorded number of reversed routes for row 170. -/
def RouteRow170Reversals : ℕ := 21267647932529639746790161864292564988

/-- The route validity condition for a column of row 170. -/
abbrev RouteRow170Check (j : Fin 169) : Prop :=
  let route := (RouteRow170[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow170Reversals j.val == 1)
    (170, 170 + j.val) = true

theorem RouteRow170OK : ∀ j : Fin 169, RouteRow170Check j :=
  Scan326337.checkRow (w := 169) RouteRow170 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow170Reversals j == 1)
    (170, 170 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 295. -/
def RouteRow295 : Array (Route 2) := doubleRoutes% "5694:;5695:;5695:00;5695:100;5695:000;5695:10;\
    5695:0;5696:;5696:00;5696:0;5697:;5698:;5698:00;5698:100;5699:;5700:;5700:00;5700:100;5701:;57\
    01:00;5701:100;5697:0;5700:000;5700:10;5700:0;5698:000;5698:10;5698:0;5699:0;5701:000;5701:10;\
    5701:0;5702:;5703:;5703:00;5703:100;5704:;5703:000;5703:10;5703:0;5704:0;5705:;5705:00;5705:0"
/-- The recorded number of reversed routes for row 295. -/
def RouteRow295Reversals : ℕ := 0

/-- The route validity condition for a column of row 295. -/
abbrev RouteRow295Check (j : Fin 44) : Prop :=
  let route := (RouteRow295[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow295Reversals j.val == 1)
    (295, 295 + j.val) = true

theorem RouteRow295OK : ∀ j : Fin 44, RouteRow295Check j :=
  Scan326337.checkRow (w := 44) RouteRow295 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow295Reversals j == 1)
    (295, 295 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 296. -/
def RouteRow296 : Array (Route 2) := doubleRoutes% "5706:;5707:;5707:1;5708:;5709:;5709:0;5710:;57\
    11:;5711:1;5712:;5713:;5714:;5714:1;5715:;5716:;5717:;5717:1;5718:;5719:;5719:1;5720:;5721:;57\
    22:;5722:1;5723:;5724:;5724:1;5725:;5726:;5727:;5727:1;5728:;5729:;5730:;5730:1;5731:;5732:;57\
    33:;5733:1;5734:;5735:;5736:;5736:1"
/-- The recorded number of reversed routes for row 296. -/
def RouteRow296Reversals : ℕ := 32

/-- The route validity condition for a column of row 296. -/
abbrev RouteRow296Check (j : Fin 43) : Prop :=
  let route := (RouteRow296[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow296Reversals j.val == 1)
    (296, 296 + j.val) = true

theorem RouteRow296OK : ∀ j : Fin 43, RouteRow296Check j :=
  Scan326337.checkRow (w := 43) RouteRow296 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow296Reversals j == 1)
    (296, 296 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 302. -/
def RouteRow302 : Array (Route 2) := doubleRoutes% "5737:;5738:;5738:0;5739:;5740:;5741:;5741:1;57\
    42:;5743:;5744:;5744:1;5745:;5746:;5746:1;5739:000;5743:000;5744:000;5744:1000;5740:000;5741:0\
    00;5741:1000;5742:000;5745:000;5746:000;5746:1000;5747:;5748:;5749:;5749:1;5750:;5748:000;5749\
    :000;5749:1000;5750:000;5751:;5752:;5752:1"
/-- The recorded number of reversed routes for row 302. -/
def RouteRow302Reversals : ℕ := 4

/-- The route validity condition for a column of row 302. -/
abbrev RouteRow302Check (j : Fin 37) : Prop :=
  let route := (RouteRow302[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow302Reversals j.val == 1)
    (302, 302 + j.val) = true

theorem RouteRow302OK : ∀ j : Fin 37, RouteRow302Check j :=
  Scan326337.checkRow (w := 37) RouteRow302 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow302Reversals j == 1)
    (302, 302 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 305. -/
def RouteRow305 : Array (Route 2) := doubleRoutes% "5753:;5754:;5754:00;5754:100;5755:;5756:;5756:\
    00;5756:100;5757:;5757:00;5757:100;5758:;5759:;5759:00;5759:100;5760:;5760:00;5760:100;5761:;5\
    762:;5762:00;5762:100;5763:;5764:;5764:00;5764:100;5765:;5766:;5766:00;5766:100;5767:;5768:;57\
    68:00;5768:100"
/-- The recorded number of reversed routes for row 305. -/
def RouteRow305Reversals : ℕ := 0

/-- The route validity condition for a column of row 305. -/
abbrev RouteRow305Check (j : Fin 34) : Prop :=
  let route := (RouteRow305[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow305Reversals j.val == 1)
    (305, 305 + j.val) = true

theorem RouteRow305OK : ∀ j : Fin 34, RouteRow305Check j :=
  Scan326337.checkRow (w := 34) RouteRow305 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow305Reversals j == 1)
    (305, 305 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 306. -/
def RouteRow306 : Array (Route 2) := doubleRoutes% "5769:;5770:;5770:1;5771:;5772:;5773:;5773:\
    1;5774:;5775:;5775:1;5760:000;5776:;5777:;5777:1;5778:;5779:;5779:0;5780:;5781:;5782:;5782\
    :1;5783:;5784:;5785:;5785:1;5786:;5787:;5788:;5788:1;5789:;5790:;5791:;5791:1"
/-- The recorded number of reversed routes for row 306. -/
def RouteRow306Reversals : ℕ := 66560

/-- The route validity condition for a column of row 306. -/
abbrev RouteRow306Check (j : Fin 33) : Prop :=
  let route := (RouteRow306[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow306Reversals j.val == 1)
    (306, 306 + j.val) = true

theorem RouteRow306OK : ∀ j : Fin 33, RouteRow306Check j :=
  Scan326337.checkRow (w := 33) RouteRow306 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow306Reversals j == 1)
    (306, 306 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 309. -/
def RouteRow309 : Array (Route 2) := doubleRoutes% "5792:;5793:;5793:00;5793:100;5794:;5794:00\
    \x3b5794:100;5761:0;5795:;5795:00;5795:100;5780:000;5780:10;5780:0;5796:;5797:;5797:00;579\
    7:100;5798:;5799:;5799:00;5799:100;5800:;5801:;5801:00;5801:100;5802:;5803:;5803:00;5803:1\
    00"
/-- The recorded number of reversed routes for row 309. -/
def RouteRow309Reversals : ℕ := 14464

/-- The route validity condition for a column of row 309. -/
abbrev RouteRow309Check (j : Fin 30) : Prop :=
  let route := (RouteRow309[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow309Reversals j.val == 1)
    (309, 309 + j.val) = true

theorem RouteRow309OK : ∀ j : Fin 30, RouteRow309Check j :=
  Scan326337.checkRow (w := 30) RouteRow309 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow309Reversals j == 1)
    (309, 309 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 310. -/
def RouteRow310 : Array (Route 2) := doubleRoutes% "5804:;5805:;5805:1;5806:;5807:;5807:1;5759\
    :000;5808:;5809:;5809:0;5776:000;5777:10;5777:0;5795:000;5810:;5811:;5811:1;5812:;5813:;58\
    14:;5814:1;5815:;5816:;5817:;5817:1;5818:;5819:;5820:;5820:1"
/-- The recorded number of reversed routes for row 310. -/
def RouteRow310Reversals : ℕ := 15936

/-- The route validity condition for a column of row 310. -/
abbrev RouteRow310Check (j : Fin 29) : Prop :=
  let route := (RouteRow310[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow310Reversals j.val == 1)
    (310, 310 + j.val) = true

theorem RouteRow310OK : ∀ j : Fin 29, RouteRow310Check j :=
  Scan326337.checkRow (w := 29) RouteRow310 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow310Reversals j == 1)
    (310, 310 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 313. -/
def RouteRow313 : Array (Route 2) := doubleRoutes% "5821:;5822:;5822:1;5762:000;5810:000;5811:\
    10;5811:0;5781:000;5782:10;5782:0;5797:000;5823:;5824:;5824:0;5825:;5826:;5827:;5827:1;582\
    8:;5829:;5830:;5830:1;5831:;5832:;5833:;5833:1"
/-- The recorded number of reversed routes for row 313. -/
def RouteRow313Reversals : ℕ := 10232

/-- The route validity condition for a column of row 313. -/
abbrev RouteRow313Check (j : Fin 26) : Prop :=
  let route := (RouteRow313[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow313Reversals j.val == 1)
    (313, 313 + j.val) = true

theorem RouteRow313OK : ∀ j : Fin 26, RouteRow313Check j :=
  Scan326337.checkRow (w := 26) RouteRow313 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow313Reversals j == 1)
    (313, 313 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 327. -/
def RouteRow327 : Array (Route 2) := doubleRoutes% "5834:;5835:;5835:00;5835:100;5836:;5835:000;58\
    35:10;5835:0;5836:0;5837:;5837:00;5837:0"
/-- The recorded number of reversed routes for row 327. -/
def RouteRow327Reversals : ℕ := 0

/-- The route validity condition for a column of row 327. -/
abbrev RouteRow327Check (j : Fin 12) : Prop :=
  let route := (RouteRow327[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow327Reversals j.val == 1)
    (327, 327 + j.val) = true

theorem RouteRow327OK : ∀ j : Fin 12, RouteRow327Check j :=
  Scan326337.checkRow (w := 12) RouteRow327 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow327Reversals j == 1)
    (327, 327 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334


open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

/-- The flag-action routes for row index 328. -/
def RouteRow328 : Array (Route 2) := doubleRoutes% "5838:;5839:;5839:1;5840:;5841:;5842:;5842:0;58\
    43:;5844:;5845:;5845:1"
/-- The recorded number of reversed routes for row 328. -/
def RouteRow328Reversals : ℕ := 64

/-- The route validity condition for a column of row 328. -/
abbrev RouteRow328Check (j : Fin 11) : Prop :=
  let route := (RouteRow328[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow328Reversals j.val == 1)
    (328, 328 + j.val) = true

theorem RouteRow328OK : ∀ j : Fin 11, RouteRow328Check j :=
  Scan326337.checkRow (w := 11) RouteRow328 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow328Reversals j == 1)
    (328, 328 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 331. -/
def RouteRow331 : Array (Route 2) := doubleRoutes% "5846:;5843:000;5843:10;5843:0;5847:;5848:;5848\
    :00;5848:100"
/-- The recorded number of reversed routes for row 331. -/
def RouteRow331Reversals : ℕ := 14

/-- The route validity condition for a column of row 331. -/
abbrev RouteRow331Check (j : Fin 8) : Prop :=
  let route := (RouteRow331[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow331Reversals j.val == 1)
    (331, 331 + j.val) = true

theorem RouteRow331OK : ∀ j : Fin 8, RouteRow331Check j :=
  Scan326337.checkRow (w := 8) RouteRow331 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow331Reversals j == 1)
    (331, 331 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 336. -/
def RouteRow336 : Array (Route 2) := doubleRoutes% "5849:;5850:;5850:0"
/-- The recorded number of reversed routes for row 336. -/
def RouteRow336Reversals : ℕ := 4

/-- The route validity condition for a column of row 336. -/
abbrev RouteRow336Check (j : Fin 3) : Prop :=
  let route := (RouteRow336[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow336Reversals j.val == 1)
    (336, 336 + j.val) = true

theorem RouteRow336OK : ∀ j : Fin 3, RouteRow336Check j :=
  Scan326337.checkRow (w := 3) RouteRow336 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow336Reversals j == 1)
    (336, 336 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block334
end
end
end

/- EN.Certificate.ReplayFlagActions.Block334.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block334



open EN.Certificate.ReplayGluingRows.Block334 VerifiedFlagAction

private theorem blockIndex_value (index : ℕ) (bound : index < 339) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

theorem RouteRow000Valid (j : Fin 339) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 0, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 339 := @Nat.sub_lt_sub_right j.val 339 0 h j.isLt
  let k : Fin 339 := ⟨j.val - 0, hj⟩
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
theorem RouteRow001Valid (j : Fin 339) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 1, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 338 := @Nat.sub_lt_sub_right j.val 339 1 h j.isLt
  let k : Fin 338 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow001[j.val - 1]?.getD default)
    (packedImage 1 RouteRow001Reversals (j.val - 1) == 1)
    (blockIndex 1, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 1 (by decide)] using hk)
theorem RouteRow007Valid (j : Fin 339) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 7, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 332 := @Nat.sub_lt_sub_right j.val 339 7 h j.isLt
  let k : Fin 332 := ⟨j.val - 7, hj⟩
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
theorem RouteRow008Valid (j : Fin 339) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 8, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 331 := @Nat.sub_lt_sub_right j.val 339 8 h j.isLt
  let k : Fin 331 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow008[j.val - 8]?.getD default)
    (packedImage 1 RouteRow008Reversals (j.val - 8) == 1)
    (blockIndex 8, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 8 (by decide)] using hk)
theorem RouteRow009Valid (j : Fin 339) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 9, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 330 := @Nat.sub_lt_sub_right j.val 339 9 h j.isLt
  let k : Fin 330 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow009[j.val - 9]?.getD default)
    (packedImage 1 RouteRow009Reversals (j.val - 9) == 1)
    (blockIndex 9, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 9 (by decide)] using hk)
theorem RouteRow010Valid (j : Fin 339) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 10, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 329 := @Nat.sub_lt_sub_right j.val 339 10 h j.isLt
  let k : Fin 329 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow010[j.val - 10]?.getD default)
    (packedImage 1 RouteRow010Reversals (j.val - 10) == 1)
    (blockIndex 10, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 10 (by decide)] using hk)
theorem RouteRow015Valid (j : Fin 339) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 15, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 324 := @Nat.sub_lt_sub_right j.val 339 15 h j.isLt
  let k : Fin 324 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow015[j.val - 15]?.getD default)
    (packedImage 1 RouteRow015Reversals (j.val - 15) == 1)
    (blockIndex 15, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 15 (by decide)] using hk)
theorem RouteRow016Valid (j : Fin 339) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 16, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 323 := @Nat.sub_lt_sub_right j.val 339 16 h j.isLt
  let k : Fin 323 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow016[j.val - 16]?.getD default)
    (packedImage 1 RouteRow016Reversals (j.val - 16) == 1)
    (blockIndex 16, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 16 (by decide)] using hk)
theorem RouteRow017Valid (j : Fin 339) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 17, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 322 := @Nat.sub_lt_sub_right j.val 339 17 h j.isLt
  let k : Fin 322 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow017[j.val - 17]?.getD default)
    (packedImage 1 RouteRow017Reversals (j.val - 17) == 1)
    (blockIndex 17, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 17 (by decide)] using hk)
theorem RouteRow037Valid (j : Fin 339) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 37, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 302 := @Nat.sub_lt_sub_right j.val 339 37 h j.isLt
  let k : Fin 302 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow037[j.val - 37]?.getD default)
    (packedImage 1 RouteRow037Reversals (j.val - 37) == 1)
    (blockIndex 37, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 37 (by decide)] using hk)
theorem RouteRow038Valid (j : Fin 339) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 38, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 301 := @Nat.sub_lt_sub_right j.val 339 38 h j.isLt
  let k : Fin 301 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow038[j.val - 38]?.getD default)
    (packedImage 1 RouteRow038Reversals (j.val - 38) == 1)
    (blockIndex 38, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 38 (by decide)] using hk)
theorem RouteRow041Valid (j : Fin 339) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 41, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 298 := @Nat.sub_lt_sub_right j.val 339 41 h j.isLt
  let k : Fin 298 := ⟨j.val - 41, hj⟩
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
theorem RouteRow046Valid (j : Fin 339) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 46, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 293 := @Nat.sub_lt_sub_right j.val 339 46 h j.isLt
  let k : Fin 293 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow046[j.val - 46]?.getD default)
    (packedImage 1 RouteRow046Reversals (j.val - 46) == 1)
    (blockIndex 46, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 46 (by decide)] using hk)
theorem RouteRow047Valid (j : Fin 339) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 47, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 292 := @Nat.sub_lt_sub_right j.val 339 47 h j.isLt
  let k : Fin 292 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow047[j.val - 47]?.getD default)
    (packedImage 1 RouteRow047Reversals (j.val - 47) == 1)
    (blockIndex 47, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 47 (by decide)] using hk)
theorem RouteRow048Valid (j : Fin 339) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 48, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 291 := @Nat.sub_lt_sub_right j.val 339 48 h j.isLt
  let k : Fin 291 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow048[j.val - 48]?.getD default)
    (packedImage 1 RouteRow048Reversals (j.val - 48) == 1)
    (blockIndex 48, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 48 (by decide)] using hk)
theorem RouteRow049Valid (j : Fin 339) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 49, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 290 := @Nat.sub_lt_sub_right j.val 339 49 h j.isLt
  let k : Fin 290 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow049[j.val - 49]?.getD default)
    (packedImage 1 RouteRow049Reversals (j.val - 49) == 1)
    (blockIndex 49, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 49 (by decide)] using hk)
theorem RouteRow050Valid (j : Fin 339) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 50, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 289 := @Nat.sub_lt_sub_right j.val 339 50 h j.isLt
  let k : Fin 289 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow050[j.val - 50]?.getD default)
    (packedImage 1 RouteRow050Reversals (j.val - 50) == 1)
    (blockIndex 50, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 50 (by decide)] using hk)
theorem RouteRow051Valid (j : Fin 339) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 51, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 288 := @Nat.sub_lt_sub_right j.val 339 51 h j.isLt
  let k : Fin 288 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow051[j.val - 51]?.getD default)
    (packedImage 1 RouteRow051Reversals (j.val - 51) == 1)
    (blockIndex 51, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 51 (by decide)] using hk)
theorem RouteRow060Valid (j : Fin 339) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 60, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 279 := @Nat.sub_lt_sub_right j.val 339 60 h j.isLt
  let k : Fin 279 := ⟨j.val - 60, hj⟩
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
theorem RouteRow061Valid (j : Fin 339) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 61, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 278 := @Nat.sub_lt_sub_right j.val 339 61 h j.isLt
  let k : Fin 278 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow061[j.val - 61]?.getD default)
    (packedImage 1 RouteRow061Reversals (j.val - 61) == 1)
    (blockIndex 61, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 61 (by decide)] using hk)
theorem RouteRow062Valid (j : Fin 339) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 62, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 277 := @Nat.sub_lt_sub_right j.val 339 62 h j.isLt
  let k : Fin 277 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow062[j.val - 62]?.getD default)
    (packedImage 1 RouteRow062Reversals (j.val - 62) == 1)
    (blockIndex 62, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 62 (by decide)] using hk)
theorem RouteRow063Valid (j : Fin 339) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 63, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 276 := @Nat.sub_lt_sub_right j.val 339 63 h j.isLt
  let k : Fin 276 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow063[j.val - 63]?.getD default)
    (packedImage 1 RouteRow063Reversals (j.val - 63) == 1)
    (blockIndex 63, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 63 (by decide)] using hk)
theorem RouteRow065Valid (j : Fin 339) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 65, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 274 := @Nat.sub_lt_sub_right j.val 339 65 h j.isLt
  let k : Fin 274 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow065[j.val - 65]?.getD default)
    (packedImage 1 RouteRow065Reversals (j.val - 65) == 1)
    (blockIndex 65, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 65 (by decide)] using hk)
theorem RouteRow066Valid (j : Fin 339) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 66, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 273 := @Nat.sub_lt_sub_right j.val 339 66 h j.isLt
  let k : Fin 273 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow066[j.val - 66]?.getD default)
    (packedImage 1 RouteRow066Reversals (j.val - 66) == 1)
    (blockIndex 66, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 66 (by decide)] using hk)
theorem RouteRow067Valid (j : Fin 339) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 67, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 272 := @Nat.sub_lt_sub_right j.val 339 67 h j.isLt
  let k : Fin 272 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow067[j.val - 67]?.getD default)
    (packedImage 1 RouteRow067Reversals (j.val - 67) == 1)
    (blockIndex 67, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 67 (by decide)] using hk)
theorem RouteRow069Valid (j : Fin 339) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 69, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 270 := @Nat.sub_lt_sub_right j.val 339 69 h j.isLt
  let k : Fin 270 := ⟨j.val - 69, hj⟩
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
theorem RouteRow079Valid (j : Fin 339) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 79, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 260 := @Nat.sub_lt_sub_right j.val 339 79 h j.isLt
  let k : Fin 260 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow079[j.val - 79]?.getD default)
    (packedImage 1 RouteRow079Reversals (j.val - 79) == 1)
    (blockIndex 79, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 79 (by decide)] using hk)
theorem RouteRow080Valid (j : Fin 339) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 80, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 259 := @Nat.sub_lt_sub_right j.val 339 80 h j.isLt
  let k : Fin 259 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow080[j.val - 80]?.getD default)
    (packedImage 1 RouteRow080Reversals (j.val - 80) == 1)
    (blockIndex 80, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 80 (by decide)] using hk)
theorem RouteRow081Valid (j : Fin 339) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 81, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 258 := @Nat.sub_lt_sub_right j.val 339 81 h j.isLt
  let k : Fin 258 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow081[j.val - 81]?.getD default)
    (packedImage 1 RouteRow081Reversals (j.val - 81) == 1)
    (blockIndex 81, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 81 (by decide)] using hk)
theorem RouteRow083Valid (j : Fin 339) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 83, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 256 := @Nat.sub_lt_sub_right j.val 339 83 h j.isLt
  let k : Fin 256 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow083[j.val - 83]?.getD default)
    (packedImage 1 RouteRow083Reversals (j.val - 83) == 1)
    (blockIndex 83, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 83 (by decide)] using hk)
theorem RouteRow088Valid (j : Fin 339) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 88, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 251 := @Nat.sub_lt_sub_right j.val 339 88 h j.isLt
  let k : Fin 251 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow088[j.val - 88]?.getD default)
    (packedImage 1 RouteRow088Reversals (j.val - 88) == 1)
    (blockIndex 88, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 88 (by decide)] using hk)
theorem RouteRow132Valid (j : Fin 339) (h : 132 ≤ j.val) :
    let route := (RouteRow132[j.val - 132]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 132, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 132 < 207 := @Nat.sub_lt_sub_right j.val 339 132 h j.isLt
  let k : Fin 207 := ⟨j.val - 132, hj⟩
  have he : 132 + (j.val - 132) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow132OK k
  unfold RouteRow132Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow132[j.val - 132]?.getD default)
    (packedImage 1 RouteRow132Reversals (j.val - 132) == 1)
    (blockIndex 132, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 132 (by decide)] using hk)
theorem RouteRow133Valid (j : Fin 339) (h : 133 ≤ j.val) :
    let route := (RouteRow133[j.val - 133]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 133, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 133 < 206 := @Nat.sub_lt_sub_right j.val 339 133 h j.isLt
  let k : Fin 206 := ⟨j.val - 133, hj⟩
  have he : 133 + (j.val - 133) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow133OK k
  unfold RouteRow133Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow133[j.val - 133]?.getD default)
    (packedImage 1 RouteRow133Reversals (j.val - 133) == 1)
    (blockIndex 133, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 133 (by decide)] using hk)
theorem RouteRow135Valid (j : Fin 339) (h : 135 ≤ j.val) :
    let route := (RouteRow135[j.val - 135]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 135, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 135 < 204 := @Nat.sub_lt_sub_right j.val 339 135 h j.isLt
  let k : Fin 204 := ⟨j.val - 135, hj⟩
  have he : 135 + (j.val - 135) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow135OK k
  unfold RouteRow135Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow135[j.val - 135]?.getD default)
    (packedImage 1 RouteRow135Reversals (j.val - 135) == 1)
    (blockIndex 135, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 135 (by decide)] using hk)
theorem RouteRow139Valid (j : Fin 339) (h : 139 ≤ j.val) :
    let route := (RouteRow139[j.val - 139]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 139, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 139 < 200 := @Nat.sub_lt_sub_right j.val 339 139 h j.isLt
  let k : Fin 200 := ⟨j.val - 139, hj⟩
  have he : 139 + (j.val - 139) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow139OK k
  unfold RouteRow139Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow139[j.val - 139]?.getD default)
    (packedImage 1 RouteRow139Reversals (j.val - 139) == 1)
    (blockIndex 139, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 139 (by decide)] using hk)
theorem RouteRow141Valid (j : Fin 339) (h : 141 ≤ j.val) :
    let route := (RouteRow141[j.val - 141]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 141, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 141 < 198 := @Nat.sub_lt_sub_right j.val 339 141 h j.isLt
  let k : Fin 198 := ⟨j.val - 141, hj⟩
  have he : 141 + (j.val - 141) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow141OK k
  unfold RouteRow141Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow141[j.val - 141]?.getD default)
    (packedImage 1 RouteRow141Reversals (j.val - 141) == 1)
    (blockIndex 141, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 141 (by decide)] using hk)
theorem RouteRow142Valid (j : Fin 339) (h : 142 ≤ j.val) :
    let route := (RouteRow142[j.val - 142]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 142, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 142 < 197 := @Nat.sub_lt_sub_right j.val 339 142 h j.isLt
  let k : Fin 197 := ⟨j.val - 142, hj⟩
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
theorem RouteRow144Valid (j : Fin 339) (h : 144 ≤ j.val) :
    let route := (RouteRow144[j.val - 144]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 144, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 144 < 195 := @Nat.sub_lt_sub_right j.val 339 144 h j.isLt
  let k : Fin 195 := ⟨j.val - 144, hj⟩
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
theorem RouteRow145Valid (j : Fin 339) (h : 145 ≤ j.val) :
    let route := (RouteRow145[j.val - 145]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 145, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 145 < 194 := @Nat.sub_lt_sub_right j.val 339 145 h j.isLt
  let k : Fin 194 := ⟨j.val - 145, hj⟩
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
theorem RouteRow146Valid (j : Fin 339) (h : 146 ≤ j.val) :
    let route := (RouteRow146[j.val - 146]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 146, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 146 < 193 := @Nat.sub_lt_sub_right j.val 339 146 h j.isLt
  let k : Fin 193 := ⟨j.val - 146, hj⟩
  have he : 146 + (j.val - 146) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow146OK k
  unfold RouteRow146Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow146[j.val - 146]?.getD default)
    (packedImage 1 RouteRow146Reversals (j.val - 146) == 1)
    (blockIndex 146, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 146 (by decide)] using hk)
theorem RouteRow148Valid (j : Fin 339) (h : 148 ≤ j.val) :
    let route := (RouteRow148[j.val - 148]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 148, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 148 < 191 := @Nat.sub_lt_sub_right j.val 339 148 h j.isLt
  let k : Fin 191 := ⟨j.val - 148, hj⟩
  have he : 148 + (j.val - 148) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow148OK k
  unfold RouteRow148Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow148[j.val - 148]?.getD default)
    (packedImage 1 RouteRow148Reversals (j.val - 148) == 1)
    (blockIndex 148, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 148 (by decide)] using hk)
theorem RouteRow149Valid (j : Fin 339) (h : 149 ≤ j.val) :
    let route := (RouteRow149[j.val - 149]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 149, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 149 < 190 := @Nat.sub_lt_sub_right j.val 339 149 h j.isLt
  let k : Fin 190 := ⟨j.val - 149, hj⟩
  have he : 149 + (j.val - 149) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow149OK k
  unfold RouteRow149Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow149[j.val - 149]?.getD default)
    (packedImage 1 RouteRow149Reversals (j.val - 149) == 1)
    (blockIndex 149, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 149 (by decide)] using hk)
theorem RouteRow161Valid (j : Fin 339) (h : 161 ≤ j.val) :
    let route := (RouteRow161[j.val - 161]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 161, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 161 < 178 := @Nat.sub_lt_sub_right j.val 339 161 h j.isLt
  let k : Fin 178 := ⟨j.val - 161, hj⟩
  have he : 161 + (j.val - 161) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow161OK k
  unfold RouteRow161Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow161[j.val - 161]?.getD default)
    (packedImage 1 RouteRow161Reversals (j.val - 161) == 1)
    (blockIndex 161, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 161 (by decide)] using hk)
theorem RouteRow162Valid (j : Fin 339) (h : 162 ≤ j.val) :
    let route := (RouteRow162[j.val - 162]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 162, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 162 < 177 := @Nat.sub_lt_sub_right j.val 339 162 h j.isLt
  let k : Fin 177 := ⟨j.val - 162, hj⟩
  have he : 162 + (j.val - 162) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow162OK k
  unfold RouteRow162Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow162[j.val - 162]?.getD default)
    (packedImage 1 RouteRow162Reversals (j.val - 162) == 1)
    (blockIndex 162, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 162 (by decide)] using hk)
theorem RouteRow164Valid (j : Fin 339) (h : 164 ≤ j.val) :
    let route := (RouteRow164[j.val - 164]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 164, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 164 < 175 := @Nat.sub_lt_sub_right j.val 339 164 h j.isLt
  let k : Fin 175 := ⟨j.val - 164, hj⟩
  have he : 164 + (j.val - 164) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow164OK k
  unfold RouteRow164Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow164[j.val - 164]?.getD default)
    (packedImage 1 RouteRow164Reversals (j.val - 164) == 1)
    (blockIndex 164, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 164 (by decide)] using hk)
theorem RouteRow165Valid (j : Fin 339) (h : 165 ≤ j.val) :
    let route := (RouteRow165[j.val - 165]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 165, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 165 < 174 := @Nat.sub_lt_sub_right j.val 339 165 h j.isLt
  let k : Fin 174 := ⟨j.val - 165, hj⟩
  have he : 165 + (j.val - 165) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow165OK k
  unfold RouteRow165Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow165[j.val - 165]?.getD default)
    (packedImage 1 RouteRow165Reversals (j.val - 165) == 1)
    (blockIndex 165, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 165 (by decide)] using hk)
theorem RouteRow170Valid (j : Fin 339) (h : 170 ≤ j.val) :
    let route := (RouteRow170[j.val - 170]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 170, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 170 < 169 := @Nat.sub_lt_sub_right j.val 339 170 h j.isLt
  let k : Fin 169 := ⟨j.val - 170, hj⟩
  have he : 170 + (j.val - 170) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow170OK k
  unfold RouteRow170Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow170[j.val - 170]?.getD default)
    (packedImage 1 RouteRow170Reversals (j.val - 170) == 1)
    (blockIndex 170, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 170 (by decide)] using hk)
theorem RouteRow295Valid (j : Fin 339) (h : 295 ≤ j.val) :
    let route := (RouteRow295[j.val - 295]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 295, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 295 < 44 := @Nat.sub_lt_sub_right j.val 339 295 h j.isLt
  let k : Fin 44 := ⟨j.val - 295, hj⟩
  have he : 295 + (j.val - 295) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow295OK k
  unfold RouteRow295Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow295[j.val - 295]?.getD default)
    (packedImage 1 RouteRow295Reversals (j.val - 295) == 1)
    (blockIndex 295, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 295 (by decide)] using hk)
theorem RouteRow296Valid (j : Fin 339) (h : 296 ≤ j.val) :
    let route := (RouteRow296[j.val - 296]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 296, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 296 < 43 := @Nat.sub_lt_sub_right j.val 339 296 h j.isLt
  let k : Fin 43 := ⟨j.val - 296, hj⟩
  have he : 296 + (j.val - 296) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow296OK k
  unfold RouteRow296Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow296[j.val - 296]?.getD default)
    (packedImage 1 RouteRow296Reversals (j.val - 296) == 1)
    (blockIndex 296, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 296 (by decide)] using hk)
theorem RouteRow302Valid (j : Fin 339) (h : 302 ≤ j.val) :
    let route := (RouteRow302[j.val - 302]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 302, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 302 < 37 := @Nat.sub_lt_sub_right j.val 339 302 h j.isLt
  let k : Fin 37 := ⟨j.val - 302, hj⟩
  have he : 302 + (j.val - 302) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow302OK k
  unfold RouteRow302Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow302[j.val - 302]?.getD default)
    (packedImage 1 RouteRow302Reversals (j.val - 302) == 1)
    (blockIndex 302, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 302 (by decide)] using hk)
theorem RouteRow305Valid (j : Fin 339) (h : 305 ≤ j.val) :
    let route := (RouteRow305[j.val - 305]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 305, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 305 < 34 := @Nat.sub_lt_sub_right j.val 339 305 h j.isLt
  let k : Fin 34 := ⟨j.val - 305, hj⟩
  have he : 305 + (j.val - 305) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow305OK k
  unfold RouteRow305Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow305[j.val - 305]?.getD default)
    (packedImage 1 RouteRow305Reversals (j.val - 305) == 1)
    (blockIndex 305, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 305 (by decide)] using hk)
theorem RouteRow306Valid (j : Fin 339) (h : 306 ≤ j.val) :
    let route := (RouteRow306[j.val - 306]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 306, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 306 < 33 := @Nat.sub_lt_sub_right j.val 339 306 h j.isLt
  let k : Fin 33 := ⟨j.val - 306, hj⟩
  have he : 306 + (j.val - 306) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow306OK k
  unfold RouteRow306Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow306[j.val - 306]?.getD default)
    (packedImage 1 RouteRow306Reversals (j.val - 306) == 1)
    (blockIndex 306, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 306 (by decide)] using hk)
theorem RouteRow309Valid (j : Fin 339) (h : 309 ≤ j.val) :
    let route := (RouteRow309[j.val - 309]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 309, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 309 < 30 := @Nat.sub_lt_sub_right j.val 339 309 h j.isLt
  let k : Fin 30 := ⟨j.val - 309, hj⟩
  have he : 309 + (j.val - 309) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow309OK k
  unfold RouteRow309Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow309[j.val - 309]?.getD default)
    (packedImage 1 RouteRow309Reversals (j.val - 309) == 1)
    (blockIndex 309, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 309 (by decide)] using hk)
theorem RouteRow310Valid (j : Fin 339) (h : 310 ≤ j.val) :
    let route := (RouteRow310[j.val - 310]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 310, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 310 < 29 := @Nat.sub_lt_sub_right j.val 339 310 h j.isLt
  let k : Fin 29 := ⟨j.val - 310, hj⟩
  have he : 310 + (j.val - 310) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow310OK k
  unfold RouteRow310Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow310[j.val - 310]?.getD default)
    (packedImage 1 RouteRow310Reversals (j.val - 310) == 1)
    (blockIndex 310, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 310 (by decide)] using hk)
theorem RouteRow313Valid (j : Fin 339) (h : 313 ≤ j.val) :
    let route := (RouteRow313[j.val - 313]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 313, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 313 < 26 := @Nat.sub_lt_sub_right j.val 339 313 h j.isLt
  let k : Fin 26 := ⟨j.val - 313, hj⟩
  have he : 313 + (j.val - 313) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow313OK k
  unfold RouteRow313Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow313[j.val - 313]?.getD default)
    (packedImage 1 RouteRow313Reversals (j.val - 313) == 1)
    (blockIndex 313, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 313 (by decide)] using hk)
theorem RouteRow327Valid (j : Fin 339) (h : 327 ≤ j.val) :
    let route := (RouteRow327[j.val - 327]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 327, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 327 < 12 := @Nat.sub_lt_sub_right j.val 339 327 h j.isLt
  let k : Fin 12 := ⟨j.val - 327, hj⟩
  have he : 327 + (j.val - 327) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow327OK k
  unfold RouteRow327Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow327[j.val - 327]?.getD default)
    (packedImage 1 RouteRow327Reversals (j.val - 327) == 1)
    (blockIndex 327, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 327 (by decide)] using hk)
theorem RouteRow328Valid (j : Fin 339) (h : 328 ≤ j.val) :
    let route := (RouteRow328[j.val - 328]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 328, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 328 < 11 := @Nat.sub_lt_sub_right j.val 339 328 h j.isLt
  let k : Fin 11 := ⟨j.val - 328, hj⟩
  have he : 328 + (j.val - 328) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow328OK k
  unfold RouteRow328Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow328[j.val - 328]?.getD default)
    (packedImage 1 RouteRow328Reversals (j.val - 328) == 1)
    (blockIndex 328, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 328 (by decide)] using hk)
theorem RouteRow331Valid (j : Fin 339) (h : 331 ≤ j.val) :
    let route := (RouteRow331[j.val - 331]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 331, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 331 < 8 := @Nat.sub_lt_sub_right j.val 339 331 h j.isLt
  let k : Fin 8 := ⟨j.val - 331, hj⟩
  have he : 331 + (j.val - 331) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow331OK k
  unfold RouteRow331Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow331[j.val - 331]?.getD default)
    (packedImage 1 RouteRow331Reversals (j.val - 331) == 1)
    (blockIndex 331, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 331 (by decide)] using hk)
theorem RouteRow336Valid (j : Fin 339) (h : 336 ≤ j.val) :
    let route := (RouteRow336[j.val - 336]?).getD default
    gluingEither (present := flagsPresent) (blockIndex 336, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 336 < 3 := @Nat.sub_lt_sub_right j.val 339 336 h j.isLt
  let k : Fin 3 := ⟨j.val - 336, hj⟩
  have he : 336 + (j.val - 336) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow336OK k
  unfold RouteRow336Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact numericPackedEitherRoute_sound actions imageTable imageTable_eq 9 packedImages
    (packedFlags_eq flagsSize packedImages imageTable packedImages_eq) 32
    representativePages numericPages numericPages_eq
    fallbackRepresentative
    (RouteRow336[j.val - 336]?.getD default)
    (packedImage 1 RouteRow336Reversals (j.val - 336) == 1)
    (blockIndex 336, j.cast flagsSize.symm) (by
      simpa only [Fin.val_cast, flagsSize, blockIndex_value 336 (by decide)] using hk)

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 339) : Fin 59 × List (Fin 2) :=
  (if i.val < 169 then (if i.val < 84 then (if i.val < 42 then (if i.val < 21 then (if i.val <
    10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (0, []) else (1, [])) else
    (if i.val < 3 then (1, [0, 0]) else (if i.val < 4 then (1, [1, 0, 0]) else (1, [0, 0, 0]))))
    else (if i.val < 7 then (if i.val < 6 then (1, [1, 0]) else (1, [0])) else (if i.val < 8
    then (2, []) else (if i.val < 9 then (3, []) else (4, []))))) else (if i.val < 15 then (if
    i.val < 12 then (if i.val < 11 then (5, []) else (4, [0, 0])) else (if i.val < 13 then (5, [
    0, 0]) else (if i.val < 14 then (4, [1, 0, 0]) else (5, [1, 0, 0])))) else (if i.val < 18
    then (if i.val < 16 then (6, []) else (if i.val < 17 then (7, []) else (8, []))) else (if
    i.val < 19 then (7, [0, 0]) else (if i.val < 20 then (8, [0, 0]) else (7, [1, 0, 0]))))))
    else (if i.val < 31 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (8, [1,
    0, 0]) else (2, [0])) else (if i.val < 24 then (3, [0]) else (if i.val < 25 then (7, [0, 0,
    0]) else (8, [0, 0, 0])))) else (if i.val < 28 then (if i.val < 27 then (7, [1, 0]) else (8,
    [1, 0])) else (if i.val < 29 then (7, [0]) else (if i.val < 30 then (8, [0]) else (4, [0, 0,
    0]))))) else (if i.val < 36 then (if i.val < 33 then (if i.val < 32 then (5, [0, 0, 0]) else
    (4, [1, 0])) else (if i.val < 34 then (5, [1, 0]) else (if i.val < 35 then (4, [0]) else (5,
    [0])))) else (if i.val < 39 then (if i.val < 37 then (6, [0]) else (if i.val < 38 then (9, [
    ]) else (10, []))) else (if i.val < 40 then (10, [0, 0]) else (if i.val < 41 then (10, [1,
    0, 0]) else (11, []))))))) else (if i.val < 63 then (if i.val < 52 then (if i.val < 47 then
    (if i.val < 44 then (if i.val < 43 then (10, [0, 0, 0]) else (10, [1, 0])) else (if i.val <
    45 then (10, [0]) else (if i.val < 46 then (11, [0]) else (12, [])))) else (if i.val < 49
    then (if i.val < 48 then (13, []) else (14, [])) else (if i.val < 50 then (15, []) else (if
    i.val < 51 then (16, []) else (17, []))))) else (if i.val < 57 then (if i.val < 54 then (if
    i.val < 53 then (16, [1]) else (17, [1])) else (if i.val < 55 then (14, [0, 0, 0]) else (if
    i.val < 56 then (15, [0, 0, 0]) else (16, [0, 0, 0])))) else (if i.val < 60 then (if i.val <
    58 then (17, [0, 0, 0]) else (if i.val < 59 then (16, [1, 0, 0, 0]) else (17, [1, 0, 0, 0
    ]))) else (if i.val < 61 then (18, []) else (if i.val < 62 then (19, []) else (20, []))))))
    else (if i.val < 73 then (if i.val < 68 then (if i.val < 65 then (if i.val < 64 then (21, [
    ]) else (21, [1])) else (if i.val < 66 then (22, []) else (if i.val < 67 then (23, []) else
    (24, [])))) else (if i.val < 70 then (if i.val < 69 then (24, [1]) else (25, [])) else (if
    i.val < 71 then (19, [0, 0, 0]) else (if i.val < 72 then (23, [0, 0, 0]) else (24, [0, 0, 0
    ]))))) else (if i.val < 78 then (if i.val < 75 then (if i.val < 74 then (24, [1, 0, 0, 0])
    else (20, [0, 0, 0])) else (if i.val < 76 then (21, [0, 0, 0]) else (if i.val < 77 then (21,
    [1, 0, 0, 0]) else (22, [0, 0, 0])))) else (if i.val < 81 then (if i.val < 79 then (25, [0,
    0, 0]) else (if i.val < 80 then (26, []) else (27, []))) else (if i.val < 82 then (28, [])
    else (if i.val < 83 then (28, [1]) else (29, [])))))))) else (if i.val < 126 then (if i.val
    < 105 then (if i.val < 94 then (if i.val < 89 then (if i.val < 86 then (if i.val < 85 then
    (27, [0, 0, 0]) else (28, [0, 0, 0])) else (if i.val < 87 then (28, [1, 0, 0, 0]) else (if
    i.val < 88 then (29, [0, 0, 0]) else (30, [])))) else (if i.val < 91 then (if i.val < 90
    then (12, [0, 0]) else (13, [0, 0])) else (if i.val < 92 then (16, [0, 0, 1]) else (if i.val
    < 93 then (17, [0, 0, 1]) else (14, [0, 0]))))) else (if i.val < 99 then (if i.val < 96 then
    (if i.val < 95 then (15, [0, 0]) else (16, [0, 0])) else (if i.val < 97 then (17, [0, 0])
    else (if i.val < 98 then (16, [1, 0]) else (17, [1, 0])))) else (if i.val < 102 then (if
    i.val < 100 then (14, [1, 0]) else (if i.val < 101 then (15, [1, 0]) else (16, [1, 0, 1])))
    else (if i.val < 103 then (17, [1, 0, 1]) else (if i.val < 104 then (18, [0, 0]) else (19, [
    0, 0])))))) else (if i.val < 115 then (if i.val < 110 then (if i.val < 107 then (if i.val <
    106 then (21, [0, 0, 1]) else (20, [0, 0])) else (if i.val < 108 then (21, [0, 0]) else (if
    i.val < 109 then (22, [0, 0]) else (24, [0, 0, 1])))) else (if i.val < 112 then (if i.val <
    111 then (23, [0, 0]) else (24, [0, 0])) else (if i.val < 113 then (25, [0, 0]) else (if
    i.val < 114 then (19, [1, 0]) else (24, [1, 0]))))) else (if i.val < 120 then (if i.val <
    117 then (if i.val < 116 then (23, [1, 0]) else (24, [1, 0, 1])) else (if i.val < 118 then
    (21, [1, 0]) else (if i.val < 119 then (20, [1, 0]) else (21, [1, 0, 1])))) else (if i.val <
    123 then (if i.val < 121 then (22, [1, 0]) else (if i.val < 122 then (25, [1, 0]) else (26,
    [0, 0]))) else (if i.val < 124 then (28, [0, 0, 1]) else (if i.val < 125 then (27, [0, 0])
    else (28, [0, 0]))))))) else (if i.val < 147 then (if i.val < 136 then (if i.val < 131 then
    (if i.val < 128 then (if i.val < 127 then (29, [0, 0]) else (28, [1, 0])) else (if i.val <
    129 then (27, [1, 0]) else (if i.val < 130 then (28, [1, 0, 1]) else (29, [1, 0])))) else
    (if i.val < 133 then (if i.val < 132 then (30, [0, 0]) else (31, [])) else (if i.val < 134
    then (32, []) else (if i.val < 135 then (32, [0, 0, 1]) else (33, []))))) else (if i.val <
    141 then (if i.val < 138 then (if i.val < 137 then (32, [0, 0, 0]) else (32, [1, 0])) else
    (if i.val < 139 then (33, [1, 0]) else (if i.val < 140 then (34, []) else (34, [1, 0]))))
    else (if i.val < 144 then (if i.val < 142 then (35, []) else (if i.val < 143 then (36, [])
    else (36, [0, 0, 1]))) else (if i.val < 145 then (37, []) else (if i.val < 146 then (38, [])
    else (39, [])))))) else (if i.val < 158 then (if i.val < 152 then (if i.val < 149 then (if
    i.val < 148 then (39, [0, 0, 1]) else (40, [])) else (if i.val < 150 then (41, []) else (if
    i.val < 151 then (41, [0, 0, 1]) else (35, [1, 0])))) else (if i.val < 155 then (if i.val <
    153 then (39, [0, 0, 0]) else (if i.val < 154 then (39, [1, 0]) else (40, [1, 0]))) else (if
    i.val < 156 then (36, [0, 0, 0]) else (if i.val < 157 then (36, [1, 0]) else (37, [1, 0
    ]))))) else (if i.val < 163 then (if i.val < 160 then (if i.val < 159 then (38, [1, 0]) else
    (41, [0, 0, 0])) else (if i.val < 161 then (41, [1, 0]) else (if i.val < 162 then (42, [])
    else (43, [])))) else (if i.val < 166 then (if i.val < 164 then (43, [0, 0, 1]) else (if
    i.val < 165 then (44, []) else (45, []))) else (if i.val < 167 then (43, [0, 0, 0]) else (if
    i.val < 168 then (43, [1, 0]) else (44, [1, 0]))))))))) else (if i.val < 254 then (if i.val
    < 211 then (if i.val < 190 then (if i.val < 179 then (if i.val < 174 then (if i.val < 171
    then (if i.val < 170 then (45, [1, 0]) else (46, [])) else (if i.val < 172 then (46, [1, 0])
    else (if i.val < 173 then (12, [0]) else (13, [0])))) else (if i.val < 176 then (if i.val <
    175 then (16, [0, 0, 0, 0]) else (17, [0, 0, 0, 0])) else (if i.val < 177 then (16, [1, 0, 0
    ]) else (if i.val < 178 then (17, [1, 0, 0]) else (14, [1, 0, 0]))))) else (if i.val < 184
    then (if i.val < 181 then (if i.val < 180 then (15, [1, 0, 0]) else (16, [0])) else (if
    i.val < 182 then (17, [0]) else (if i.val < 183 then (16, [0, 1]) else (17, [0, 1])))) else
    (if i.val < 187 then (if i.val < 185 then (14, [0]) else (if i.val < 186 then (15, [0]) else
    (18, [0]))) else (if i.val < 188 then (19, [1, 0, 0]) else (if i.val < 189 then (21, [0, 0,
    0, 0]) else (21, [1, 0, 0])))))) else (if i.val < 200 then (if i.val < 195 then (if i.val <
    192 then (if i.val < 191 then (20, [1, 0, 0]) else (22, [1, 0, 0])) else (if i.val < 193
    then (24, [0, 0, 0, 0]) else (if i.val < 194 then (24, [1, 0, 0]) else (23, [1, 0, 0]))))
    else (if i.val < 197 then (if i.val < 196 then (25, [1, 0, 0]) else (19, [0])) else (if
    i.val < 198 then (24, [0]) else (if i.val < 199 then (24, [0, 1]) else (23, [0]))))) else
    (if i.val < 205 then (if i.val < 202 then (if i.val < 201 then (21, [0]) else (21, [0, 1]))
    else (if i.val < 203 then (20, [0]) else (if i.val < 204 then (22, [0]) else (25, [0]))))
    else (if i.val < 208 then (if i.val < 206 then (26, [0]) else (if i.val < 207 then (28, [0,
    0, 0, 0]) else (28, [1, 0, 0]))) else (if i.val < 209 then (27, [1, 0, 0]) else (if i.val <
    210 then (29, [1, 0, 0]) else (28, [0]))))))) else (if i.val < 232 then (if i.val < 221 then
    (if i.val < 216 then (if i.val < 213 then (if i.val < 212 then (28, [0, 1]) else (27, [0]))
    else (if i.val < 214 then (29, [0]) else (if i.val < 215 then (30, [0]) else (31, [0]))))
    else (if i.val < 218 then (if i.val < 217 then (32, [1]) else (33, [1])) else (if i.val <
    219 then (32, [0, 0, 0, 0]) else (if i.val < 220 then (32, [1, 0, 0, 0]) else (33, [0])))))
    else (if i.val < 226 then (if i.val < 223 then (if i.val < 222 then (32, [0]) else (34, [1
    ])) else (if i.val < 224 then (34, [0]) else (if i.val < 225 then (35, [1]) else (36, [1
    ])))) else (if i.val < 229 then (if i.val < 227 then (37, [1]) else (if i.val < 228 then
    (36, [0, 0, 0, 0]) else (38, [1]))) else (if i.val < 230 then (39, [1]) else (if i.val < 231
    then (40, [1]) else (39, [0, 0, 0, 0])))))) else (if i.val < 243 then (if i.val < 237 then
    (if i.val < 234 then (if i.val < 233 then (41, [1]) else (41, [0, 0, 0, 0])) else (if i.val
    < 235 then (35, [0]) else (if i.val < 236 then (39, [1, 0, 0, 0]) else (40, [0])))) else (if
    i.val < 240 then (if i.val < 238 then (39, [0]) else (if i.val < 239 then (36, [1, 0, 0, 0])
    else (37, [0]))) else (if i.val < 241 then (36, [0]) else (if i.val < 242 then (38, [0])
    else (41, [1, 0, 0, 0]))))) else (if i.val < 248 then (if i.val < 245 then (if i.val < 244
    then (41, [0]) else (42, [0])) else (if i.val < 246 then (43, [1]) else (if i.val < 247 then
    (44, [1]) else (43, [0, 0, 0, 0])))) else (if i.val < 251 then (if i.val < 249 then (45, [1
    ]) else (if i.val < 250 then (43, [1, 0, 0, 0]) else (44, [0]))) else (if i.val < 252 then
    (43, [0]) else (if i.val < 253 then (45, [0]) else (46, [1])))))))) else (if i.val < 296
    then (if i.val < 275 then (if i.val < 264 then (if i.val < 259 then (if i.val < 256 then (if
    i.val < 255 then (46, [0]) else (31, [0, 0])) else (if i.val < 257 then (33, [0, 0]) else
    (if i.val < 258 then (32, [0, 0]) else (32, [1, 0, 0])))) else (if i.val < 261 then (if
    i.val < 260 then (33, [0, 1]) else (32, [1, 0, 1])) else (if i.val < 262 then (32, [0, 1])
    else (if i.val < 263 then (34, [0, 0]) else (34, [0, 1]))))) else (if i.val < 269 then (if
    i.val < 266 then (if i.val < 265 then (35, [0, 0]) else (37, [0, 0])) else (if i.val < 267
    then (36, [0, 0]) else (if i.val < 268 then (36, [1, 0, 0]) else (38, [0, 0])))) else (if
    i.val < 272 then (if i.val < 270 then (40, [0, 0]) else (if i.val < 271 then (39, [0, 0])
    else (39, [1, 0, 0]))) else (if i.val < 273 then (41, [0, 0]) else (if i.val < 274 then (41,
    [1, 0, 0]) else (35, [0, 1])))))) else (if i.val < 285 then (if i.val < 280 then (if i.val <
    277 then (if i.val < 276 then (40, [0, 1]) else (39, [1, 0, 1])) else (if i.val < 278 then
    (39, [0, 1]) else (if i.val < 279 then (37, [0, 1]) else (36, [1, 0, 1])))) else (if i.val <
    282 then (if i.val < 281 then (36, [0, 1]) else (38, [0, 1])) else (if i.val < 283 then (41,
    [1, 0, 1]) else (if i.val < 284 then (41, [0, 1]) else (42, [0, 0]))))) else (if i.val < 290
    then (if i.val < 287 then (if i.val < 286 then (44, [0, 0]) else (43, [0, 0])) else (if
    i.val < 288 then (43, [1, 0, 0]) else (if i.val < 289 then (45, [0, 0]) else (44, [0, 1]))))
    else (if i.val < 293 then (if i.val < 291 then (43, [1, 0, 1]) else (if i.val < 292 then
    (43, [0, 1]) else (45, [0, 1]))) else (if i.val < 294 then (46, [0, 0]) else (if i.val < 295
    then (46, [0, 1]) else (47, []))))))) else (if i.val < 317 then (if i.val < 306 then (if
    i.val < 301 then (if i.val < 298 then (if i.val < 297 then (48, []) else (48, [0, 0])) else
    (if i.val < 299 then (48, [1, 0, 0]) else (if i.val < 300 then (48, [0, 0, 0]) else (48, [1,
    0])))) else (if i.val < 303 then (if i.val < 302 then (48, [0]) else (49, [])) else (if
    i.val < 304 then (49, [0, 0]) else (if i.val < 305 then (49, [0]) else (50, []))))) else (if
    i.val < 311 then (if i.val < 308 then (if i.val < 307 then (51, []) else (51, [0, 0])) else
    (if i.val < 309 then (51, [1, 0, 0]) else (if i.val < 310 then (52, []) else (53, []))))
    else (if i.val < 314 then (if i.val < 312 then (53, [0, 0]) else (if i.val < 313 then (53, [
    1, 0, 0]) else (54, []))) else (if i.val < 315 then (54, [0, 0]) else (if i.val < 316 then
    (54, [1, 0, 0]) else (50, [0])))))) else (if i.val < 328 then (if i.val < 322 then (if i.val
    < 319 then (if i.val < 318 then (53, [0, 0, 0]) else (53, [1, 0])) else (if i.val < 320 then
    (53, [0]) else (if i.val < 321 then (51, [0, 0, 0]) else (51, [1, 0])))) else (if i.val <
    325 then (if i.val < 323 then (51, [0]) else (if i.val < 324 then (52, [0]) else (54, [0, 0,
    0]))) else (if i.val < 326 then (54, [1, 0]) else (if i.val < 327 then (54, [0]) else (55, [
    ]))))) else (if i.val < 333 then (if i.val < 330 then (if i.val < 329 then (56, []) else
    (56, [0, 0])) else (if i.val < 331 then (56, [1, 0, 0]) else (if i.val < 332 then (57, [])
    else (56, [0, 0, 0])))) else (if i.val < 336 then (if i.val < 334 then (56, [1, 0]) else (if
    i.val < 335 then (56, [0]) else (57, [0]))) else (if i.val < 337 then (58, []) else (if
    i.val < 338 then (58, [0, 0]) else (58, [0]))))))))))

local notation "baseIndex" => Fin.ofNat _

/-- The base flag positions from which row routes begin. -/
def bases (i : Fin 59) : Fin 339 :=
  (if i.val < 29 then (if i.val < 14 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1
    then baseIndex 0 else (if i.val < 2 then baseIndex 1 else baseIndex 7)) else (if i.val <
    5 then (if i.val < 4 then baseIndex 8 else baseIndex 9) else (if i.val < 6 then baseIndex
    10 else baseIndex 15))) else (if i.val < 10 then (if i.val < 8 then baseIndex 16 else (if
    i.val < 9 then baseIndex 17 else baseIndex 37)) else (if i.val < 12 then (if i.val < 11
    then baseIndex 38 else baseIndex 41) else (if i.val < 13 then baseIndex 46 else
    baseIndex 47)))) else (if i.val < 21 then (if i.val < 17 then (if i.val < 15 then
    baseIndex 48 else (if i.val < 16 then baseIndex 49 else baseIndex 50)) else (if i.val <
    19 then (if i.val < 18 then baseIndex 51 else baseIndex 60) else (if i.val < 20 then
    baseIndex 61 else baseIndex 62))) else (if i.val < 25 then (if i.val < 23 then (if i.val <
    22 then baseIndex 63 else baseIndex 65) else (if i.val < 24 then baseIndex 66 else
    baseIndex 67)) else (if i.val < 27 then (if i.val < 26 then baseIndex 69 else baseIndex
    79) else (if i.val < 28 then baseIndex 80 else baseIndex 81))))) else (if i.val < 44 then
    (if i.val < 36 then (if i.val < 32 then (if i.val < 30 then baseIndex 83 else (if i.val <
    31 then baseIndex 88 else baseIndex 132)) else (if i.val < 34 then (if i.val < 33 then
    baseIndex 133 else baseIndex 135) else (if i.val < 35 then baseIndex 139 else baseIndex
    141))) else (if i.val < 40 then (if i.val < 38 then (if i.val < 37 then baseIndex 142 else
    baseIndex 144) else (if i.val < 39 then baseIndex 145 else baseIndex 146)) else (if i.val
    < 42 then (if i.val < 41 then baseIndex 148 else baseIndex 149) else (if i.val < 43 then
    baseIndex 161 else baseIndex 162)))) else (if i.val < 51 then (if i.val < 47 then (if
    i.val < 45 then baseIndex 164 else (if i.val < 46 then baseIndex 165 else baseIndex 170))
    else (if i.val < 49 then (if i.val < 48 then baseIndex 295 else baseIndex 296) else (if
    i.val < 50 then baseIndex 302 else baseIndex 305))) else (if i.val < 55 then (if i.val <
    53 then (if i.val < 52 then baseIndex 306 else baseIndex 309) else (if i.val < 54 then
    baseIndex 310 else baseIndex 313)) else (if i.val < 57 then (if i.val < 56 then baseIndex
    327 else baseIndex 328) else (if i.val < 58 then baseIndex 331 else baseIndex 336))))))

/-- The base flag position of the selected flag's row route. -/
def firstBase (i : Fin 339) : Fin 339 := bases (firstRoute i).1

/-- The validity condition for the selected row route's first flag. -/
abbrev firstClassCheck (i : Fin 339) : Prop :=
  (sizedRun flagsSize actions (firstRoute i).2 i i).1.val = (firstBase i).val ∧ firstBase i ≤ i ∧
    ∀ g, firstBase (sizedImage flagsSize actions g i) = firstBase i

theorem firstClassPart0 : ∀ i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (0 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart1 : ∀ i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (1 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart2 : ∀ i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (2 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart3 : ∀ i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (3 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart4 : ∀ i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (4 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart5 : ∀ i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (5 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart6 : ∀ i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (6 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart7 : ∀ i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (7 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart8 : ∀ i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (8 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart9 : ∀ i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (9 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart10 : ∀ i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (10 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart11 : ∀ i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (11 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart12 : ∀ i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (12 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart13 : ∀ i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (13 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart14 : ∀ i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (14 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart15 : ∀ i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (15 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart16 : ∀ i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (16 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart17 : ∀ i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (17 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart18 : ∀ i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (18 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart19 : ∀ i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (19 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart20 : ∀ i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (20 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel
theorem firstClassPart21 : ∀ i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16))),
    firstClassCheck (indexFromSlice (21 : Fin ((339 + 15) / 16)) i) := by
  unfold firstClassCheck
  decide +kernel

theorem firstClassAll : ∀ i : Fin 339, firstClassCheck i := by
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
  · exact firstClassPart19
  · exact firstClassPart20
  · exact firstClassPart21

/-- The cell routes for the selected base flag positions. -/
def routeRows (i : Fin 59) : Array (Route 2) :=
  (if i.val < 29 then (if i.val < 14 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1
    then RouteRow000 else (if i.val < 2 then RouteRow001 else RouteRow007)) else (if i.val < 5
    then (if i.val < 4 then RouteRow008 else RouteRow009) else (if i.val < 6 then RouteRow010
    else RouteRow015))) else (if i.val < 10 then (if i.val < 8 then RouteRow016 else (if i.val <
    9 then RouteRow017 else RouteRow037)) else (if i.val < 12 then (if i.val < 11 then
    RouteRow038 else RouteRow041) else (if i.val < 13 then RouteRow046 else RouteRow047)))) else
    (if i.val < 21 then (if i.val < 17 then (if i.val < 15 then RouteRow048 else (if i.val < 16
    then RouteRow049 else RouteRow050)) else (if i.val < 19 then (if i.val < 18 then RouteRow051
    else RouteRow060) else (if i.val < 20 then RouteRow061 else RouteRow062))) else (if i.val <
    25 then (if i.val < 23 then (if i.val < 22 then RouteRow063 else RouteRow065) else (if i.val
    < 24 then RouteRow066 else RouteRow067)) else (if i.val < 27 then (if i.val < 26 then
    RouteRow069 else RouteRow079) else (if i.val < 28 then RouteRow080 else RouteRow081)))))
    else (if i.val < 44 then (if i.val < 36 then (if i.val < 32 then (if i.val < 30 then
    RouteRow083 else (if i.val < 31 then RouteRow088 else RouteRow132)) else (if i.val < 34 then
    (if i.val < 33 then RouteRow133 else RouteRow135) else (if i.val < 35 then RouteRow139 else
    RouteRow141))) else (if i.val < 40 then (if i.val < 38 then (if i.val < 37 then RouteRow142
    else RouteRow144) else (if i.val < 39 then RouteRow145 else RouteRow146)) else (if i.val <
    42 then (if i.val < 41 then RouteRow148 else RouteRow149) else (if i.val < 43 then
    RouteRow161 else RouteRow162)))) else (if i.val < 51 then (if i.val < 47 then (if i.val < 45
    then RouteRow164 else (if i.val < 46 then RouteRow165 else RouteRow170)) else (if i.val < 49
    then (if i.val < 48 then RouteRow295 else RouteRow296) else (if i.val < 50 then RouteRow302
    else RouteRow305))) else (if i.val < 55 then (if i.val < 53 then (if i.val < 52 then
    RouteRow306 else RouteRow309) else (if i.val < 54 then RouteRow310 else RouteRow313)) else
    (if i.val < 57 then (if i.val < 56 then RouteRow327 else RouteRow328) else (if i.val < 58
    then RouteRow331 else RouteRow336))))))

/-- Read the route to a representative from a base row and column. -/
def rowRoute (a : Fin 59) (j : Fin 339) : Route 2 :=
  ((routeRows a)[j.val - (bases a).val]?).getD default

private theorem rowAt (a : Fin 59) (j : Fin 339)
    (index : ℕ) (row : Array (Route 2)) (h : bases a ≤ j)
    (valid : index ≤ j.val →
      gluingEither (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative
        (row[j.val - index]?.getD default)).keys) (bound : index < 339)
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

theorem rowKeys_eq (a : Fin 59) (j : Fin 339) (h : bases a ≤ j) :
    gluingEither (present := flagsPresent) ((bases a).cast flagsSize.symm, j.cast flagsSize.symm)
      (pagedRepresentative 32 representativePages fallbackRepresentative (rowRoute a j)).keys := by
  fin_cases a
  · exact rowAt _ _ 0 _ h (RouteRow000Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 1 _ h (RouteRow001Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 7 _ h (RouteRow007Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 8 _ h (RouteRow008Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 9 _ h (RouteRow009Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 10 _ h (RouteRow010Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 15 _ h (RouteRow015Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 16 _ h (RouteRow016Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 17 _ h (RouteRow017Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 37 _ h (RouteRow037Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 38 _ h (RouteRow038Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 41 _ h (RouteRow041Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 46 _ h (RouteRow046Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 47 _ h (RouteRow047Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 48 _ h (RouteRow048Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 49 _ h (RouteRow049Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 50 _ h (RouteRow050Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 51 _ h (RouteRow051Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 60 _ h (RouteRow060Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 61 _ h (RouteRow061Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 62 _ h (RouteRow062Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 63 _ h (RouteRow063Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 65 _ h (RouteRow065Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 66 _ h (RouteRow066Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 67 _ h (RouteRow067Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 69 _ h (RouteRow069Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 79 _ h (RouteRow079Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 80 _ h (RouteRow080Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 81 _ h (RouteRow081Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 83 _ h (RouteRow083Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 88 _ h (RouteRow088Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 132 _ h (RouteRow132Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 133 _ h (RouteRow133Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 135 _ h (RouteRow135Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 139 _ h (RouteRow139Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 141 _ h (RouteRow141Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 142 _ h (RouteRow142Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 144 _ h (RouteRow144Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 145 _ h (RouteRow145Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 146 _ h (RouteRow146Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 148 _ h (RouteRow148Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 149 _ h (RouteRow149Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 161 _ h (RouteRow161Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 162 _ h (RouteRow162Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 164 _ h (RouteRow164Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 165 _ h (RouteRow165Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 170 _ h (RouteRow170Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 295 _ h (RouteRow295Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 296 _ h (RouteRow296Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 302 _ h (RouteRow302Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 305 _ h (RouteRow305Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 306 _ h (RouteRow306Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 309 _ h (RouteRow309Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 310 _ h (RouteRow310Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 313 _ h (RouteRow313Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 327 _ h (RouteRow327Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 328 _ h (RouteRow328Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 331 _ h (RouteRow331Valid j) (by decide) (by checked_rfl) (by checked_rfl)
  · exact rowAt _ _ 336 _ h (RouteRow336Valid j) (by decide) (by checked_rfl) (by checked_rfl)

/-- Apply the first row route's actions to the specified column position. -/
def firstColumn (i j : Fin 339) : Fin 339 :=
  (sizedRun flagsSize actions (firstRoute i).2 j j).2


/-- Evaluate the same action on a column using its already verified packed images. -/
def fastColumn (i j : Fin 339) : Fin 339 :=
  ⟨(runPacked 339 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 339,
    Nat.mod_lt _ (by decide)⟩

theorem fastColumn_eq (i j : Fin 339) : fastColumn i j = firstColumn i j := by
  apply Fin.ext
  change (runPacked 339 9 packedImages (firstRoute i).2 (j.val, j.val)).2 % 339 =
    (sizedRun flagsSize actions (firstRoute i).2 j j).2.val
  exact runPacked_column_eq_sized flagsSize actions packedImages imageTable imageTable_eq
    packedImages_eq (firstRoute i).2 j j

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 339) : Route 2 :=
  if firstBase i ≤ firstBase j then rowRoute (firstRoute i).1 (fastColumn i j)
  else rowRoute (firstRoute j).1 (fastColumn j i)

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 339) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)).keys

theorem firstCell_keys (i j : Fin 339) (h : firstBase i ≤ firstBase j) :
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

theorem keys_eq (i j : Fin 339) (_h : i ≤ j) :
    gluingEither (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm)
      (keys i j) := by
  by_cases h : firstBase i ≤ firstBase j
  · simpa only [keys, routeAt, fastColumn_eq, ite_eq_left h] using firstCell_keys i j h
  · have hs := firstCell_keys j i (le_of_not_ge h)
    simpa only [keys, routeAt, fastColumn_eq, ite_eq_right h] using (gluingEither_swap _ _ _).mpr hs

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block334 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block334

open EN.Certificate.ReplayGluingRows.Block334 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block334.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block334.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block334.keys (i.cast flagsSize)
    (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block334.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) ∨ (flags j).replayGluing (flags i) = some
      (keys i j) := by
  have checked := EN.Certificate.ReplayFlagActions.Block334.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block334.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block334.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block334.matrixQ_eq i j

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
    replayBlockTerms ReplaySquareRows.Block334.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block334.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block334.matrixQ
    ReplayFlagActions.Block334.keys

theorem termSlice_numeric (start count : ℕ) (h : start + count ≤ 339) :
    termSlice start count (flagsSize.symm ▸ h) =
      replayBlockTermsSlice ReplaySquareRows.Block334.matrixQ (reflectUpperKeys
        ReplayFlagActions.Block334.keys) start count h :=
  VerifiedFlagAction.replayBlockTermsSlice_cast flagsSize
    ReplaySquareRows.Block334.matrixQ
    ReplayFlagActions.Block334.keys start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block334
end
end
