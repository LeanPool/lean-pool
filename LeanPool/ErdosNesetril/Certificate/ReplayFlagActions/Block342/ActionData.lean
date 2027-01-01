/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block342.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
342. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block342.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block342


open EN.Certificate.ReplayGluingRows.Block342

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 3, 0, 2, 5, 4, 8, 9, 12, 13, 6, 7, 10, 11, 14, 17, 18, 15,
    16, 42, 43, 46, 47, 40, 41, 44, 45, 50, 51, 52, 48, 49, 54, 56, 53, 55, 57, 59, 60, 58, 154,
    155, 158, 159, 152, 153, 156, 157, 162, 163, 160, 161, 164, 166, 168, 165, 167, 169, 171,
    170, 172, 191, 193, 190, 192, 195, 196, 194, 197, 199, 201, 198, 200, 202, 204, 205, 203,
    206, 21, 22, 25, 26, 19, 20, 23, 24, 30, 31, 27, 28, 29, 33, 35, 32, 34, 36, 39, 37, 38, 62,
    64, 61, 63, 67, 68, 65, 66, 70, 72, 69, 71, 73, 76, 77, 74, 75, 174, 176, 173, 175, 179,
    177, 180, 178, 182, 184, 181, 183, 185, 188, 186, 189, 187, 208, 210, 207, 209, 213, 214,
    211, 215, 212, 217, 219, 216, 218, 220, 223, 224, 221, 225, 222, 80, 81, 84, 85, 78, 79, 82,
    83, 88, 89, 86, 87, 90, 92, 94, 91, 93, 95, 97, 96, 98, 117, 119, 116, 118, 121, 122, 120,
    123, 125, 127, 124, 126, 128, 130, 131, 129, 132, 227, 229, 226, 228, 231, 230, 233, 232,
    235, 237, 234, 236, 238, 240, 239, 242, 241, 263, 265, 262, 264, 267, 268, 266, 270, 269,
    272, 274, 271, 273, 275, 277, 278, 276, 280, 279, 100, 102, 99, 101, 105, 103, 104, 106,
    108, 110, 107, 109, 111, 114, 112, 113, 115, 134, 136, 133, 135, 139, 140, 137, 138, 141,
    143, 145, 142, 144, 146, 149, 150, 147, 148, 151, 244, 246, 243, 245, 249, 247, 251, 248,
    250, 253, 255, 252, 254, 256, 259, 257, 261, 258, 260, 282, 284, 281, 283, 287, 288, 285,
    290, 286, 289, 292, 294, 291, 293, 295, 298, 299, 296, 301, 297, 300]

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
def action1Images : Array ℕ := #[0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 23, 24, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 34, 33, 35, 36, 37, 38, 39, 78,
    79, 82, 83, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 93, 92, 94, 95, 96, 97, 98, 99, 101,
    100, 102, 103, 104, 105, 106, 107, 109, 108, 110, 111, 112, 113, 114, 115, 40, 41, 44, 45,
    42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 55, 54, 56, 57, 58, 59, 60, 61, 63, 62, 64, 65, 66,
    67, 68, 69, 71, 70, 72, 73, 74, 75, 76, 77, 116, 118, 117, 119, 120, 121, 123, 122, 124,
    126, 125, 127, 128, 129, 130, 132, 131, 133, 135, 134, 136, 137, 138, 139, 141, 140, 142,
    144, 143, 145, 146, 147, 148, 149, 151, 150, 152, 153, 156, 157, 154, 155, 158, 159, 160,
    161, 162, 163, 164, 165, 167, 166, 168, 169, 170, 171, 172, 173, 175, 174, 176, 177, 178,
    179, 180, 181, 183, 182, 184, 185, 186, 187, 188, 189, 226, 228, 227, 229, 230, 231, 232,
    233, 234, 236, 235, 237, 238, 239, 240, 241, 242, 243, 245, 244, 246, 247, 248, 249, 250,
    251, 252, 254, 253, 255, 256, 257, 258, 259, 260, 261, 190, 192, 191, 193, 194, 195, 196,
    197, 198, 200, 199, 201, 202, 203, 204, 205, 206, 207, 209, 208, 210, 211, 212, 213, 214,
    215, 216, 218, 217, 219, 220, 221, 222, 223, 224, 225, 262, 264, 263, 265, 266, 267, 269,
    268, 270, 271, 273, 272, 274, 275, 276, 277, 279, 278, 280, 281, 283, 282, 284, 285, 286,
    287, 289, 288, 290, 291, 293, 292, 294, 295, 296, 297, 298, 300, 299, 301]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block342
end

/- EN.Certificate.ReplayFlagActions.Block342.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block342


end EN.Certificate.ReplayFlagActions.Block342
end
