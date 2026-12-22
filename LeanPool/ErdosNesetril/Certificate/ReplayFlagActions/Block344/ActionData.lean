/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block344.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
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
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0452606

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
344. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block344.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block344


open EN.Certificate.ReplayGluingRows.Block344

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 3, 4, 1, 2, 5, 19, 20, 25, 26, 27, 28, 29, 21, 22, 23, 24,
    30, 31, 6, 7, 13, 14, 15, 16, 8, 9, 10, 11, 12, 17, 18, 32, 36, 37, 38, 33, 34, 35, 39, 78,
    79, 84, 85, 86, 87, 80, 81, 82, 83, 88, 89, 90, 99, 102, 103, 104, 100, 101, 105, 106, 91,
    95, 96, 92, 93, 94, 97, 98, 107, 111, 112, 113, 108, 109, 110, 114, 115, 40, 41, 46, 47, 48,
    49, 42, 43, 44, 45, 50, 51, 52, 61, 64, 65, 66, 62, 63, 67, 68, 53, 57, 58, 54, 55, 56, 59,
    60, 69, 73, 74, 75, 70, 71, 72, 76, 77, 116, 119, 120, 117, 118, 121, 123, 122, 133, 136,
    137, 138, 134, 135, 139, 141, 140, 124, 128, 129, 125, 126, 127, 130, 132, 131, 142, 146,
    147, 148, 143, 144, 145, 149, 151, 150, 152, 153, 158, 159, 160, 161, 154, 155, 156, 157,
    162, 163, 164, 173, 176, 177, 178, 174, 175, 179, 180, 165, 169, 170, 166, 167, 168, 171,
    172, 181, 185, 186, 187, 182, 183, 184, 188, 189, 226, 229, 230, 227, 228, 231, 232, 233,
    243, 246, 247, 248, 244, 245, 249, 250, 251, 234, 238, 239, 235, 236, 237, 240, 241, 242,
    252, 256, 257, 258, 253, 254, 255, 259, 260, 261, 190, 193, 194, 191, 192, 195, 196, 197,
    207, 210, 211, 212, 208, 209, 213, 214, 215, 198, 202, 203, 199, 200, 201, 204, 205, 206,
    216, 220, 221, 222, 217, 218, 219, 223, 224, 225, 262, 265, 266, 263, 264, 267, 269, 268,
    270, 281, 284, 285, 286, 282, 283, 287, 289, 288, 290, 271, 275, 276, 272, 273, 274, 277,
    279, 278, 280, 291, 295, 296, 297, 292, 293, 294, 298, 300, 299, 301]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

end EN.Certificate.ReplayFlagActions.Block344
end

/- EN.Certificate.ReplayFlagActions.Block344.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block344


end EN.Certificate.ReplayFlagActions.Block344
end
