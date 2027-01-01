/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block345.Flags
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
345. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block345.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block345


open EN.Certificate.ReplayGluingRows.Block345

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 0, 3, 2, 4, 6, 5, 9, 10, 7, 8, 13, 14, 11, 12, 15, 16, 17,
    20, 21, 18, 19, 48, 49, 46, 47, 52, 53, 50, 51, 54, 55, 58, 59, 60, 56, 57, 62, 61, 64, 63,
    65, 66, 68, 69, 67, 24, 25, 22, 23, 28, 29, 26, 27, 30, 31, 35, 36, 32, 33, 34, 38, 37, 40,
    39, 41, 42, 45, 43, 44, 71, 70, 73, 72, 74, 77, 78, 75, 76, 80, 79, 82, 81, 83, 84, 87, 88,
    85, 86, 174, 175, 172, 173, 178, 179, 176, 177, 180, 181, 184, 185, 182, 183, 186, 188, 187,
    190, 189, 191, 192, 194, 193, 195, 216, 215, 218, 217, 219, 221, 222, 220, 223, 225, 224,
    227, 226, 228, 229, 231, 232, 230, 233, 197, 196, 199, 198, 200, 203, 201, 202, 204, 206,
    205, 208, 207, 209, 210, 213, 211, 212, 214, 235, 234, 237, 236, 238, 241, 242, 239, 240,
    243, 245, 244, 247, 246, 248, 249, 252, 253, 250, 251, 254, 91, 92, 89, 90, 95, 96, 93, 94,
    97, 98, 101, 102, 99, 100, 103, 105, 104, 107, 106, 108, 109, 111, 110, 112, 133, 132, 135,
    134, 136, 138, 139, 137, 140, 142, 141, 144, 143, 145, 146, 148, 149, 147, 150, 114, 113,
    116, 115, 117, 120, 118, 119, 121, 123, 122, 125, 124, 126, 127, 130, 128, 129, 131, 152,
    151, 154, 153, 155, 158, 159, 156, 157, 160, 162, 161, 164, 163, 165, 166, 169, 170, 167,
    168, 171, 256, 255, 258, 257, 259, 261, 260, 263, 262, 265, 264, 267, 266, 268, 269, 271,
    270, 273, 272, 296, 295, 298, 297, 299, 301, 302, 300, 304, 303, 306, 305, 308, 307, 309,
    310, 312, 313, 311, 315, 314, 275, 274, 277, 276, 278, 281, 279, 280, 283, 282, 285, 284,
    287, 286, 288, 289, 292, 290, 291, 294, 293, 317, 316, 319, 318, 320, 323, 324, 321, 322,
    326, 325, 328, 327, 330, 329, 331, 332, 335, 336, 333, 334, 338, 337]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

end EN.Certificate.ReplayFlagActions.Block345
end

/- EN.Certificate.ReplayFlagActions.Block345.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block345


end EN.Certificate.ReplayFlagActions.Block345
end
