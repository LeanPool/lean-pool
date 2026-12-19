/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block316.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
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

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
316. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block316.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block316


open EN.Certificate.ReplayGluingRows.Block316

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 1, 3, 2, 4, 5, 6, 7, 8, 11, 12, 9, 10, 13, 14, 15, 16, 17,
    18, 19, 22, 23, 20, 21, 24, 25, 26, 27, 28, 30, 29, 31, 32, 33, 34, 35, 36, 37, 40, 41, 38,
    39, 42, 43, 44, 45, 46, 48, 47, 49, 50, 51, 52, 53, 55, 54, 56, 57, 58, 59, 60, 62, 61, 63,
    64, 65, 66, 132, 133, 134, 135, 138, 139, 136, 137, 140, 141, 142, 143, 144, 146, 145, 147,
    148, 149, 150, 151, 153, 152, 154, 155, 156, 157, 158, 160, 159, 161, 162, 163, 164, 165,
    166, 168, 167, 169, 170, 171, 172, 173, 175, 174, 176, 177, 178, 179, 180, 181, 183, 182,
    184, 185, 186, 187, 188, 189, 191, 190, 192, 193, 194, 195, 196, 67, 68, 69, 70, 73, 74, 71,
    72, 75, 76, 77, 78, 79, 81, 80, 82, 83, 84, 85, 86, 88, 87, 89, 90, 91, 92, 93, 95, 94, 96,
    97, 98, 99, 100, 101, 103, 102, 104, 105, 106, 107, 108, 110, 109, 111, 112, 113, 114, 115,
    116, 118, 117, 119, 120, 121, 122, 123, 124, 126, 125, 127, 128, 129, 130, 131, 197, 198,
    200, 199, 201, 203, 202, 204, 205, 207, 206, 208, 209, 211, 210, 212, 213, 215, 214, 216,
    217, 219, 218, 220, 221, 223, 222, 224, 225, 226, 228, 227, 229, 230, 232, 231, 233, 234,
    236, 235, 237, 238, 240, 239, 241, 242, 243, 245, 244, 246, 247, 249, 248, 250, 251, 252,
    254, 253, 255, 256, 258, 257, 259, 260, 261, 262, 264, 263]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11, 12, 13, 14, 15, 36, 37,
    34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 45, 47, 48, 49, 50, 51, 18, 19, 16, 17, 20, 21, 22,
    23, 24, 25, 26, 28, 27, 29, 30, 31, 32, 33, 53, 52, 54, 55, 56, 58, 57, 60, 59, 61, 62, 63,
    64, 66, 65, 69, 70, 67, 68, 71, 72, 73, 74, 75, 76, 77, 79, 78, 80, 81, 82, 83, 84, 101,
    100, 102, 103, 104, 105, 106, 108, 107, 109, 110, 111, 112, 113, 114, 86, 85, 87, 88, 89,
    90, 91, 93, 92, 94, 95, 96, 97, 98, 99, 116, 115, 117, 118, 119, 121, 120, 122, 124, 123,
    125, 126, 127, 128, 130, 129, 131, 134, 135, 132, 133, 136, 137, 138, 139, 140, 141, 142,
    144, 143, 145, 146, 147, 148, 149, 166, 165, 167, 168, 169, 170, 171, 173, 172, 174, 175,
    176, 177, 178, 179, 151, 150, 152, 153, 154, 155, 156, 158, 157, 159, 160, 161, 162, 163,
    164, 181, 180, 182, 183, 184, 186, 185, 187, 189, 188, 190, 191, 192, 193, 195, 194, 196,
    198, 197, 199, 200, 201, 202, 203, 205, 204, 206, 207, 208, 209, 210, 211, 230, 229, 231,
    232, 233, 234, 235, 236, 238, 237, 239, 240, 241, 242, 243, 244, 245, 213, 212, 214, 215,
    216, 217, 218, 219, 221, 220, 222, 223, 224, 225, 226, 227, 228, 247, 246, 248, 249, 250,
    252, 251, 253, 254, 256, 255, 257, 258, 259, 260, 262, 261, 263, 264]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block316
end

/- EN.Certificate.ReplayFlagActions.Block316.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block316


end EN.Certificate.ReplayFlagActions.Block316
end
