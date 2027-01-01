/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block350.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
350. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block350.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block350


open EN.Certificate.ReplayGluingRows.Block350

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 5, 6, 4, 2, 3, 1, 9, 7, 8, 31, 32, 41, 42, 43, 44, 39, 40,
    45, 35, 36, 37, 38, 33, 34, 50, 51, 46, 47, 48, 49, 10, 11, 21, 22, 23, 24, 19, 20, 14, 15,
    16, 17, 12, 13, 18, 29, 30, 25, 26, 27, 28, 52, 58, 59, 57, 60, 54, 55, 53, 56, 63, 61, 62,
    122, 123, 132, 133, 134, 135, 130, 131, 126, 127, 128, 129, 124, 125, 140, 141, 136, 137,
    142, 138, 139, 155, 160, 161, 159, 162, 157, 158, 156, 165, 163, 166, 164, 143, 149, 150,
    148, 145, 146, 144, 147, 153, 151, 154, 152, 167, 173, 174, 172, 175, 169, 170, 168, 171,
    178, 176, 179, 177, 232, 233, 242, 243, 244, 245, 240, 241, 236, 237, 238, 239, 234, 235,
    250, 251, 246, 247, 248, 249, 252, 265, 270, 271, 269, 272, 267, 268, 266, 275, 273, 274,
    276, 253, 259, 260, 258, 255, 256, 254, 257, 263, 261, 262, 264, 277, 283, 284, 282, 285,
    279, 280, 278, 281, 288, 286, 287, 289, 342, 347, 348, 346, 344, 345, 343, 351, 349, 352,
    350, 353, 367, 372, 373, 371, 374, 369, 370, 368, 377, 375, 378, 376, 379, 354, 360, 361,
    359, 356, 357, 355, 358, 364, 362, 365, 363, 366, 380, 386, 387, 385, 388, 382, 383, 381,
    384, 391, 389, 392, 390, 393, 64, 65, 74, 75, 76, 77, 72, 73, 68, 69, 70, 71, 66, 67, 83,
    84, 78, 79, 80, 81, 82, 97, 102, 103, 101, 104, 99, 100, 98, 108, 105, 106, 107, 85, 91, 92,
    90, 87, 88, 86, 89, 96, 93, 94, 95, 109, 115, 116, 114, 117, 111, 112, 110, 113, 121, 118,
    119, 120, 180, 185, 186, 184, 182, 183, 181, 190, 187, 191, 188, 189, 205, 210, 211, 209,
    212, 207, 208, 206, 216, 213, 217, 214, 215, 192, 198, 199, 197, 194, 195, 193, 196, 203,
    200, 204, 201, 202, 218, 224, 225, 223, 226, 220, 221, 219, 222, 230, 227, 231, 228, 229,
    290, 295, 296, 294, 292, 293, 291, 300, 297, 298, 301, 299, 315, 320, 321, 319, 322, 317,
    318, 316, 326, 323, 324, 327, 325, 302, 308, 309, 307, 304, 305, 303, 306, 313, 310, 311,
    314, 312, 328, 334, 335, 333, 336, 330, 331, 329, 332, 340, 337, 338, 341, 339, 394, 399,
    400, 398, 396, 397, 395, 404, 401, 405, 402, 406, 403, 421, 426, 427, 425, 428, 423, 424,
    422, 432, 429, 433, 430, 434, 431, 407, 413, 414, 412, 409, 410, 408, 411, 418, 415, 419,
    416, 420, 417, 435, 441, 442, 440, 443, 437, 438, 436, 439, 447, 444, 448, 445, 449, 446]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part6 (i : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part7 (i : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part8 (i : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part9 (i : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part10 (i : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (10 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (10 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part11 (i : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (11 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (11 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part12 (i : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (12 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (12 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part13 (i : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (13 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (13 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part14 (i : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (14 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (14 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part15 (i : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (15 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (15 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part16 (i : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (16 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (16 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part17 (i : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (17 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (17 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part18 (i : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (18 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (18 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part19 (i : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (19 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (19 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part20 (i : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (20 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (20 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part21 (i : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (21 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (21 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part22 (i : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (22 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (22 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part23 (i : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (23 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (23 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part24 (i : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (24 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (24 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part25 (i : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (25 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (25 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part26 (i : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (26 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (26 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part27 (i : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (27 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (27 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action0Part28 (i : Fin (indexSliceWidth 450 (28 : Fin ((450 + 15) / 16)))) :
    action0Check ((indexFromSlice (28 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (28 : Fin ((450 + 15) / 16))),
      action0Check ((indexFromSlice (28 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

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
    · exact action0Part22
    · exact action0Part23
    · exact action0Part24
    · exact action0Part25
    · exact action0Part26
    · exact action0Part27
    · exact action0Part28

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 12, 13, 10, 11, 14, 15, 16, 17,
    18, 19, 20, 25, 26, 27, 28, 21, 22, 23, 24, 29, 30, 66, 67, 64, 65, 68, 69, 70, 71, 72, 73,
    78, 79, 80, 81, 82, 74, 75, 76, 77, 83, 84, 86, 85, 87, 88, 89, 90, 93, 94, 95, 91, 92, 96,
    33, 34, 31, 32, 35, 36, 37, 38, 39, 40, 46, 47, 48, 49, 41, 42, 43, 44, 45, 50, 51, 53, 52,
    54, 55, 56, 57, 61, 62, 58, 59, 60, 63, 98, 97, 99, 100, 101, 105, 106, 107, 102, 103, 104,
    108, 110, 109, 111, 112, 113, 114, 118, 119, 120, 115, 116, 117, 121, 124, 125, 122, 123,
    126, 127, 128, 129, 130, 131, 136, 137, 138, 139, 132, 133, 134, 135, 140, 141, 142, 144,
    143, 145, 146, 147, 148, 151, 152, 149, 150, 153, 154, 181, 180, 182, 183, 184, 187, 188,
    189, 185, 186, 190, 191, 193, 192, 194, 195, 196, 197, 200, 201, 202, 198, 199, 203, 204,
    156, 155, 157, 158, 159, 163, 164, 160, 161, 162, 165, 166, 168, 167, 169, 170, 171, 172,
    176, 177, 173, 174, 175, 178, 179, 206, 205, 207, 208, 209, 213, 214, 215, 210, 211, 212,
    216, 217, 219, 218, 220, 221, 222, 223, 227, 228, 229, 224, 225, 226, 230, 231, 234, 235,
    232, 233, 236, 237, 238, 239, 240, 241, 246, 247, 248, 249, 242, 243, 244, 245, 250, 251,
    252, 254, 253, 255, 256, 257, 258, 261, 262, 259, 260, 263, 264, 291, 290, 292, 293, 294,
    297, 298, 299, 295, 296, 300, 301, 303, 302, 304, 305, 306, 307, 310, 311, 312, 308, 309,
    313, 314, 266, 265, 267, 268, 269, 273, 274, 270, 271, 272, 275, 276, 278, 277, 279, 280,
    281, 282, 286, 287, 283, 284, 285, 288, 289, 316, 315, 317, 318, 319, 323, 324, 325, 320,
    321, 322, 326, 327, 329, 328, 330, 331, 332, 333, 337, 338, 339, 334, 335, 336, 340, 341,
    343, 342, 344, 345, 346, 349, 350, 347, 348, 351, 352, 353, 355, 354, 356, 357, 358, 359,
    362, 363, 360, 361, 364, 365, 366, 395, 394, 396, 397, 398, 401, 402, 403, 399, 400, 404,
    405, 406, 408, 407, 409, 410, 411, 412, 415, 416, 417, 413, 414, 418, 419, 420, 368, 367,
    369, 370, 371, 375, 376, 372, 373, 374, 377, 378, 379, 381, 380, 382, 383, 384, 385, 389,
    390, 386, 387, 388, 391, 392, 393, 422, 421, 423, 424, 425, 429, 430, 431, 426, 427, 428,
    432, 433, 434, 436, 435, 437, 438, 439, 440, 444, 445, 446, 441, 442, 443, 447, 448, 449]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part4 (i : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part5 (i : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part6 (i : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part7 (i : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part8 (i : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part9 (i : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part10 (i : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (10 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (10 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part11 (i : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (11 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (11 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part12 (i : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (12 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (12 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part13 (i : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (13 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (13 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part14 (i : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (14 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (14 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part15 (i : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (15 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (15 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part16 (i : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (16 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (16 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part17 (i : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (17 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (17 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part18 (i : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (18 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (18 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part19 (i : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (19 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (19 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part20 (i : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (20 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (20 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part21 (i : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (21 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (21 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part22 (i : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (22 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (22 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part23 (i : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (23 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (23 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part24 (i : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (24 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (24 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part25 (i : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (25 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (25 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part26 (i : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (26 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (26 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part27 (i : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (27 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (27 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

theorem action1Part28 (i : Fin (indexSliceWidth 450 (28 : Fin ((450 + 15) / 16)))) :
    action1Check ((indexFromSlice (28 : Fin ((450 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 450 (28 : Fin ((450 + 15) / 16))),
      action1Check ((indexFromSlice (28 : Fin ((450 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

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
    · exact action1Part22
    · exact action1Part23
    · exact action1Part24
    · exact action1Part25
    · exact action1Part26
    · exact action1Part27
    · exact action1Part28

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block350
end

/- EN.Certificate.ReplayFlagActions.Block350.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block350


end EN.Certificate.ReplayFlagActions.Block350
end
