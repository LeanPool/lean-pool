/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block340.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
340. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block340.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 2, 0, 5, 3, 4, 8, 9, 10, 11, 6, 7, 12, 17, 18, 13, 14, 15,
    16, 42, 43, 44, 45, 40, 41, 50, 51, 46, 47, 52, 48, 49, 54, 55, 53, 56, 59, 57, 60, 58, 80,
    81, 82, 83, 78, 79, 88, 89, 84, 85, 86, 87, 90, 92, 93, 91, 94, 97, 95, 96, 98, 117, 118,
    116, 121, 119, 122, 120, 123, 125, 126, 124, 127, 130, 128, 131, 129, 132, 21, 22, 23, 24,
    19, 20, 30, 31, 25, 26, 27, 28, 29, 33, 34, 32, 35, 39, 36, 37, 38, 62, 63, 61, 67, 64, 68,
    65, 66, 70, 71, 69, 72, 76, 73, 77, 74, 75, 100, 101, 99, 105, 102, 103, 106, 104, 108, 109,
    107, 110, 114, 111, 112, 115, 113, 134, 135, 133, 139, 136, 140, 137, 141, 138, 143, 144,
    142, 145, 149, 146, 150, 147, 151, 148, 153, 154, 152, 157, 155, 156]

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
def action1Images : Array ℕ := #[0, 2, 1, 4, 3, 5, 6, 7, 10, 11, 8, 9, 12, 15, 16, 13, 14, 17,
    18, 19, 20, 23, 24, 21, 22, 27, 28, 25, 26, 29, 30, 31, 32, 34, 33, 35, 37, 36, 38, 39, 78,
    79, 82, 83, 80, 81, 86, 87, 84, 85, 88, 89, 90, 91, 93, 92, 94, 96, 95, 97, 98, 99, 101,
    100, 103, 102, 104, 105, 106, 107, 109, 108, 110, 112, 111, 113, 114, 115, 40, 41, 44, 45,
    42, 43, 48, 49, 46, 47, 50, 51, 52, 53, 55, 54, 56, 58, 57, 59, 60, 61, 63, 62, 65, 64, 66,
    67, 68, 69, 71, 70, 72, 74, 73, 75, 76, 77, 116, 118, 117, 120, 119, 121, 123, 122, 124,
    126, 125, 127, 129, 128, 130, 132, 131, 133, 135, 134, 137, 136, 138, 139, 141, 140, 142,
    144, 143, 145, 147, 146, 148, 149, 151, 150, 152, 154, 153, 156, 155, 157]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block340
end

/- ENReplay.Batches.FlagBlock340Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part0 (i : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part1 (i : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part2 (i : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part3 (i : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part4 (i : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part5 (i : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part6 (i : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part7 (i : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part8 (i : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action0Part9 (i : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16)))) :
    action0Check ((indexFromSlice (9 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16))),
      action0Check ((indexFromSlice (9 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part0 (i : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (0 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part1 (i : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (1 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part2 (i : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (2 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part3 (i : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (3 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part4 (i : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (4 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part5 (i : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (5 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part6 (i : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (6 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part7 (i : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (7 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part8 (i : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (8 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end

section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

theorem action1Part9 (i : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16)))) :
    action1Check ((indexFromSlice (9 : Fin ((158 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 158 (9 : Fin ((158 + 15) / 16))),
      action1Check ((indexFromSlice (9 : Fin ((158 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block340
end
end
end

/- EN.Certificate.ReplayFlagActions.Block340.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block340.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block340


open EN.Certificate.ReplayGluingRows.Block340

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

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block340
end

/- EN.Certificate.ReplayFlagActions.Block340.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block340



open EN.Certificate.ReplayGluingRows.Block340 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (0,
    9), (0, 12), (0, 13), (0, 14), (0, 17), (0, 18), (0, 19), (0, 20), (0, 21), (0, 22), (0,
    25), (0, 26), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 35), (0, 36), (0, 38), (0,
    39), (0, 40), (0, 41), (0, 42), (0, 43)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0,
    50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0,
    60), (0, 61), (0, 62), (0, 63), (0, 64), (0, 65), (0, 66), (0, 67), (0, 68), (0, 69), (0,
    70), (0, 71), (0, 72), (0, 73), (0, 74), (0, 75)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(0, 76), (0, 77), (0, 116), (0, 117), (0, 119), (0, 121),
    (0, 122), (0, 124), (0, 125), (0, 127), (0, 128), (0, 130), (0, 131), (0, 133), (0, 134),
    (0, 136), (0, 138), (0, 139), (0, 140), (0, 142), (0, 143), (0, 145), (0, 146), (0, 148),
    (0, 149), (0, 150), (0, 152), (0, 153), (0, 155), (0, 157), (3, 3), (3, 4)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(3, 6), (3, 7), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14),
    (3, 15), (3, 16), (3, 19), (3, 20), (3, 21), (3, 22), (3, 23), (3, 24), (3, 25), (3, 26),
    (3, 27), (3, 28), (3, 29), (3, 30), (3, 31), (3, 32), (3, 33), (3, 34), (3, 35), (3, 36),
    (3, 37), (3, 38), (3, 39), (3, 61), (3, 63)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(3, 64), (3, 65), (3, 66), (3, 69), (3, 71), (3, 72), (3,
    73), (3, 74), (3, 75), (3, 78), (3, 79), (3, 82), (3, 83), (3, 84), (3, 85), (3, 86), (3,
    87), (3, 90), (3, 91), (3, 93), (3, 94), (3, 95), (3, 96), (3, 98), (3, 99), (3, 100), (3,
    101), (3, 102), (3, 103), (3, 104), (3, 105), (3, 106)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(3, 107), (3, 108), (3, 109), (3, 110), (3, 111), (3, 112),
    (3, 113), (3, 114), (3, 115), (3, 133), (3, 135), (3, 136), (3, 137), (3, 138), (3, 141),
    (3, 142), (3, 144), (3, 145), (3, 146), (3, 147), (3, 148), (3, 151), (3, 152), (3, 154),
    (3, 155), (3, 156), (6, 6), (6, 7), (6, 8), (6, 9), (6, 12), (6, 13)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(6, 14), (6, 17), (6, 18), (6, 19), (6, 20), (6, 21), (6,
    22), (6, 25), (6, 26), (6, 29), (6, 30), (6, 31), (6, 32), (6, 33), (6, 35), (6, 36), (6,
    38), (6, 39), (6, 40), (6, 41), (6, 42), (6, 43), (6, 44), (6, 45), (6, 46), (6, 47), (6,
    48), (6, 49), (6, 50), (6, 51), (6, 52), (6, 53)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(6, 54), (6, 55), (6, 56), (6, 57), (6, 58), (6, 59), (6,
    60), (6, 61), (6, 62), (6, 63), (6, 64), (6, 65), (6, 66), (6, 67), (6, 68), (6, 69), (6,
    70), (6, 71), (6, 72), (6, 73), (6, 74), (6, 75), (6, 76), (6, 77), (6, 116), (6, 117), (6,
    119), (6, 121), (6, 122), (6, 124), (6, 125), (6, 127)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(6, 128), (6, 130), (6, 131), (6, 133), (6, 134), (6, 136),
    (6, 138), (6, 139), (6, 140), (6, 142), (6, 143), (6, 145), (6, 146), (6, 148), (6, 149),
    (6, 150), (6, 152), (6, 153), (6, 155), (6, 157), (7, 7), (7, 9), (7, 12), (7, 13), (7, 14),
    (7, 17), (7, 18), (7, 19), (7, 20), (7, 21), (7, 22), (7, 25)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(7, 26), (7, 29), (7, 30), (7, 31), (7, 32), (7, 33), (7,
    35), (7, 36), (7, 38), (7, 39), (7, 40), (7, 41), (7, 42), (7, 43), (7, 44), (7, 45), (7,
    46), (7, 47), (7, 48), (7, 49), (7, 50), (7, 51), (7, 52), (7, 53), (7, 54), (7, 55), (7,
    56), (7, 57), (7, 58), (7, 59), (7, 60), (7, 61)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67), (7,
    68), (7, 69), (7, 70), (7, 71), (7, 72), (7, 73), (7, 74), (7, 75), (7, 76), (7, 77), (7,
    116), (7, 117), (7, 119), (7, 121), (7, 122), (7, 124), (7, 125), (7, 127), (7, 128), (7,
    130), (7, 131), (7, 133), (7, 134), (7, 136), (7, 138), (7, 139)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(7, 140), (7, 142), (7, 143), (7, 145), (7, 146), (7, 148),
    (7, 149), (7, 150), (7, 152), (7, 153), (7, 155), (7, 157), (12, 12), (12, 13), (12, 14),
    (12, 19), (12, 20), (12, 21), (12, 22), (12, 25), (12, 26), (12, 29), (12, 30), (12, 31),
    (12, 32), (12, 33), (12, 35), (12, 36), (12, 38), (12, 39), (12, 61), (12, 63)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(12, 64), (12, 65), (12, 66), (12, 69), (12, 71), (12, 72),
    (12, 73), (12, 74), (12, 75), (12, 133), (12, 136), (12, 138), (12, 142), (12, 145), (12,
    146), (12, 148), (12, 152), (12, 155), (13, 13), (13, 14), (13, 15), (13, 16), (13, 19),
    (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13, 27), (13, 28)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(13, 29), (13, 30), (13, 31), (13, 32), (13, 33), (13, 34),
    (13, 35), (13, 36), (13, 37), (13, 38), (13, 39), (13, 61), (13, 63), (13, 64), (13, 65),
    (13, 66), (13, 69), (13, 71), (13, 72), (13, 73), (13, 74), (13, 75), (13, 78), (13, 79),
    (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87), (13, 90), (13, 91)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(13, 93), (13, 94), (13, 95), (13, 96), (13, 98), (13, 99),
    (13, 100), (13, 101), (13, 102), (13, 103), (13, 104), (13, 105), (13, 106), (13, 107), (13,
    108), (13, 109), (13, 110), (13, 111), (13, 112), (13, 113), (13, 114), (13, 115), (13,
    133), (13, 135), (13, 136), (13, 137), (13, 138), (13, 141), (13, 142), (13, 144), (13,
    145), (13, 146)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(13, 147), (13, 148), (13, 151), (13, 152), (13, 154), (13,
    155), (13, 156), (14, 14), (14, 16), (14, 19), (14, 20), (14, 21), (14, 22), (14, 23), (14,
    24), (14, 25), (14, 26), (14, 27), (14, 28), (14, 29), (14, 30), (14, 31), (14, 32), (14,
    33), (14, 34), (14, 35), (14, 36), (14, 37), (14, 38), (14, 39), (14, 61), (14, 63)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(14, 64), (14, 65), (14, 66), (14, 69), (14, 71), (14, 72),
    (14, 73), (14, 74), (14, 75), (14, 78), (14, 79), (14, 82), (14, 83), (14, 84), (14, 85),
    (14, 86), (14, 87), (14, 90), (14, 91), (14, 93), (14, 94), (14, 95), (14, 96), (14, 98),
    (14, 99), (14, 100), (14, 101), (14, 102), (14, 103), (14, 104), (14, 105), (14, 106)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(14, 107), (14, 108), (14, 109), (14, 110), (14, 111), (14,
    112), (14, 113), (14, 114), (14, 115), (14, 133), (14, 135), (14, 136), (14, 137), (14,
    138), (14, 141), (14, 142), (14, 144), (14, 145), (14, 146), (14, 147), (14, 148), (14,
    151), (14, 152), (14, 154), (14, 155), (14, 156), (19, 19), (19, 20), (19, 21), (19, 22),
    (19, 25), (19, 26)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(19, 29), (19, 30), (19, 31), (19, 32), (19, 33), (19, 35),
    (19, 36), (19, 38), (19, 39), (19, 40), (19, 41), (19, 42), (19, 43), (19, 44), (19, 45),
    (19, 46), (19, 47), (19, 48), (19, 49), (19, 50), (19, 51), (19, 52), (19, 53), (19, 54),
    (19, 55), (19, 56), (19, 57), (19, 58), (19, 59), (19, 60), (19, 61), (19, 62)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(19, 63), (19, 64), (19, 65), (19, 66), (19, 67), (19, 68),
    (19, 69), (19, 70), (19, 71), (19, 72), (19, 73), (19, 74), (19, 75), (19, 76), (19, 77),
    (19, 116), (19, 117), (19, 119), (19, 121), (19, 122), (19, 124), (19, 125), (19, 127), (19,
    128), (19, 130), (19, 131), (19, 133), (19, 134), (19, 136), (19, 138), (19, 139), (19, 140)
    ]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(19, 142), (19, 143), (19, 145), (19, 146), (19, 148), (19,
    149), (19, 150), (19, 152), (19, 153), (19, 155), (19, 157), (20, 20), (20, 21), (20, 22),
    (20, 25), (20, 26), (20, 29), (20, 30), (20, 31), (20, 32), (20, 33), (20, 35), (20, 36),
    (20, 38), (20, 39), (20, 40), (20, 41), (20, 43), (20, 44), (20, 45), (20, 46), (20, 47)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(20, 48), (20, 49), (20, 50), (20, 51), (20, 52), (20, 53),
    (20, 54), (20, 55), (20, 56), (20, 57), (20, 58), (20, 59), (20, 60), (20, 61), (20, 62),
    (20, 63), (20, 64), (20, 65), (20, 66), (20, 67), (20, 68), (20, 69), (20, 70), (20, 71),
    (20, 72), (20, 73), (20, 74), (20, 75), (20, 76), (20, 77), (20, 116), (20, 117)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(20, 119), (20, 121), (20, 122), (20, 124), (20, 125), (20,
    127), (20, 128), (20, 130), (20, 131), (20, 133), (20, 134), (20, 136), (20, 138), (20,
    139), (20, 140), (20, 142), (20, 143), (20, 145), (20, 146), (20, 148), (20, 149), (20,
    150), (20, 152), (20, 153), (20, 155), (20, 157), (21, 21), (21, 22), (21, 23), (21, 24),
    (21, 25), (21, 26)]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(21, 27), (21, 28), (21, 29), (21, 30), (21, 31), (21, 32),
    (21, 33), (21, 34), (21, 35), (21, 36), (21, 37), (21, 38), (21, 39), (21, 40), (21, 41),
    (21, 44), (21, 45), (21, 46), (21, 47), (21, 48), (21, 49), (21, 50), (21, 51), (21, 52),
    (21, 53), (21, 54), (21, 55), (21, 56), (21, 57), (21, 58), (21, 59), (21, 60)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(21, 61), (21, 62), (21, 63), (21, 64), (21, 65), (21, 66),
    (21, 67), (21, 68), (21, 69), (21, 70), (21, 71), (21, 72), (21, 73), (21, 74), (21, 75),
    (21, 76), (21, 77), (21, 79), (21, 80), (21, 81), (21, 84), (21, 85), (21, 86), (21, 87),
    (21, 88), (21, 89), (21, 90), (21, 91), (21, 92), (21, 93), (21, 94), (21, 95)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(21, 96), (21, 97), (21, 98), (21, 99), (21, 100), (21,
    101), (21, 102), (21, 103), (21, 104), (21, 105), (21, 106), (21, 107), (21, 108), (21,
    109), (21, 110), (21, 111), (21, 112), (21, 113), (21, 114), (21, 115), (21, 116), (21,
    117), (21, 118), (21, 119), (21, 120), (21, 121), (21, 122), (21, 123), (21, 124), (21,
    125), (21, 126), (21, 127)]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(21, 128), (21, 129), (21, 130), (21, 131), (21, 132), (21,
    133), (21, 134), (21, 135), (21, 136), (21, 137), (21, 138), (21, 139), (21, 140), (21,
    141), (21, 142), (21, 143), (21, 144), (21, 145), (21, 146), (21, 147), (21, 148), (21,
    149), (21, 150), (21, 151), (21, 152), (21, 153), (21, 154), (21, 155), (21, 156), (21,
    157), (22, 22), (22, 24)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(22, 25), (22, 26), (22, 27), (22, 28), (22, 29), (22, 30),
    (22, 31), (22, 32), (22, 33), (22, 34), (22, 35), (22, 36), (22, 37), (22, 38), (22, 39),
    (22, 41), (22, 45), (22, 46), (22, 47), (22, 48), (22, 49), (22, 50), (22, 51), (22, 52),
    (22, 53), (22, 54), (22, 55), (22, 56), (22, 57), (22, 58), (22, 59), (22, 60)]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(22, 61), (22, 62), (22, 63), (22, 64), (22, 65), (22, 66),
    (22, 67), (22, 68), (22, 69), (22, 70), (22, 71), (22, 72), (22, 73), (22, 74), (22, 75),
    (22, 76), (22, 77), (22, 81), (22, 84), (22, 85), (22, 86), (22, 87), (22, 88), (22, 89),
    (22, 90), (22, 91), (22, 92), (22, 93), (22, 94), (22, 95), (22, 96), (22, 97)]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(22, 98), (22, 99), (22, 100), (22, 101), (22, 102), (22,
    103), (22, 104), (22, 105), (22, 106), (22, 107), (22, 108), (22, 109), (22, 110), (22,
    111), (22, 112), (22, 113), (22, 114), (22, 115), (22, 116), (22, 117), (22, 118), (22,
    119), (22, 120), (22, 121), (22, 122), (22, 123), (22, 124), (22, 125), (22, 126), (22,
    127), (22, 128), (22, 129)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(22, 130), (22, 131), (22, 132), (22, 133), (22, 134), (22,
    135), (22, 136), (22, 137), (22, 138), (22, 139), (22, 140), (22, 141), (22, 142), (22,
    143), (22, 144), (22, 145), (22, 146), (22, 147), (22, 148), (22, 149), (22, 150), (22,
    151), (22, 152), (22, 153), (22, 154), (22, 155), (22, 156), (22, 157), (25, 25), (25, 26),
    (25, 27), (25, 28)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(25, 29), (25, 30), (25, 31), (25, 32), (25, 33), (25, 34),
    (25, 35), (25, 36), (25, 37), (25, 38), (25, 39), (25, 46), (25, 47), (25, 48), (25, 49),
    (25, 50), (25, 51), (25, 52), (25, 53), (25, 54), (25, 55), (25, 56), (25, 57), (25, 58),
    (25, 59), (25, 60), (25, 61), (25, 62), (25, 63), (25, 64), (25, 65), (25, 66)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(25, 67), (25, 68), (25, 69), (25, 70), (25, 71), (25, 72),
    (25, 73), (25, 74), (25, 75), (25, 76), (25, 77), (25, 84), (25, 85), (25, 87), (25, 88),
    (25, 89), (25, 90), (25, 91), (25, 92), (25, 93), (25, 94), (25, 95), (25, 96), (25, 97),
    (25, 98), (25, 99), (25, 100), (25, 101), (25, 102), (25, 103), (25, 104), (25, 105)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(25, 106), (25, 107), (25, 108), (25, 109), (25, 110), (25,
    111), (25, 112), (25, 113), (25, 114), (25, 115), (25, 116), (25, 117), (25, 118), (25,
    119), (25, 120), (25, 121), (25, 122), (25, 123), (25, 124), (25, 125), (25, 126), (25,
    127), (25, 128), (25, 129), (25, 130), (25, 131), (25, 132), (25, 133), (25, 134), (25,
    135), (25, 136), (25, 137)]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(25, 138), (25, 139), (25, 140), (25, 141), (25, 142), (25,
    143), (25, 144), (25, 145), (25, 146), (25, 147), (25, 148), (25, 149), (25, 150), (25,
    151), (25, 152), (25, 153), (25, 154), (25, 155), (25, 156), (25, 157), (26, 26), (26, 28),
    (26, 29), (26, 30), (26, 31), (26, 32), (26, 33), (26, 34), (26, 35), (26, 36), (26, 37),
    (26, 38)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(26, 39), (26, 47), (26, 48), (26, 49), (26, 51), (26, 52),
    (26, 53), (26, 54), (26, 55), (26, 56), (26, 57), (26, 58), (26, 59), (26, 60), (26, 61),
    (26, 62), (26, 63), (26, 64), (26, 65), (26, 66), (26, 67), (26, 68), (26, 69), (26, 70),
    (26, 71), (26, 72), (26, 73), (26, 74), (26, 75), (26, 76), (26, 77), (26, 84)]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(26, 85), (26, 89), (26, 90), (26, 91), (26, 92), (26, 93),
    (26, 94), (26, 95), (26, 96), (26, 97), (26, 98), (26, 99), (26, 100), (26, 101), (26, 102),
    (26, 103), (26, 104), (26, 105), (26, 106), (26, 107), (26, 108), (26, 109), (26, 110), (26,
    111), (26, 112), (26, 113), (26, 114), (26, 115), (26, 116), (26, 117), (26, 118), (26, 119)
    ]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(26, 120), (26, 121), (26, 122), (26, 123), (26, 124), (26,
    125), (26, 126), (26, 127), (26, 128), (26, 129), (26, 130), (26, 131), (26, 132), (26,
    133), (26, 134), (26, 135), (26, 136), (26, 137), (26, 138), (26, 139), (26, 140), (26,
    141), (26, 142), (26, 143), (26, 144), (26, 145), (26, 146), (26, 147), (26, 148), (26,
    149), (26, 150), (26, 151)]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(26, 152), (26, 153), (26, 154), (26, 155), (26, 156), (26,
    157), (29, 29), (29, 30), (29, 31), (29, 32), (29, 33), (29, 35), (29, 36), (29, 38), (29,
    39), (29, 48), (29, 49), (29, 52), (29, 53), (29, 54), (29, 55), (29, 56), (29, 57), (29,
    58), (29, 59), (29, 60), (29, 61), (29, 62), (29, 63), (29, 64), (29, 65), (29, 66)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(29, 67), (29, 68), (29, 69), (29, 70), (29, 71), (29, 72),
    (29, 73), (29, 74), (29, 75), (29, 76), (29, 77), (29, 116), (29, 117), (29, 119), (29,
    121), (29, 122), (29, 124), (29, 125), (29, 127), (29, 128), (29, 130), (29, 131), (29,
    133), (29, 134), (29, 136), (29, 138), (29, 139), (29, 140), (29, 142), (29, 143), (29,
    145), (29, 146)]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(29, 148), (29, 149), (29, 150), (29, 152), (29, 153), (29,
    155), (29, 157), (30, 30), (30, 31), (30, 32), (30, 33), (30, 35), (30, 36), (30, 38), (30,
    39), (30, 48), (30, 49), (30, 53), (30, 54), (30, 55), (30, 56), (30, 57), (30, 58), (30,
    59), (30, 60), (30, 61), (30, 62), (30, 63), (30, 64), (30, 65), (30, 66), (30, 67)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(30, 68), (30, 69), (30, 70), (30, 71), (30, 72), (30, 73),
    (30, 74), (30, 75), (30, 76), (30, 77), (30, 116), (30, 117), (30, 119), (30, 121), (30,
    122), (30, 124), (30, 125), (30, 127), (30, 128), (30, 130), (30, 131), (30, 133), (30,
    134), (30, 136), (30, 138), (30, 139), (30, 140), (30, 142), (30, 143), (30, 145), (30,
    146), (30, 148)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(30, 149), (30, 150), (30, 152), (30, 153), (30, 155), (30,
    157), (31, 31), (31, 32), (31, 33), (31, 35), (31, 36), (31, 38), (31, 39), (31, 49), (31,
    53), (31, 54), (31, 55), (31, 56), (31, 57), (31, 58), (31, 59), (31, 60), (31, 61), (31,
    62), (31, 63), (31, 64), (31, 65), (31, 66), (31, 67), (31, 68), (31, 69), (31, 70)]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(31, 71), (31, 72), (31, 73), (31, 74), (31, 75), (31, 76),
    (31, 77), (31, 116), (31, 117), (31, 119), (31, 121), (31, 122), (31, 124), (31, 125), (31,
    127), (31, 128), (31, 130), (31, 131), (31, 133), (31, 134), (31, 136), (31, 138), (31,
    139), (31, 140), (31, 142), (31, 143), (31, 145), (31, 146), (31, 148), (31, 149), (31,
    150), (31, 152)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(31, 153), (31, 155), (31, 157), (32, 32), (32, 33), (32,
    35), (32, 36), (32, 38), (32, 39), (32, 53), (32, 54), (32, 55), (32, 56), (32, 57), (32,
    58), (32, 59), (32, 60), (32, 61), (32, 62), (32, 63), (32, 64), (32, 65), (32, 66), (32,
    67), (32, 68), (32, 69), (32, 70), (32, 71), (32, 72), (32, 73), (32, 74), (32, 75)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(32, 76), (32, 77), (32, 116), (32, 117), (32, 119), (32,
    121), (32, 122), (32, 124), (32, 125), (32, 127), (32, 128), (32, 130), (32, 131), (32,
    133), (32, 134), (32, 136), (32, 138), (32, 139), (32, 140), (32, 142), (32, 143), (32,
    145), (32, 146), (32, 148), (32, 149), (32, 150), (32, 152), (32, 153), (32, 155), (32,
    157), (33, 33), (33, 34)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(33, 35), (33, 36), (33, 37), (33, 38), (33, 39), (33, 53),
    (33, 55), (33, 56), (33, 57), (33, 58), (33, 59), (33, 60), (33, 61), (33, 62), (33, 63),
    (33, 64), (33, 65), (33, 66), (33, 67), (33, 68), (33, 69), (33, 70), (33, 71), (33, 72),
    (33, 73), (33, 74), (33, 75), (33, 76), (33, 77), (33, 92), (33, 94), (33, 95)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(33, 96), (33, 97), (33, 98), (33, 99), (33, 100), (33,
    101), (33, 102), (33, 103), (33, 104), (33, 105), (33, 106), (33, 107), (33, 108), (33,
    109), (33, 110), (33, 111), (33, 112), (33, 113), (33, 114), (33, 115), (33, 116), (33,
    117), (33, 118), (33, 119), (33, 120), (33, 121), (33, 122), (33, 123), (33, 124), (33,
    125), (33, 126), (33, 127)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(33, 128), (33, 129), (33, 130), (33, 131), (33, 132), (33,
    133), (33, 134), (33, 135), (33, 136), (33, 137), (33, 138), (33, 139), (33, 140), (33,
    141), (33, 142), (33, 143), (33, 144), (33, 145), (33, 146), (33, 147), (33, 148), (33,
    149), (33, 150), (33, 151), (33, 152), (33, 153), (33, 154), (33, 155), (33, 156), (33,
    157), (35, 35), (35, 36)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(35, 38), (35, 39), (35, 56), (35, 57), (35, 58), (35, 59),
    (35, 60), (35, 61), (35, 62), (35, 63), (35, 64), (35, 65), (35, 66), (35, 67), (35, 68),
    (35, 69), (35, 70), (35, 71), (35, 72), (35, 73), (35, 74), (35, 75), (35, 76), (35, 77),
    (35, 116), (35, 117), (35, 119), (35, 121), (35, 122), (35, 124), (35, 125), (35, 127)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(35, 128), (35, 130), (35, 131), (35, 133), (35, 134), (35,
    136), (35, 138), (35, 139), (35, 140), (35, 142), (35, 143), (35, 145), (35, 146), (35,
    148), (35, 149), (35, 150), (35, 152), (35, 153), (35, 155), (35, 157), (36, 36), (36, 37),
    (36, 38), (36, 39), (36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36, 62), (36, 63),
    (36, 64)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(36, 65), (36, 66), (36, 67), (36, 68), (36, 69), (36, 70),
    (36, 71), (36, 72), (36, 73), (36, 74), (36, 75), (36, 76), (36, 77), (36, 95), (36, 97),
    (36, 98), (36, 99), (36, 100), (36, 101), (36, 102), (36, 103), (36, 104), (36, 105), (36,
    106), (36, 107), (36, 108), (36, 109), (36, 110), (36, 111), (36, 112), (36, 113), (36, 114)
    ]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(36, 115), (36, 116), (36, 117), (36, 118), (36, 119), (36,
    120), (36, 121), (36, 122), (36, 123), (36, 124), (36, 125), (36, 126), (36, 127), (36,
    128), (36, 129), (36, 130), (36, 131), (36, 132), (36, 133), (36, 134), (36, 135), (36,
    136), (36, 137), (36, 138), (36, 139), (36, 140), (36, 141), (36, 142), (36, 143), (36,
    144), (36, 145), (36, 146)]

/-- The flag-pair coordinate page beginning at representative 1696. -/
def points1696 : Array (ℕ × ℕ) := #[(36, 147), (36, 148), (36, 149), (36, 150), (36, 151), (36,
    152), (36, 153), (36, 154), (36, 155), (36, 156), (36, 157), (38, 38), (38, 39), (38, 58),
    (38, 60), (38, 61), (38, 62), (38, 63), (38, 64), (38, 65), (38, 66), (38, 67), (38, 68),
    (38, 69), (38, 70), (38, 71), (38, 72), (38, 73), (38, 74), (38, 75), (38, 76), (38, 77)]

/-- The flag-pair coordinate page beginning at representative 1728. -/
def points1728 : Array (ℕ × ℕ) := #[(38, 116), (38, 117), (38, 119), (38, 121), (38, 122), (38,
    124), (38, 125), (38, 127), (38, 128), (38, 130), (38, 131), (38, 133), (38, 134), (38,
    136), (38, 138), (38, 139), (38, 140), (38, 142), (38, 143), (38, 145), (38, 146), (38,
    148), (38, 149), (38, 150), (38, 152), (38, 153), (38, 155), (38, 157), (39, 39), (39, 58),
    (39, 61), (39, 62)]

/-- The flag-pair coordinate page beginning at representative 1760. -/
def points1760 : Array (ℕ × ℕ) := #[(39, 63), (39, 64), (39, 65), (39, 66), (39, 67), (39, 68),
    (39, 69), (39, 70), (39, 71), (39, 72), (39, 73), (39, 74), (39, 75), (39, 76), (39, 77),
    (39, 116), (39, 117), (39, 119), (39, 121), (39, 122), (39, 124), (39, 125), (39, 127), (39,
    128), (39, 130), (39, 131), (39, 133), (39, 134), (39, 136), (39, 138), (39, 139), (39, 140)
    ]

/-- The flag-pair coordinate page beginning at representative 1792. -/
def points1792 : Array (ℕ × ℕ) := #[(39, 142), (39, 143), (39, 145), (39, 146), (39, 148), (39,
    149), (39, 150), (39, 152), (39, 153), (39, 155), (39, 157), (61, 61), (61, 62), (61, 63),
    (61, 64), (61, 65), (61, 66), (61, 67), (61, 68), (61, 69), (61, 70), (61, 71), (61, 72),
    (61, 73), (61, 74), (61, 75), (61, 76), (61, 77), (61, 99), (61, 100), (61, 101), (61, 102)]

/-- The flag-pair coordinate page beginning at representative 1824. -/
def points1824 : Array (ℕ × ℕ) := #[(61, 103), (61, 104), (61, 105), (61, 106), (61, 107), (61,
    108), (61, 109), (61, 110), (61, 111), (61, 112), (61, 113), (61, 114), (61, 115), (61,
    116), (61, 118), (61, 119), (61, 120), (61, 121), (61, 122), (61, 123), (61, 124), (61,
    125), (61, 126), (61, 127), (61, 128), (61, 129), (61, 130), (61, 131), (61, 132), (61,
    133), (61, 134), (61, 135)]

/-- The flag-pair coordinate page beginning at representative 1856. -/
def points1856 : Array (ℕ × ℕ) := #[(61, 136), (61, 137), (61, 138), (61, 139), (61, 140), (61,
    141), (61, 142), (61, 143), (61, 144), (61, 145), (61, 146), (61, 147), (61, 148), (61,
    149), (61, 150), (61, 151), (61, 152), (61, 153), (61, 154), (61, 155), (61, 156), (61,
    157), (63, 63), (63, 64), (63, 65), (63, 66), (63, 69), (63, 71), (63, 72), (63, 73), (63,
    74), (63, 75)]

/-- The flag-pair coordinate page beginning at representative 1888. -/
def points1888 : Array (ℕ × ℕ) := #[(63, 100), (63, 102), (63, 103), (63, 104), (63, 105), (63,
    106), (63, 107), (63, 108), (63, 109), (63, 110), (63, 111), (63, 112), (63, 113), (63,
    114), (63, 115), (63, 133), (63, 135), (63, 136), (63, 137), (63, 138), (63, 141), (63,
    142), (63, 144), (63, 145), (63, 146), (63, 147), (63, 148), (63, 151), (63, 152), (63,
    154), (63, 155), (63, 156)]

/-- The flag-pair coordinate page beginning at representative 1920. -/
def points1920 : Array (ℕ × ℕ) := #[(64, 64), (64, 65), (64, 66), (64, 69), (64, 71), (64, 72),
    (64, 73), (64, 74), (64, 75), (64, 102), (64, 103), (64, 104), (64, 105), (64, 106), (64,
    107), (64, 108), (64, 109), (64, 110), (64, 111), (64, 112), (64, 113), (64, 114), (64,
    115), (64, 133), (64, 135), (64, 136), (64, 137), (64, 138), (64, 141), (64, 142), (64,
    144), (64, 145)]

/-- The flag-pair coordinate page beginning at representative 1952. -/
def points1952 : Array (ℕ × ℕ) := #[(64, 146), (64, 147), (64, 148), (64, 151), (64, 152), (64,
    154), (64, 155), (64, 156), (65, 65), (65, 66), (65, 67), (65, 68), (65, 69), (65, 70), (65,
    71), (65, 72), (65, 73), (65, 74), (65, 75), (65, 76), (65, 77), (65, 102), (65, 104), (65,
    105), (65, 106), (65, 107), (65, 108), (65, 109), (65, 110), (65, 111), (65, 112), (65, 113)
    ]

/-- The flag-pair coordinate page beginning at representative 1984. -/
def points1984 : Array (ℕ × ℕ) := #[(65, 114), (65, 115), (65, 120), (65, 122), (65, 123), (65,
    124), (65, 125), (65, 126), (65, 127), (65, 128), (65, 129), (65, 130), (65, 131), (65,
    132), (65, 133), (65, 134), (65, 135), (65, 136), (65, 137), (65, 138), (65, 139), (65,
    140), (65, 141), (65, 142), (65, 143), (65, 144), (65, 145), (65, 146), (65, 147), (65,
    148), (65, 149), (65, 150)]

/-- The flag-pair coordinate page beginning at representative 2016. -/
def points2016 : Array (ℕ × ℕ) := #[(65, 151), (65, 152), (65, 153), (65, 154), (65, 155), (65,
    156), (65, 157), (66, 66), (66, 68), (66, 69), (66, 70), (66, 71), (66, 72), (66, 73), (66,
    74), (66, 75), (66, 76), (66, 77), (66, 104), (66, 106), (66, 107), (66, 108), (66, 109),
    (66, 110), (66, 111), (66, 112), (66, 113), (66, 114), (66, 115), (66, 123), (66, 124), (66,
    125)]

/-- The flag-pair coordinate page beginning at representative 2048. -/
def points2048 : Array (ℕ × ℕ) := #[(66, 126), (66, 127), (66, 128), (66, 129), (66, 130), (66,
    131), (66, 132), (66, 133), (66, 134), (66, 135), (66, 136), (66, 137), (66, 138), (66,
    139), (66, 140), (66, 141), (66, 142), (66, 143), (66, 144), (66, 145), (66, 146), (66,
    147), (66, 148), (66, 149), (66, 150), (66, 151), (66, 152), (66, 153), (66, 154), (66,
    155), (66, 156), (66, 157)]

/-- The flag-pair coordinate page beginning at representative 2080. -/
def points2080 : Array (ℕ × ℕ) := #[(69, 69), (69, 70), (69, 71), (69, 72), (69, 73), (69, 74),
    (69, 75), (69, 76), (69, 77), (69, 107), (69, 108), (69, 109), (69, 110), (69, 111), (69,
    112), (69, 113), (69, 114), (69, 115), (69, 124), (69, 126), (69, 127), (69, 128), (69,
    129), (69, 130), (69, 131), (69, 132), (69, 133), (69, 134), (69, 135), (69, 136), (69,
    137), (69, 138)]

/-- The flag-pair coordinate page beginning at representative 2112. -/
def points2112 : Array (ℕ × ℕ) := #[(69, 139), (69, 140), (69, 141), (69, 142), (69, 143), (69,
    144), (69, 145), (69, 146), (69, 147), (69, 148), (69, 149), (69, 150), (69, 151), (69,
    152), (69, 153), (69, 154), (69, 155), (69, 156), (69, 157), (71, 71), (71, 72), (71, 73),
    (71, 74), (71, 75), (71, 108), (71, 110), (71, 111), (71, 112), (71, 113), (71, 114), (71,
    115), (71, 133)]

/-- The flag-pair coordinate page beginning at representative 2144. -/
def points2144 : Array (ℕ × ℕ) := #[(71, 135), (71, 136), (71, 137), (71, 138), (71, 141), (71,
    142), (71, 144), (71, 145), (71, 146), (71, 147), (71, 148), (71, 151), (71, 152), (71,
    154), (71, 155), (71, 156), (72, 72), (72, 73), (72, 74), (72, 75), (72, 110), (72, 111),
    (72, 112), (72, 113), (72, 114), (72, 115), (72, 133), (72, 135), (72, 136), (72, 137), (72,
    138), (72, 141)]

/-- The flag-pair coordinate page beginning at representative 2176. -/
def points2176 : Array (ℕ × ℕ) := #[(72, 142), (72, 144), (72, 145), (72, 146), (72, 147), (72,
    148), (72, 151), (72, 152), (72, 154), (72, 155), (72, 156), (73, 73), (73, 74), (73, 75),
    (73, 111), (73, 112), (73, 113), (73, 114), (73, 115), (73, 133), (73, 135), (73, 136), (73,
    137), (73, 138), (73, 141), (73, 142), (73, 144), (73, 145), (73, 146), (73, 147), (73,
    148), (73, 151)]

/-- The flag-pair coordinate page beginning at representative 2208. -/
def points2208 : Array (ℕ × ℕ) := #[(73, 152), (73, 154), (73, 155), (73, 156), (74, 74), (74,
    75), (74, 76), (74, 77), (74, 111), (74, 113), (74, 114), (74, 115), (74, 129), (74, 131),
    (74, 132), (74, 133), (74, 134), (74, 135), (74, 136), (74, 137), (74, 138), (74, 139), (74,
    140), (74, 141), (74, 142), (74, 143), (74, 144), (74, 145), (74, 146), (74, 147), (74,
    148), (74, 149)]

/-- The flag-pair coordinate page beginning at representative 2240. -/
def points2240 : Array (ℕ × ℕ) := #[(74, 150), (74, 151), (74, 152), (74, 153), (74, 154), (74,
    155), (74, 156), (74, 157), (75, 75), (75, 77), (75, 113), (75, 115), (75, 132), (75, 133),
    (75, 134), (75, 135), (75, 136), (75, 137), (75, 138), (75, 139), (75, 140), (75, 141), (75,
    142), (75, 143), (75, 144), (75, 145), (75, 146), (75, 147), (75, 148), (75, 149), (75,
    150), (75, 151)]

/-- The flag-pair coordinate page beginning at representative 2272. -/
def points2272 : Array (ℕ × ℕ) := #[(75, 152), (75, 153), (75, 154), (75, 155), (75, 156), (75,
    157), (133, 133), (133, 134), (133, 136), (133, 138), (133, 139), (133, 140), (133, 142),
    (133, 143), (133, 145), (133, 146), (133, 148), (133, 149), (133, 150), (133, 152), (133,
    153), (133, 155), (133, 157), (136, 136), (136, 137), (136, 138), (136, 141), (136, 142),
    (136, 144), (136, 145), (136, 146), (136, 147)]

/-- The flag-pair coordinate page beginning at representative 2304. -/
def points2304 : Array (ℕ × ℕ) := #[(136, 148), (136, 151), (136, 152), (136, 154), (136, 155),
    (136, 156), (138, 138), (138, 140), (138, 142), (138, 143), (138, 145), (138, 146), (138,
    148), (138, 149), (138, 150), (138, 152), (138, 153), (138, 155), (138, 157), (142, 142),
    (142, 143), (142, 145), (142, 146), (142, 148), (142, 149), (142, 150), (142, 152), (142,
    153), (142, 155), (142, 157), (145, 145), (145, 146)]

/-- The flag-pair coordinate page beginning at representative 2336. -/
def points2336 : Array (ℕ × ℕ) := #[(145, 148), (145, 152), (145, 155), (146, 146), (146, 147),
    (146, 148), (146, 151), (146, 152), (146, 154), (146, 155), (146, 156), (148, 148), (148,
    150), (148, 152), (148, 153), (148, 155), (148, 157), (152, 152), (152, 153), (152, 155),
    (152, 157), (155, 155), (155, 156)]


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
    points2144, points2176, points2208, points2240, points2272, points2304, points2336]

end EN.Certificate.ReplayFlagActions.Block340
end
end
