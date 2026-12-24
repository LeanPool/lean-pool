/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block110.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
110. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block110.ActionData -/
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 2, 1, 4, 3, 5, 6, 9, 10, 7, 8, 11, 14, 15, 12, 13, 16, 17,
    20, 21, 18, 19, 24, 25, 22, 23, 26, 27, 29, 28, 30, 32, 31, 33, 67, 68, 71, 72, 69, 70, 75,
    76, 73, 74, 77, 78, 80, 79, 81, 83, 82, 84, 85, 87, 86, 89, 88, 90, 91, 92, 94, 93, 95, 97,
    96, 98, 99, 34, 35, 38, 39, 36, 37, 42, 43, 40, 41, 44, 45, 47, 46, 48, 50, 49, 51, 52, 54,
    53, 56, 55, 57, 58, 59, 61, 60, 62, 64, 63, 65, 66, 100, 102, 101, 104, 103, 106, 105, 107,
    109, 108, 110, 112, 111, 114, 113, 115, 117, 116, 119, 118, 120, 122, 121, 123, 125, 124,
    126, 128, 127, 129, 131, 130]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 3, 4, 1, 2, 16, 17, 22, 23, 24, 25, 26, 18, 19, 20, 21, 5,
    6, 12, 13, 14, 15, 7, 8, 9, 10, 11, 27, 31, 32, 33, 28, 29, 30, 34, 35, 40, 41, 42, 43, 36,
    37, 38, 39, 44, 52, 55, 56, 57, 53, 54, 58, 45, 49, 50, 46, 47, 48, 51, 59, 63, 64, 65, 60,
    61, 62, 66, 67, 68, 73, 74, 75, 76, 69, 70, 71, 72, 77, 85, 88, 89, 90, 86, 87, 91, 78, 82,
    83, 79, 80, 81, 84, 92, 96, 97, 98, 93, 94, 95, 99, 100, 103, 104, 101, 102, 105, 106, 115,
    118, 119, 120, 116, 117, 121, 122, 107, 111, 112, 108, 109, 110, 113, 114, 123, 127, 128,
    129, 124, 125, 126, 130, 131]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

end EN.Certificate.ReplayFlagActions.Block110
end

/- ENReplay.Batches.FlagBlock110Action0Part.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part0 (i : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (0 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (0 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part1 (i : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (1 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (1 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part2 (i : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (2 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (2 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part3 (i : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (3 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (3 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part4 (i : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (4 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (4 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part5 (i : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (5 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (5 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part6 (i : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (6 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (6 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part7 (i : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (7 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (7 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action0Part8 (i : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16)))) :
    action0Check ((indexFromSlice (8 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16))),
      action0Check ((indexFromSlice (8 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part0 (i : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (0 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (0 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (0 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part1 (i : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (1 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (1 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (1 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part2 (i : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (2 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (2 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (2 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part3 (i : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (3 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (3 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (3 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part4 (i : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (4 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (4 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (4 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part5 (i : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (5 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (5 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (5 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part6 (i : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (6 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (6 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (6 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part7 (i : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (7 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (7 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (7 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end

section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

theorem action1Part8 (i : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16)))) :
    action1Check ((indexFromSlice (8 : Fin ((132 + 15) / 16)) i).cast flagsSize.symm) := by
  have h : ∀ j : Fin (indexSliceWidth 132 (8 : Fin ((132 + 15) / 16))),
      action1Check ((indexFromSlice (8 : Fin ((132 + 15) / 16)) j).cast flagsSize.symm) := by
    decide +kernel
  exact h i

end EN.Certificate.ReplayFlagActions.Block110
end
end
end

/- EN.Certificate.ReplayFlagActions.Block110.RouteNumerics -/
section
/- EN.Certificate.ReplayFlagActions.Block110.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block110


open EN.Certificate.ReplayGluingRows.Block110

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

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block110
end

/- EN.Certificate.ReplayFlagActions.Block110.RouteNumerics -/
section
namespace EN.Certificate.ReplayFlagActions.Block110



open EN.Certificate.ReplayGluingRows.Block110 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

/-- The flag-pair coordinate page beginning at representative 0000. -/
def points0000 : Array (ℕ × ℕ) := #[(0, 0), (0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (0, 11), (0,
    12), (0, 13), (0, 27), (0, 28), (0, 30), (0, 34), (0, 35), (0, 36), (0, 37), (0, 38), (0,
    39), (0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0, 50), (0, 51), (0, 59), (0,
    60), (0, 61), (0, 62), (0, 66), (0, 100)]

/-- The flag-pair coordinate page beginning at representative 0032. -/
def points0032 : Array (ℕ × ℕ) := #[(0, 101), (0, 105), (0, 107), (0, 108), (0, 110), (0, 111),
    (0, 113), (0, 123), (0, 124), (0, 126), (0, 130), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1,
    16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21)]

/-- The flag-pair coordinate page beginning at representative 0064. -/
def points0064 : Array (ℕ × ℕ) := #[(1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1,
    28), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1,
    38), (1, 39), (1, 40), (1, 41), (1, 42), (1, 43), (1, 44), (1, 45), (1, 46), (1, 47), (1,
    48), (1, 49), (1, 50), (1, 51), (1, 52), (1, 53)]

/-- The flag-pair coordinate page beginning at representative 0096. -/
def points0096 : Array (ℕ × ℕ) := #[(1, 54), (1, 55), (1, 56), (1, 57), (1, 58), (1, 59), (1,
    60), (1, 61), (1, 62), (1, 63), (1, 64), (1, 65), (1, 66), (1, 67), (1, 68), (1, 69), (1,
    70), (1, 71), (1, 72), (1, 73), (1, 74), (1, 75), (1, 76), (1, 77), (1, 78), (1, 79), (1,
    80), (1, 81), (1, 82), (1, 83), (1, 84), (1, 85)]

/-- The flag-pair coordinate page beginning at representative 0128. -/
def points0128 : Array (ℕ × ℕ) := #[(1, 86), (1, 87), (1, 88), (1, 89), (1, 90), (1, 91), (1,
    92), (1, 93), (1, 94), (1, 95), (1, 96), (1, 97), (1, 98), (1, 99), (1, 100), (1, 101), (1,
    102), (1, 103), (1, 104), (1, 105), (1, 106), (1, 107), (1, 108), (1, 109), (1, 110), (1,
    111), (1, 112), (1, 113), (1, 114), (1, 115), (1, 116), (1, 117)]

/-- The flag-pair coordinate page beginning at representative 0160. -/
def points0160 : Array (ℕ × ℕ) := #[(1, 118), (1, 119), (1, 120), (1, 121), (1, 122), (1, 123),
    (1, 124), (1, 125), (1, 126), (1, 127), (1, 128), (1, 129), (1, 130), (1, 131), (5, 5), (5,
    6), (5, 7), (5, 8), (5, 11), (5, 12), (5, 13), (5, 16), (5, 17), (5, 18), (5, 19), (5, 22),
    (5, 23), (5, 26), (5, 27), (5, 28), (5, 30), (5, 31)]

/-- The flag-pair coordinate page beginning at representative 0192. -/
def points0192 : Array (ℕ × ℕ) := #[(5, 33), (5, 34), (5, 35), (5, 36), (5, 37), (5, 38), (5,
    39), (5, 40), (5, 41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 46), (5, 47), (5, 48), (5,
    49), (5, 50), (5, 51), (5, 52), (5, 53), (5, 54), (5, 55), (5, 56), (5, 57), (5, 58), (5,
    59), (5, 60), (5, 61), (5, 62), (5, 63), (5, 64)]

/-- The flag-pair coordinate page beginning at representative 0224. -/
def points0224 : Array (ℕ × ℕ) := #[(5, 65), (5, 66), (5, 100), (5, 101), (5, 103), (5, 105),
    (5, 107), (5, 108), (5, 110), (5, 111), (5, 113), (5, 115), (5, 116), (5, 118), (5, 120),
    (5, 121), (5, 123), (5, 124), (5, 126), (5, 127), (5, 129), (5, 130), (6, 6), (6, 7), (6,
    8), (6, 11), (6, 12), (6, 13), (6, 17), (6, 18), (6, 19), (6, 22)]

/-- The flag-pair coordinate page beginning at representative 0256. -/
def points0256 : Array (ℕ × ℕ) := #[(6, 23), (6, 26), (6, 27), (6, 28), (6, 30), (6, 31), (6,
    33), (6, 34), (6, 35), (6, 36), (6, 37), (6, 38), (6, 39), (6, 40), (6, 41), (6, 42), (6,
    43), (6, 44), (6, 45), (6, 46), (6, 47), (6, 48), (6, 49), (6, 50), (6, 51), (6, 52), (6,
    53), (6, 54), (6, 55), (6, 56), (6, 57), (6, 58)]

/-- The flag-pair coordinate page beginning at representative 0288. -/
def points0288 : Array (ℕ × ℕ) := #[(6, 59), (6, 60), (6, 61), (6, 62), (6, 63), (6, 64), (6,
    65), (6, 66), (6, 100), (6, 101), (6, 103), (6, 105), (6, 107), (6, 108), (6, 110), (6,
    111), (6, 113), (6, 115), (6, 116), (6, 118), (6, 120), (6, 121), (6, 123), (6, 124), (6,
    126), (6, 127), (6, 129), (6, 130), (7, 7), (7, 8), (7, 9), (7, 10)]

/-- The flag-pair coordinate page beginning at representative 0320. -/
def points0320 : Array (ℕ × ℕ) := #[(7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 18), (7,
    19), (7, 20), (7, 21), (7, 22), (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (7, 28), (7,
    29), (7, 30), (7, 31), (7, 32), (7, 33), (7, 34), (7, 35), (7, 36), (7, 37), (7, 38), (7,
    39), (7, 40), (7, 41), (7, 42), (7, 43), (7, 44)]

/-- The flag-pair coordinate page beginning at representative 0352. -/
def points0352 : Array (ℕ × ℕ) := #[(7, 45), (7, 46), (7, 47), (7, 48), (7, 49), (7, 50), (7,
    51), (7, 52), (7, 53), (7, 54), (7, 55), (7, 56), (7, 57), (7, 58), (7, 59), (7, 60), (7,
    61), (7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67), (7, 68), (7, 69), (7, 70), (7,
    71), (7, 72), (7, 73), (7, 74), (7, 75), (7, 76)]

/-- The flag-pair coordinate page beginning at representative 0384. -/
def points0384 : Array (ℕ × ℕ) := #[(7, 77), (7, 78), (7, 79), (7, 80), (7, 81), (7, 82), (7,
    83), (7, 84), (7, 85), (7, 86), (7, 87), (7, 88), (7, 89), (7, 90), (7, 91), (7, 92), (7,
    93), (7, 94), (7, 95), (7, 96), (7, 97), (7, 98), (7, 99), (7, 100), (7, 101), (7, 102), (7,
    103), (7, 104), (7, 105), (7, 106), (7, 107), (7, 108)]

/-- The flag-pair coordinate page beginning at representative 0416. -/
def points0416 : Array (ℕ × ℕ) := #[(7, 109), (7, 110), (7, 111), (7, 112), (7, 113), (7, 114),
    (7, 115), (7, 116), (7, 117), (7, 118), (7, 119), (7, 120), (7, 121), (7, 122), (7, 123),
    (7, 124), (7, 125), (7, 126), (7, 127), (7, 128), (7, 129), (7, 130), (7, 131), (8, 8), (8,
    10), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15), (8, 18), (8, 19)]

/-- The flag-pair coordinate page beginning at representative 0448. -/
def points0448 : Array (ℕ × ℕ) := #[(8, 20), (8, 21), (8, 23), (8, 25), (8, 26), (8, 27), (8,
    28), (8, 29), (8, 30), (8, 31), (8, 32), (8, 33), (8, 34), (8, 35), (8, 36), (8, 37), (8,
    38), (8, 39), (8, 40), (8, 41), (8, 42), (8, 43), (8, 44), (8, 45), (8, 46), (8, 47), (8,
    48), (8, 49), (8, 50), (8, 51), (8, 52), (8, 53)]

/-- The flag-pair coordinate page beginning at representative 0480. -/
def points0480 : Array (ℕ × ℕ) := #[(8, 54), (8, 55), (8, 56), (8, 57), (8, 58), (8, 59), (8,
    60), (8, 61), (8, 62), (8, 63), (8, 64), (8, 65), (8, 66), (8, 67), (8, 68), (8, 69), (8,
    70), (8, 71), (8, 72), (8, 73), (8, 74), (8, 75), (8, 76), (8, 77), (8, 78), (8, 79), (8,
    80), (8, 81), (8, 82), (8, 83), (8, 84), (8, 85)]

/-- The flag-pair coordinate page beginning at representative 0512. -/
def points0512 : Array (ℕ × ℕ) := #[(8, 86), (8, 87), (8, 88), (8, 89), (8, 90), (8, 91), (8,
    92), (8, 93), (8, 94), (8, 95), (8, 96), (8, 97), (8, 98), (8, 99), (8, 100), (8, 101), (8,
    102), (8, 103), (8, 104), (8, 105), (8, 106), (8, 107), (8, 108), (8, 109), (8, 110), (8,
    111), (8, 112), (8, 113), (8, 114), (8, 115), (8, 116), (8, 117)]

/-- The flag-pair coordinate page beginning at representative 0544. -/
def points0544 : Array (ℕ × ℕ) := #[(8, 118), (8, 119), (8, 120), (8, 121), (8, 122), (8, 123),
    (8, 124), (8, 125), (8, 126), (8, 127), (8, 128), (8, 129), (8, 130), (8, 131), (11, 11),
    (11, 12), (11, 13), (11, 18), (11, 19), (11, 26), (11, 27), (11, 28), (11, 30), (11, 31),
    (11, 33), (11, 34), (11, 35), (11, 36), (11, 37), (11, 38), (11, 39), (11, 40)]

/-- The flag-pair coordinate page beginning at representative 0576. -/
def points0576 : Array (ℕ × ℕ) := #[(11, 41), (11, 42), (11, 43), (11, 44), (11, 45), (11, 46),
    (11, 47), (11, 48), (11, 49), (11, 50), (11, 51), (11, 52), (11, 53), (11, 54), (11, 55),
    (11, 56), (11, 57), (11, 58), (11, 59), (11, 60), (11, 61), (11, 62), (11, 63), (11, 64),
    (11, 65), (11, 66), (11, 100), (11, 101), (11, 103), (11, 105), (11, 107), (11, 108)]

/-- The flag-pair coordinate page beginning at representative 0608. -/
def points0608 : Array (ℕ × ℕ) := #[(11, 110), (11, 111), (11, 113), (11, 115), (11, 116), (11,
    118), (11, 120), (11, 121), (11, 123), (11, 124), (11, 126), (11, 127), (11, 129), (11,
    130), (12, 12), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (12, 21), (12,
    27), (12, 28), (12, 29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12,
    36)]

/-- The flag-pair coordinate page beginning at representative 0640. -/
def points0640 : Array (ℕ × ℕ) := #[(12, 37), (12, 38), (12, 39), (12, 40), (12, 41), (12, 42),
    (12, 43), (12, 44), (12, 45), (12, 46), (12, 47), (12, 48), (12, 49), (12, 50), (12, 51),
    (12, 52), (12, 53), (12, 54), (12, 55), (12, 56), (12, 57), (12, 58), (12, 59), (12, 60),
    (12, 61), (12, 62), (12, 63), (12, 64), (12, 65), (12, 66), (12, 67), (12, 68)]

/-- The flag-pair coordinate page beginning at representative 0672. -/
def points0672 : Array (ℕ × ℕ) := #[(12, 69), (12, 70), (12, 71), (12, 72), (12, 73), (12, 74),
    (12, 75), (12, 76), (12, 77), (12, 78), (12, 79), (12, 80), (12, 81), (12, 82), (12, 83),
    (12, 84), (12, 85), (12, 86), (12, 87), (12, 88), (12, 89), (12, 90), (12, 91), (12, 92),
    (12, 93), (12, 94), (12, 95), (12, 96), (12, 97), (12, 98), (12, 99), (12, 100)]

/-- The flag-pair coordinate page beginning at representative 0704. -/
def points0704 : Array (ℕ × ℕ) := #[(12, 101), (12, 102), (12, 103), (12, 104), (12, 105), (12,
    106), (12, 107), (12, 108), (12, 109), (12, 110), (12, 111), (12, 112), (12, 113), (12,
    114), (12, 115), (12, 116), (12, 117), (12, 118), (12, 119), (12, 120), (12, 121), (12,
    122), (12, 123), (12, 124), (12, 125), (12, 126), (12, 127), (12, 128), (12, 129), (12,
    130), (12, 131), (13, 13)]

/-- The flag-pair coordinate page beginning at representative 0736. -/
def points0736 : Array (ℕ × ℕ) := #[(13, 15), (13, 19), (13, 21), (13, 27), (13, 28), (13, 29),
    (13, 30), (13, 31), (13, 32), (13, 33), (13, 34), (13, 35), (13, 36), (13, 37), (13, 38),
    (13, 39), (13, 40), (13, 41), (13, 42), (13, 43), (13, 44), (13, 45), (13, 46), (13, 47),
    (13, 48), (13, 49), (13, 50), (13, 51), (13, 52), (13, 53), (13, 54), (13, 55)]

/-- The flag-pair coordinate page beginning at representative 0768. -/
def points0768 : Array (ℕ × ℕ) := #[(13, 56), (13, 57), (13, 58), (13, 59), (13, 60), (13, 61),
    (13, 62), (13, 63), (13, 64), (13, 65), (13, 66), (13, 67), (13, 68), (13, 69), (13, 70),
    (13, 71), (13, 72), (13, 73), (13, 74), (13, 75), (13, 76), (13, 77), (13, 78), (13, 79),
    (13, 80), (13, 81), (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87)]

/-- The flag-pair coordinate page beginning at representative 0800. -/
def points0800 : Array (ℕ × ℕ) := #[(13, 88), (13, 89), (13, 90), (13, 91), (13, 92), (13, 93),
    (13, 94), (13, 95), (13, 96), (13, 97), (13, 98), (13, 99), (13, 100), (13, 101), (13, 102),
    (13, 103), (13, 104), (13, 105), (13, 106), (13, 107), (13, 108), (13, 109), (13, 110), (13,
    111), (13, 112), (13, 113), (13, 114), (13, 115), (13, 116), (13, 117), (13, 118), (13, 119)
    ]

/-- The flag-pair coordinate page beginning at representative 0832. -/
def points0832 : Array (ℕ × ℕ) := #[(13, 120), (13, 121), (13, 122), (13, 123), (13, 124), (13,
    125), (13, 126), (13, 127), (13, 128), (13, 129), (13, 130), (13, 131), (27, 27), (27, 28),
    (27, 30), (27, 34), (27, 35), (27, 36), (27, 37), (27, 38), (27, 39), (27, 44), (27, 45),
    (27, 46), (27, 47), (27, 48), (27, 49), (27, 50), (27, 51), (27, 59), (27, 60), (27, 61)]

/-- The flag-pair coordinate page beginning at representative 0864. -/
def points0864 : Array (ℕ × ℕ) := #[(27, 62), (27, 66), (27, 100), (27, 101), (27, 105), (27,
    107), (27, 108), (27, 110), (27, 111), (27, 113), (27, 123), (27, 124), (27, 126), (27,
    130), (28, 28), (28, 29), (28, 30), (28, 31), (28, 32), (28, 33), (28, 34), (28, 35), (28,
    36), (28, 37), (28, 38), (28, 39), (28, 40), (28, 41), (28, 42), (28, 43), (28, 44), (28,
    45)]

/-- The flag-pair coordinate page beginning at representative 0896. -/
def points0896 : Array (ℕ × ℕ) := #[(28, 46), (28, 47), (28, 48), (28, 49), (28, 50), (28, 51),
    (28, 52), (28, 53), (28, 54), (28, 55), (28, 56), (28, 57), (28, 58), (28, 59), (28, 60),
    (28, 61), (28, 62), (28, 63), (28, 64), (28, 65), (28, 66), (28, 67), (28, 68), (28, 69),
    (28, 70), (28, 71), (28, 72), (28, 73), (28, 74), (28, 75), (28, 76), (28, 77)]

/-- The flag-pair coordinate page beginning at representative 0928. -/
def points0928 : Array (ℕ × ℕ) := #[(28, 78), (28, 79), (28, 80), (28, 81), (28, 82), (28, 83),
    (28, 84), (28, 85), (28, 86), (28, 87), (28, 88), (28, 89), (28, 90), (28, 91), (28, 92),
    (28, 93), (28, 94), (28, 95), (28, 96), (28, 97), (28, 98), (28, 99), (28, 100), (28, 101),
    (28, 102), (28, 103), (28, 104), (28, 105), (28, 106), (28, 107), (28, 108), (28, 109)]

/-- The flag-pair coordinate page beginning at representative 0960. -/
def points0960 : Array (ℕ × ℕ) := #[(28, 110), (28, 111), (28, 112), (28, 113), (28, 114), (28,
    115), (28, 116), (28, 117), (28, 118), (28, 119), (28, 120), (28, 121), (28, 122), (28,
    123), (28, 124), (28, 125), (28, 126), (28, 127), (28, 128), (28, 129), (28, 130), (28,
    131), (30, 30), (30, 33), (30, 34), (30, 35), (30, 36), (30, 37), (30, 38), (30, 39), (30,
    40), (30, 41)]

/-- The flag-pair coordinate page beginning at representative 0992. -/
def points0992 : Array (ℕ × ℕ) := #[(30, 42), (30, 43), (30, 44), (30, 45), (30, 46), (30, 47),
    (30, 48), (30, 49), (30, 50), (30, 51), (30, 52), (30, 53), (30, 54), (30, 55), (30, 56),
    (30, 57), (30, 58), (30, 59), (30, 60), (30, 61), (30, 62), (30, 63), (30, 64), (30, 65),
    (30, 66), (30, 100), (30, 101), (30, 103), (30, 105), (30, 107), (30, 108), (30, 110)]

/-- The flag-pair coordinate page beginning at representative 1024. -/
def points1024 : Array (ℕ × ℕ) := #[(30, 111), (30, 113), (30, 115), (30, 116), (30, 118), (30,
    120), (30, 121), (30, 123), (30, 124), (30, 126), (30, 127), (30, 129), (30, 130), (34, 34),
    (34, 35), (34, 36), (34, 37), (34, 38), (34, 39), (34, 44), (34, 45), (34, 46), (34, 47),
    (34, 48), (34, 49), (34, 50), (34, 51), (34, 59), (34, 60), (34, 61), (34, 62), (34, 66)]

/-- The flag-pair coordinate page beginning at representative 1056. -/
def points1056 : Array (ℕ × ℕ) := #[(34, 67), (34, 68), (34, 69), (34, 70), (34, 71), (34, 72),
    (34, 77), (34, 78), (34, 79), (34, 80), (34, 81), (34, 82), (34, 83), (34, 84), (34, 92),
    (34, 93), (34, 94), (34, 95), (34, 99), (34, 100), (34, 101), (34, 102), (34, 105), (34,
    106), (34, 107), (34, 108), (34, 109), (34, 110), (34, 111), (34, 112), (34, 113), (34, 114)
    ]

/-- The flag-pair coordinate page beginning at representative 1088. -/
def points1088 : Array (ℕ × ℕ) := #[(34, 123), (34, 124), (34, 125), (34, 126), (34, 130), (34,
    131), (35, 35), (35, 36), (35, 37), (35, 38), (35, 39), (35, 44), (35, 45), (35, 46), (35,
    47), (35, 48), (35, 49), (35, 50), (35, 51), (35, 59), (35, 60), (35, 61), (35, 62), (35,
    66), (35, 68), (35, 69), (35, 70), (35, 71), (35, 72), (35, 77), (35, 78), (35, 79)]

/-- The flag-pair coordinate page beginning at representative 1120. -/
def points1120 : Array (ℕ × ℕ) := #[(35, 80), (35, 81), (35, 82), (35, 83), (35, 84), (35, 92),
    (35, 93), (35, 94), (35, 95), (35, 99), (35, 100), (35, 101), (35, 102), (35, 105), (35,
    106), (35, 107), (35, 108), (35, 109), (35, 110), (35, 111), (35, 112), (35, 113), (35,
    114), (35, 123), (35, 124), (35, 125), (35, 126), (35, 130), (35, 131), (36, 36), (36, 37),
    (36, 38)]

/-- The flag-pair coordinate page beginning at representative 1152. -/
def points1152 : Array (ℕ × ℕ) := #[(36, 39), (36, 40), (36, 41), (36, 42), (36, 43), (36, 44),
    (36, 45), (36, 46), (36, 47), (36, 48), (36, 49), (36, 50), (36, 51), (36, 52), (36, 53),
    (36, 54), (36, 55), (36, 56), (36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36, 62),
    (36, 63), (36, 64), (36, 65), (36, 66), (36, 69), (36, 70), (36, 71), (36, 72)]

/-- The flag-pair coordinate page beginning at representative 1184. -/
def points1184 : Array (ℕ × ℕ) := #[(36, 73), (36, 74), (36, 75), (36, 76), (36, 77), (36, 78),
    (36, 79), (36, 80), (36, 81), (36, 82), (36, 83), (36, 84), (36, 85), (36, 86), (36, 87),
    (36, 88), (36, 89), (36, 90), (36, 91), (36, 92), (36, 93), (36, 94), (36, 95), (36, 96),
    (36, 97), (36, 98), (36, 99), (36, 100), (36, 101), (36, 102), (36, 103), (36, 104)]

/-- The flag-pair coordinate page beginning at representative 1216. -/
def points1216 : Array (ℕ × ℕ) := #[(36, 105), (36, 106), (36, 107), (36, 108), (36, 109), (36,
    110), (36, 111), (36, 112), (36, 113), (36, 114), (36, 115), (36, 116), (36, 117), (36,
    118), (36, 119), (36, 120), (36, 121), (36, 122), (36, 123), (36, 124), (36, 125), (36,
    126), (36, 127), (36, 128), (36, 129), (36, 130), (36, 131), (37, 37), (37, 38), (37, 39),
    (37, 41), (37, 42)]

/-- The flag-pair coordinate page beginning at representative 1248. -/
def points1248 : Array (ℕ × ℕ) := #[(37, 43), (37, 44), (37, 45), (37, 46), (37, 47), (37, 48),
    (37, 49), (37, 50), (37, 51), (37, 52), (37, 53), (37, 54), (37, 55), (37, 56), (37, 57),
    (37, 58), (37, 59), (37, 60), (37, 61), (37, 62), (37, 63), (37, 64), (37, 65), (37, 66),
    (37, 69), (37, 70), (37, 72), (37, 73), (37, 74), (37, 76), (37, 77), (37, 78)]

/-- The flag-pair coordinate page beginning at representative 1280. -/
def points1280 : Array (ℕ × ℕ) := #[(37, 79), (37, 80), (37, 81), (37, 82), (37, 83), (37, 84),
    (37, 85), (37, 86), (37, 87), (37, 88), (37, 89), (37, 90), (37, 91), (37, 92), (37, 93),
    (37, 94), (37, 95), (37, 96), (37, 97), (37, 98), (37, 99), (37, 100), (37, 101), (37, 102),
    (37, 103), (37, 104), (37, 105), (37, 106), (37, 107), (37, 108), (37, 109), (37, 110)]

/-- The flag-pair coordinate page beginning at representative 1312. -/
def points1312 : Array (ℕ × ℕ) := #[(37, 111), (37, 112), (37, 113), (37, 114), (37, 115), (37,
    116), (37, 117), (37, 118), (37, 119), (37, 120), (37, 121), (37, 122), (37, 123), (37,
    124), (37, 125), (37, 126), (37, 127), (37, 128), (37, 129), (37, 130), (37, 131), (38, 38),
    (38, 39), (38, 42), (38, 43), (38, 44), (38, 45), (38, 46), (38, 47), (38, 48), (38, 49),
    (38, 50)]

/-- The flag-pair coordinate page beginning at representative 1344. -/
def points1344 : Array (ℕ × ℕ) := #[(38, 51), (38, 52), (38, 53), (38, 54), (38, 55), (38, 56),
    (38, 57), (38, 58), (38, 59), (38, 60), (38, 61), (38, 62), (38, 63), (38, 64), (38, 65),
    (38, 66), (38, 69), (38, 70), (38, 73), (38, 74), (38, 77), (38, 78), (38, 79), (38, 80),
    (38, 81), (38, 82), (38, 83), (38, 84), (38, 85), (38, 86), (38, 87), (38, 88)]

/-- The flag-pair coordinate page beginning at representative 1376. -/
def points1376 : Array (ℕ × ℕ) := #[(38, 89), (38, 90), (38, 91), (38, 92), (38, 93), (38, 94),
    (38, 95), (38, 96), (38, 97), (38, 98), (38, 99), (38, 100), (38, 101), (38, 102), (38,
    103), (38, 104), (38, 105), (38, 106), (38, 107), (38, 108), (38, 109), (38, 110), (38,
    111), (38, 112), (38, 113), (38, 114), (38, 115), (38, 116), (38, 117), (38, 118), (38,
    119), (38, 120)]

/-- The flag-pair coordinate page beginning at representative 1408. -/
def points1408 : Array (ℕ × ℕ) := #[(38, 121), (38, 122), (38, 123), (38, 124), (38, 125), (38,
    126), (38, 127), (38, 128), (38, 129), (38, 130), (38, 131), (39, 39), (39, 43), (39, 44),
    (39, 45), (39, 46), (39, 47), (39, 48), (39, 49), (39, 50), (39, 51), (39, 52), (39, 53),
    (39, 54), (39, 55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 61), (39, 62)]

/-- The flag-pair coordinate page beginning at representative 1440. -/
def points1440 : Array (ℕ × ℕ) := #[(39, 63), (39, 64), (39, 65), (39, 66), (39, 70), (39, 74),
    (39, 77), (39, 78), (39, 79), (39, 80), (39, 81), (39, 82), (39, 83), (39, 84), (39, 85),
    (39, 86), (39, 87), (39, 88), (39, 89), (39, 90), (39, 91), (39, 92), (39, 93), (39, 94),
    (39, 95), (39, 96), (39, 97), (39, 98), (39, 99), (39, 100), (39, 101), (39, 102)]

/-- The flag-pair coordinate page beginning at representative 1472. -/
def points1472 : Array (ℕ × ℕ) := #[(39, 103), (39, 104), (39, 105), (39, 106), (39, 107), (39,
    108), (39, 109), (39, 110), (39, 111), (39, 112), (39, 113), (39, 114), (39, 115), (39,
    116), (39, 117), (39, 118), (39, 119), (39, 120), (39, 121), (39, 122), (39, 123), (39,
    124), (39, 125), (39, 126), (39, 127), (39, 128), (39, 129), (39, 130), (39, 131), (44, 44),
    (44, 45), (44, 46)]

/-- The flag-pair coordinate page beginning at representative 1504. -/
def points1504 : Array (ℕ × ℕ) := #[(44, 47), (44, 48), (44, 49), (44, 50), (44, 51), (44, 59),
    (44, 60), (44, 61), (44, 62), (44, 66), (44, 77), (44, 78), (44, 79), (44, 80), (44, 81),
    (44, 82), (44, 83), (44, 84), (44, 92), (44, 93), (44, 94), (44, 95), (44, 99), (44, 100),
    (44, 101), (44, 102), (44, 105), (44, 106), (44, 107), (44, 108), (44, 109), (44, 110)]

/-- The flag-pair coordinate page beginning at representative 1536. -/
def points1536 : Array (ℕ × ℕ) := #[(44, 111), (44, 112), (44, 113), (44, 114), (44, 123), (44,
    124), (44, 125), (44, 126), (44, 130), (44, 131), (45, 45), (45, 46), (45, 47), (45, 48),
    (45, 49), (45, 50), (45, 51), (45, 52), (45, 53), (45, 54), (45, 55), (45, 56), (45, 57),
    (45, 58), (45, 59), (45, 60), (45, 61), (45, 62), (45, 63), (45, 64), (45, 65), (45, 66)]

/-- The flag-pair coordinate page beginning at representative 1568. -/
def points1568 : Array (ℕ × ℕ) := #[(45, 78), (45, 79), (45, 80), (45, 81), (45, 82), (45, 83),
    (45, 84), (45, 85), (45, 86), (45, 87), (45, 88), (45, 89), (45, 90), (45, 91), (45, 92),
    (45, 93), (45, 94), (45, 95), (45, 96), (45, 97), (45, 98), (45, 99), (45, 100), (45, 101),
    (45, 102), (45, 103), (45, 104), (45, 105), (45, 106), (45, 107), (45, 108), (45, 109)]

/-- The flag-pair coordinate page beginning at representative 1600. -/
def points1600 : Array (ℕ × ℕ) := #[(45, 110), (45, 111), (45, 112), (45, 113), (45, 114), (45,
    115), (45, 116), (45, 117), (45, 118), (45, 119), (45, 120), (45, 121), (45, 122), (45,
    123), (45, 124), (45, 125), (45, 126), (45, 127), (45, 128), (45, 129), (45, 130), (45,
    131), (46, 46), (46, 47), (46, 48), (46, 49), (46, 50), (46, 51), (46, 53), (46, 54), (46,
    55), (46, 56)]

/-- The flag-pair coordinate page beginning at representative 1632. -/
def points1632 : Array (ℕ × ℕ) := #[(46, 57), (46, 58), (46, 59), (46, 60), (46, 61), (46, 62),
    (46, 63), (46, 64), (46, 65), (46, 66), (46, 79), (46, 80), (46, 81), (46, 82), (46, 83),
    (46, 84), (46, 86), (46, 87), (46, 88), (46, 89), (46, 90), (46, 91), (46, 92), (46, 93),
    (46, 94), (46, 95), (46, 96), (46, 97), (46, 98), (46, 99), (46, 100), (46, 101)]

/-- The flag-pair coordinate page beginning at representative 1664. -/
def points1664 : Array (ℕ × ℕ) := #[(46, 102), (46, 103), (46, 104), (46, 105), (46, 106), (46,
    107), (46, 108), (46, 109), (46, 110), (46, 111), (46, 112), (46, 113), (46, 114), (46,
    115), (46, 116), (46, 117), (46, 118), (46, 119), (46, 120), (46, 121), (46, 122), (46,
    123), (46, 124), (46, 125), (46, 126), (46, 127), (46, 128), (46, 129), (46, 130), (46,
    131), (47, 47), (47, 48)]

/-- The flag-pair coordinate page beginning at representative 1696. -/
def points1696 : Array (ℕ × ℕ) := #[(47, 49), (47, 50), (47, 51), (47, 53), (47, 54), (47, 56),
    (47, 57), (47, 58), (47, 59), (47, 60), (47, 61), (47, 62), (47, 63), (47, 64), (47, 65),
    (47, 66), (47, 79), (47, 81), (47, 82), (47, 83), (47, 84), (47, 86), (47, 87), (47, 88),
    (47, 90), (47, 91), (47, 92), (47, 93), (47, 94), (47, 95), (47, 96), (47, 97)]

/-- The flag-pair coordinate page beginning at representative 1728. -/
def points1728 : Array (ℕ × ℕ) := #[(47, 98), (47, 99), (47, 100), (47, 101), (47, 102), (47,
    103), (47, 104), (47, 105), (47, 106), (47, 107), (47, 108), (47, 109), (47, 110), (47,
    111), (47, 112), (47, 113), (47, 114), (47, 115), (47, 116), (47, 117), (47, 118), (47,
    119), (47, 120), (47, 121), (47, 122), (47, 123), (47, 124), (47, 125), (47, 126), (47,
    127), (47, 128), (47, 129)]

/-- The flag-pair coordinate page beginning at representative 1760. -/
def points1760 : Array (ℕ × ℕ) := #[(47, 130), (47, 131), (48, 48), (48, 49), (48, 50), (48,
    51), (48, 53), (48, 54), (48, 57), (48, 58), (48, 59), (48, 60), (48, 61), (48, 62), (48,
    63), (48, 64), (48, 65), (48, 66), (48, 81), (48, 82), (48, 83), (48, 84), (48, 86), (48,
    87), (48, 90), (48, 91), (48, 92), (48, 93), (48, 94), (48, 95), (48, 96), (48, 97)]

/-- The flag-pair coordinate page beginning at representative 1792. -/
def points1792 : Array (ℕ × ℕ) := #[(48, 98), (48, 99), (48, 100), (48, 101), (48, 102), (48,
    103), (48, 104), (48, 105), (48, 106), (48, 107), (48, 108), (48, 109), (48, 110), (48,
    111), (48, 112), (48, 113), (48, 114), (48, 115), (48, 116), (48, 117), (48, 118), (48,
    119), (48, 120), (48, 121), (48, 122), (48, 123), (48, 124), (48, 125), (48, 126), (48,
    127), (48, 128), (48, 129)]

/-- The flag-pair coordinate page beginning at representative 1824. -/
def points1824 : Array (ℕ × ℕ) := #[(48, 130), (48, 131), (49, 49), (49, 50), (49, 51), (49,
    53), (49, 54), (49, 58), (49, 59), (49, 60), (49, 61), (49, 62), (49, 63), (49, 64), (49,
    65), (49, 66), (49, 82), (49, 83), (49, 84), (49, 86), (49, 87), (49, 91), (49, 92), (49,
    93), (49, 94), (49, 95), (49, 96), (49, 97), (49, 98), (49, 99), (49, 100), (49, 101)]

/-- The flag-pair coordinate page beginning at representative 1856. -/
def points1856 : Array (ℕ × ℕ) := #[(49, 102), (49, 103), (49, 104), (49, 105), (49, 106), (49,
    107), (49, 108), (49, 109), (49, 110), (49, 111), (49, 112), (49, 113), (49, 114), (49,
    115), (49, 116), (49, 117), (49, 118), (49, 119), (49, 120), (49, 121), (49, 122), (49,
    123), (49, 124), (49, 125), (49, 126), (49, 127), (49, 128), (49, 129), (49, 130), (49,
    131), (50, 50), (50, 51)]

/-- The flag-pair coordinate page beginning at representative 1888. -/
def points1888 : Array (ℕ × ℕ) := #[(50, 54), (50, 58), (50, 59), (50, 60), (50, 61), (50, 62),
    (50, 63), (50, 64), (50, 65), (50, 66), (50, 82), (50, 84), (50, 86), (50, 91), (50, 92),
    (50, 93), (50, 94), (50, 95), (50, 96), (50, 97), (50, 98), (50, 99), (50, 100), (50, 101),
    (50, 102), (50, 103), (50, 104), (50, 105), (50, 106), (50, 107), (50, 108), (50, 109)]

/-- The flag-pair coordinate page beginning at representative 1920. -/
def points1920 : Array (ℕ × ℕ) := #[(50, 110), (50, 111), (50, 112), (50, 113), (50, 114), (50,
    115), (50, 116), (50, 117), (50, 118), (50, 119), (50, 120), (50, 121), (50, 122), (50,
    123), (50, 124), (50, 125), (50, 126), (50, 127), (50, 128), (50, 129), (50, 130), (50,
    131), (51, 51), (51, 58), (51, 59), (51, 60), (51, 61), (51, 62), (51, 63), (51, 64), (51,
    65), (51, 66)]

/-- The flag-pair coordinate page beginning at representative 1952. -/
def points1952 : Array (ℕ × ℕ) := #[(51, 84), (51, 91), (51, 92), (51, 93), (51, 94), (51, 95),
    (51, 96), (51, 97), (51, 98), (51, 99), (51, 100), (51, 101), (51, 102), (51, 103), (51,
    104), (51, 105), (51, 106), (51, 107), (51, 108), (51, 109), (51, 110), (51, 111), (51,
    112), (51, 113), (51, 114), (51, 115), (51, 116), (51, 117), (51, 118), (51, 119), (51,
    120), (51, 121)]

/-- The flag-pair coordinate page beginning at representative 1984. -/
def points1984 : Array (ℕ × ℕ) := #[(51, 122), (51, 123), (51, 124), (51, 125), (51, 126), (51,
    127), (51, 128), (51, 129), (51, 130), (51, 131), (59, 59), (59, 60), (59, 61), (59, 62),
    (59, 66), (59, 92), (59, 93), (59, 94), (59, 95), (59, 99), (59, 100), (59, 101), (59, 102),
    (59, 105), (59, 106), (59, 107), (59, 108), (59, 109), (59, 110), (59, 111), (59, 112), (59,
    113)]

/-- The flag-pair coordinate page beginning at representative 2016. -/
def points2016 : Array (ℕ × ℕ) := #[(59, 114), (59, 123), (59, 124), (59, 125), (59, 126), (59,
    130), (59, 131), (60, 60), (60, 61), (60, 62), (60, 63), (60, 64), (60, 65), (60, 66), (60,
    93), (60, 94), (60, 95), (60, 96), (60, 97), (60, 98), (60, 99), (60, 100), (60, 101), (60,
    102), (60, 103), (60, 104), (60, 105), (60, 106), (60, 107), (60, 108), (60, 109), (60, 110)
    ]

/-- The flag-pair coordinate page beginning at representative 2048. -/
def points2048 : Array (ℕ × ℕ) := #[(60, 111), (60, 112), (60, 113), (60, 114), (60, 115), (60,
    116), (60, 117), (60, 118), (60, 119), (60, 120), (60, 121), (60, 122), (60, 123), (60,
    124), (60, 125), (60, 126), (60, 127), (60, 128), (60, 129), (60, 130), (60, 131), (61, 61),
    (61, 62), (61, 64), (61, 65), (61, 66), (61, 93), (61, 95), (61, 96), (61, 98), (61, 99),
    (61, 100)]

/-- The flag-pair coordinate page beginning at representative 2080. -/
def points2080 : Array (ℕ × ℕ) := #[(61, 101), (61, 102), (61, 103), (61, 104), (61, 105), (61,
    106), (61, 107), (61, 108), (61, 109), (61, 110), (61, 111), (61, 112), (61, 113), (61,
    114), (61, 115), (61, 116), (61, 117), (61, 118), (61, 119), (61, 120), (61, 121), (61,
    122), (61, 123), (61, 124), (61, 125), (61, 126), (61, 127), (61, 128), (61, 129), (61,
    130), (61, 131), (62, 62)]

/-- The flag-pair coordinate page beginning at representative 2112. -/
def points2112 : Array (ℕ × ℕ) := #[(62, 65), (62, 66), (62, 95), (62, 98), (62, 99), (62, 100),
    (62, 101), (62, 102), (62, 103), (62, 104), (62, 105), (62, 106), (62, 107), (62, 108), (62,
    109), (62, 110), (62, 111), (62, 112), (62, 113), (62, 114), (62, 115), (62, 116), (62,
    117), (62, 118), (62, 119), (62, 120), (62, 121), (62, 122), (62, 123), (62, 124), (62,
    125), (62, 126)]

/-- The flag-pair coordinate page beginning at representative 2144. -/
def points2144 : Array (ℕ × ℕ) := #[(62, 127), (62, 128), (62, 129), (62, 130), (62, 131), (66,
    66), (66, 99), (66, 100), (66, 101), (66, 102), (66, 105), (66, 106), (66, 107), (66, 108),
    (66, 109), (66, 110), (66, 111), (66, 112), (66, 113), (66, 114), (66, 123), (66, 124), (66,
    125), (66, 126), (66, 130), (66, 131), (100, 100), (100, 101), (100, 105), (100, 107), (100,
    108), (100, 110)]

/-- The flag-pair coordinate page beginning at representative 2176. -/
def points2176 : Array (ℕ × ℕ) := #[(100, 111), (100, 113), (100, 123), (100, 124), (100, 126),
    (100, 130), (101, 101), (101, 102), (101, 103), (101, 104), (101, 105), (101, 106), (101,
    107), (101, 108), (101, 109), (101, 110), (101, 111), (101, 112), (101, 113), (101, 114),
    (101, 115), (101, 116), (101, 117), (101, 118), (101, 119), (101, 120), (101, 121), (101,
    122), (101, 123), (101, 124), (101, 125), (101, 126)]

/-- The flag-pair coordinate page beginning at representative 2208. -/
def points2208 : Array (ℕ × ℕ) := #[(101, 127), (101, 128), (101, 129), (101, 130), (101, 131),
    (105, 105), (105, 106), (105, 107), (105, 108), (105, 109), (105, 110), (105, 111), (105,
    112), (105, 113), (105, 114), (105, 123), (105, 124), (105, 125), (105, 126), (105, 130),
    (105, 131), (107, 107), (107, 108), (107, 110), (107, 111), (107, 113), (107, 115), (107,
    116), (107, 118), (107, 120), (107, 121), (107, 123)]

/-- The flag-pair coordinate page beginning at representative 2240. -/
def points2240 : Array (ℕ × ℕ) := #[(107, 124), (107, 126), (107, 127), (107, 129), (107, 130),
    (108, 108), (108, 109), (108, 110), (108, 111), (108, 112), (108, 113), (108, 114), (108,
    116), (108, 117), (108, 118), (108, 119), (108, 120), (108, 121), (108, 122), (108, 123),
    (108, 124), (108, 125), (108, 126), (108, 127), (108, 128), (108, 129), (108, 130), (108,
    131), (110, 110), (110, 111), (110, 113), (110, 116)]

/-- The flag-pair coordinate page beginning at representative 2272. -/
def points2272 : Array (ℕ × ℕ) := #[(110, 120), (110, 121), (110, 123), (110, 124), (110, 126),
    (110, 127), (110, 129), (110, 130), (111, 111), (111, 112), (111, 113), (111, 114), (111,
    116), (111, 117), (111, 121), (111, 122), (111, 123), (111, 124), (111, 125), (111, 126),
    (111, 127), (111, 128), (111, 129), (111, 130), (111, 131), (113, 113), (113, 114), (113,
    121), (113, 122), (113, 123), (113, 124), (113, 125)]

/-- The flag-pair coordinate page beginning at representative 2304. -/
def points2304 : Array (ℕ × ℕ) := #[(113, 126), (113, 127), (113, 128), (113, 129), (113, 130),
    (113, 131), (123, 123), (123, 124), (123, 126), (123, 130), (124, 124), (124, 125), (124,
    126), (124, 127), (124, 128), (124, 129), (124, 130), (124, 131), (126, 126), (126, 129),
    (126, 130), (130, 130), (130, 131)]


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
    points2144, points2176, points2208, points2240, points2272, points2304]

end EN.Certificate.ReplayFlagActions.Block110
end
end
