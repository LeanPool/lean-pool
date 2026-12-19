/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock109.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock109.B0004
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block105.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block109Matrix

/-! Check gluing witnesses and assemble the verified table for block 109. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block109.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block109.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109



open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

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
    Representatives1536.representativesPart, Representatives1568.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block109
end
end

/- EN.Certificate.ReplayFlagActions.Block109.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[2, 3, 1, 0], #[3, 2, 0, 1]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[2, 0, 3, 1, 32, 33, 28, 29, 36, 34, 35, 30, 31, 60, 61, 56, 57,
    62, 63, 58, 59, 64, 86, 84, 88, 87, 85, 89, 17, 18, 13, 14, 19, 20, 15, 16, 21, 45, 43, 48,
    46, 44, 47, 73, 71, 74, 72, 76, 75, 99, 97, 102, 100, 98, 103, 101, 9, 10, 4, 5, 11, 12, 6,
    7, 8, 40, 37, 42, 41, 38, 39, 68, 65, 69, 66, 70, 67, 93, 90, 95, 94, 91, 96, 92, 25, 22,
    26, 23, 27, 24, 52, 49, 55, 53, 50, 54, 51, 80, 77, 81, 78, 83, 82, 79, 107, 104, 110, 108,
    105, 111, 109, 106]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 112 (0 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (0 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 112 (1 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (1 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 112 (2 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (2 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 112 (3 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (3 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (3 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (3 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 112 (4 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (4 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (4 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (4 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 112 (5 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (5 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (5 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (5 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part6 (i : Fin (indexSliceWidth 112 (6 : Fin ((112 + 15) / 16)))) :
    action0Check (indexFromSlice (6 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (6 : Fin ((112 + 15) / 16))),
      action0Check (indexFromSlice (6 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 112, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2
    · exact action0Part3
    · exact action0Part4
    · exact action0Part5
    · exact action0Part6

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[1, 0, 3, 2, 6, 7, 4, 5, 8, 11, 12, 9, 10, 15, 16, 13, 14, 19,
    20, 17, 18, 21, 23, 22, 24, 26, 25, 27, 58, 59, 56, 57, 62, 63, 60, 61, 64, 66, 65, 67, 69,
    68, 70, 72, 71, 74, 73, 75, 76, 78, 77, 79, 81, 80, 82, 83, 30, 31, 28, 29, 34, 35, 32, 33,
    36, 38, 37, 39, 41, 40, 42, 44, 43, 46, 45, 47, 48, 50, 49, 51, 53, 52, 54, 55, 85, 84, 87,
    86, 89, 88, 91, 90, 92, 94, 93, 96, 95, 98, 97, 100, 99, 101, 103, 102, 105, 104, 106, 108,
    107, 109, 111, 110]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 112 (0 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (0 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 112 (1 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (1 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 112 (2 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (2 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 112 (3 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (3 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (3 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (3 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part4 (i : Fin (indexSliceWidth 112 (4 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (4 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (4 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (4 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part5 (i : Fin (indexSliceWidth 112 (5 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (5 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (5 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (5 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part6 (i : Fin (indexSliceWidth 112 (6 : Fin ((112 + 15) / 16)))) :
    action1Check (indexFromSlice (6 : Fin ((112 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 112 (6 : Fin ((112 + 15) / 16))),
      action1Check (indexFromSlice (6 : Fin ((112 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 112, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2
    · exact action1Part3
    · exact action1Part4
    · exact action1Part5
    · exact action1Part6

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block109
end

/- EN.Certificate.ReplayFlagActions.Block109.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109



open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)


theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := Representatives0000.representativesPart
  coordinates := #[(0, 0), (0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0,
    10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19), (0,
    20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 37), (0, 38), (0,
    39), (0, 41), (0, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := #[(0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0, 50), (0, 51), (0,
    52), (0, 53), (0, 54), (0, 55), (0, 71), (0, 72), (0, 74), (0, 75), (0, 77), (0, 78), (0,
    79), (0, 80), (0, 81), (0, 82), (0, 83), (0, 104), (0, 105), (0, 106), (0, 108), (0, 109),
    (4, 0), (4, 1), (4, 2), (4, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12),
    (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4, 20), (4, 21), (4, 22),
    (4, 23), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29), (4, 30), (4, 31), (4, 32),
    (4, 33), (4, 34), (4, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(4, 36), (4, 37), (4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4, 43), (4,
    44), (4, 45), (4, 46), (4, 47), (4, 48), (4, 49), (4, 50), (4, 51), (4, 52), (4, 53), (4,
    54), (4, 55), (4, 56), (4, 57), (4, 58), (4, 59), (4, 60), (4, 61), (4, 62), (4, 63), (4,
    64), (4, 65), (4, 66), (4, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(4, 68), (4, 69), (4, 70), (4, 71), (4, 72), (4, 73), (4, 74), (4, 75), (4,
    76), (4, 77), (4, 78), (4, 79), (4, 80), (4, 81), (4, 82), (4, 83), (4, 84), (4, 85), (4,
    86), (4, 87), (4, 88), (4, 89), (4, 90), (4, 91), (4, 92), (4, 93), (4, 94), (4, 95), (4,
    96), (4, 97), (4, 98), (4, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(4, 100), (4, 101), (4, 102), (4, 103), (4, 104), (4, 105), (4, 106), (4,
    107), (4, 108), (4, 109), (4, 110), (4, 111), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5,
    5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15),
    (5, 16), (5, 17), (5, 18), (5, 19)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25), (5, 26), (5, 27), (5,
    28), (5, 29), (5, 30), (5, 31), (5, 32), (5, 33), (5, 34), (5, 35), (5, 36), (5, 37), (5,
    38), (5, 39), (5, 40), (5, 41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 46), (5, 47), (5,
    48), (5, 49), (5, 50), (5, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(5, 52), (5, 53), (5, 54), (5, 55), (5, 56), (5, 57), (5, 58), (5, 59), (5,
    60), (5, 61), (5, 62), (5, 63), (5, 64), (5, 65), (5, 66), (5, 67), (5, 68), (5, 69), (5,
    70), (5, 71), (5, 72), (5, 73), (5, 74), (5, 75), (5, 76), (5, 77), (5, 78), (5, 79), (5,
    80), (5, 81), (5, 82), (5, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(5, 84), (5, 85), (5, 86), (5, 87), (5, 88), (5, 89), (5, 90), (5, 91), (5,
    92), (5, 93), (5, 94), (5, 95), (5, 96), (5, 97), (5, 98), (5, 99), (5, 100), (5, 101), (5,
    102), (5, 103), (5, 104), (5, 105), (5, 106), (5, 107), (5, 108), (5, 109), (5, 110), (5,
    111), (8, 0), (8, 2), (8, 4), (8, 5)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(8, 8), (8, 9), (8, 10), (8, 13), (8, 14), (8, 17), (8, 18), (8, 21), (8,
    22), (8, 24), (8, 25), (8, 27), (8, 28), (8, 29), (8, 30), (8, 31), (8, 32), (8, 33), (8,
    34), (8, 35), (8, 36), (8, 37), (8, 38), (8, 39), (8, 40), (8, 41), (8, 42), (8, 43), (8,
    44), (8, 45), (8, 46), (8, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(8, 48), (8, 49), (8, 50), (8, 51), (8, 52), (8, 53), (8, 54), (8, 55), (8,
    84), (8, 86), (8, 88), (8, 90), (8, 92), (8, 93), (8, 95), (8, 97), (8, 99), (8, 101), (8,
    102), (8, 104), (8, 106), (8, 107), (8, 109), (8, 110), (9, 0), (9, 1), (9, 2), (9, 3), (9,
    4), (9, 5), (9, 6), (9, 7)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(9, 8), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9,
    16), (9, 17), (9, 18), (9, 19), (9, 20), (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9,
    26), (9, 27), (9, 28), (9, 29), (9, 30), (9, 31), (9, 32), (9, 33), (9, 34), (9, 35), (9,
    36), (9, 37), (9, 38), (9, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(9, 40), (9, 41), (9, 42), (9, 43), (9, 44), (9, 45), (9, 46), (9, 47), (9,
    48), (9, 49), (9, 50), (9, 51), (9, 52), (9, 53), (9, 54), (9, 55), (9, 56), (9, 57), (9,
    58), (9, 59), (9, 60), (9, 61), (9, 62), (9, 63), (9, 64), (9, 65), (9, 66), (9, 67), (9,
    68), (9, 69), (9, 70), (9, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(9, 72), (9, 73), (9, 74), (9, 75), (9, 76), (9, 77), (9, 78), (9, 79), (9,
    80), (9, 81), (9, 82), (9, 83), (9, 84), (9, 85), (9, 86), (9, 87), (9, 88), (9, 89), (9,
    90), (9, 91), (9, 92), (9, 93), (9, 94), (9, 95), (9, 96), (9, 97), (9, 98), (9, 99), (9,
    100), (9, 101), (9, 102), (9, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(9, 104), (9, 105), (9, 106), (9, 107), (9, 108), (9, 109), (9, 110), (9,
    111), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10,
    9), (10, 10), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10,
    18), (10, 19), (10, 20), (10, 21), (10, 22), (10, 23)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(10, 24), (10, 25), (10, 26), (10, 27), (10, 28), (10, 29), (10, 30), (10,
    31), (10, 32), (10, 33), (10, 34), (10, 35), (10, 36), (10, 37), (10, 38), (10, 39), (10,
    40), (10, 41), (10, 42), (10, 43), (10, 44), (10, 45), (10, 46), (10, 47), (10, 48), (10,
    49), (10, 50), (10, 51), (10, 52), (10, 53), (10, 54), (10, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(10, 56), (10, 57), (10, 58), (10, 59), (10, 60), (10, 61), (10, 62), (10,
    63), (10, 64), (10, 65), (10, 66), (10, 67), (10, 68), (10, 69), (10, 70), (10, 71), (10,
    72), (10, 73), (10, 74), (10, 75), (10, 76), (10, 77), (10, 78), (10, 79), (10, 80), (10,
    81), (10, 82), (10, 83), (10, 84), (10, 85), (10, 86), (10, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(10, 88), (10, 89), (10, 90), (10, 91), (10, 92), (10, 93), (10, 94), (10,
    95), (10, 96), (10, 97), (10, 98), (10, 99), (10, 100), (10, 101), (10, 102), (10, 103),
    (10, 104), (10, 105), (10, 106), (10, 107), (10, 108), (10, 109), (10, 110), (10, 111), (22,
    0), (22, 1), (22, 2), (22, 3), (22, 4), (22, 5), (22, 6), (22, 7)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(22, 8), (22, 9), (22, 10), (22, 11), (22, 12), (22, 13), (22, 14), (22, 15),
    (22, 16), (22, 17), (22, 18), (22, 19), (22, 20), (22, 21), (22, 22), (22, 23), (22, 24),
    (22, 25), (22, 26), (22, 27), (22, 28), (22, 29), (22, 30), (22, 31), (22, 32), (22, 33),
    (22, 34), (22, 35), (22, 36), (22, 37), (22, 38), (22, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(22, 40), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 46), (22,
    47), (22, 48), (22, 49), (22, 50), (22, 51), (22, 52), (22, 53), (22, 54), (22, 55), (22,
    56), (22, 57), (22, 58), (22, 59), (22, 60), (22, 61), (22, 62), (22, 63), (22, 64), (22,
    65), (22, 66), (22, 67), (22, 68), (22, 69), (22, 70), (22, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(22, 72), (22, 73), (22, 74), (22, 75), (22, 76), (22, 77), (22, 78), (22,
    79), (22, 80), (22, 81), (22, 82), (22, 83), (22, 84), (22, 85), (22, 86), (22, 87), (22,
    88), (22, 89), (22, 90), (22, 91), (22, 92), (22, 93), (22, 94), (22, 95), (22, 96), (22,
    97), (22, 98), (22, 99), (22, 100), (22, 101), (22, 102), (22, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(22, 104), (22, 105), (22, 106), (22, 107), (22, 108), (22, 109), (22, 110),
    (22, 111), (24, 0), (24, 2), (24, 4), (24, 5), (24, 8), (24, 9), (24, 10), (24, 13), (24,
    14), (24, 17), (24, 18), (24, 21), (24, 22), (24, 24), (24, 25), (24, 27), (24, 28), (24,
    29), (24, 30), (24, 31), (24, 32), (24, 33), (24, 34), (24, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(24, 36), (24, 37), (24, 38), (24, 39), (24, 40), (24, 41), (24, 42), (24,
    43), (24, 44), (24, 45), (24, 46), (24, 47), (24, 48), (24, 49), (24, 50), (24, 51), (24,
    52), (24, 53), (24, 54), (24, 55), (24, 84), (24, 86), (24, 88), (24, 90), (24, 92), (24,
    93), (24, 95), (24, 97), (24, 99), (24, 101), (24, 102), (24, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(24, 106), (24, 107), (24, 109), (24, 110), (37, 0), (37, 1), (37, 3), (37,
    4), (37, 5), (37, 6), (37, 7), (37, 8), (37, 9), (37, 10), (37, 11), (37, 12), (37, 13),
    (37, 14), (37, 15), (37, 16), (37, 17), (37, 18), (37, 19), (37, 20), (37, 21), (37, 22),
    (37, 23), (37, 24), (37, 25), (37, 26), (37, 27), (37, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(37, 38), (37, 39), (37, 41), (37, 43), (37, 44), (37, 45), (37, 46), (37,
    47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37, 53), (37, 54), (37, 55), (37,
    71), (37, 72), (37, 74), (37, 75), (37, 77), (37, 78), (37, 79), (37, 80), (37, 81), (37,
    82), (37, 83), (37, 104), (37, 105), (37, 106), (37, 108), (37, 109)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(38, 0), (38, 1), (38, 2), (38, 3), (38, 4), (38, 5), (38, 6), (38, 7), (38,
    8), (38, 9), (38, 10), (38, 11), (38, 12), (38, 13), (38, 14), (38, 15), (38, 16), (38, 17),
    (38, 18), (38, 19), (38, 20), (38, 21), (38, 22), (38, 23), (38, 24), (38, 25), (38, 26),
    (38, 27), (38, 28), (38, 29), (38, 30), (38, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(38, 32), (38, 33), (38, 34), (38, 35), (38, 36), (38, 37), (38, 38), (38,
    39), (38, 40), (38, 41), (38, 42), (38, 43), (38, 44), (38, 45), (38, 46), (38, 47), (38,
    48), (38, 49), (38, 50), (38, 51), (38, 52), (38, 53), (38, 54), (38, 55), (38, 56), (38,
    57), (38, 58), (38, 59), (38, 60), (38, 61), (38, 62), (38, 63)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(38, 64), (38, 65), (38, 66), (38, 67), (38, 68), (38, 69), (38, 70), (38,
    71), (38, 72), (38, 73), (38, 74), (38, 75), (38, 76), (38, 77), (38, 78), (38, 79), (38,
    80), (38, 81), (38, 82), (38, 83), (38, 84), (38, 85), (38, 86), (38, 87), (38, 88), (38,
    89), (38, 90), (38, 91), (38, 92), (38, 93), (38, 94), (38, 95)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(38, 96), (38, 97), (38, 98), (38, 99), (38, 100), (38, 101), (38, 102), (38,
    103), (38, 104), (38, 105), (38, 106), (38, 107), (38, 108), (38, 109), (38, 110), (38,
    111), (39, 0), (39, 1), (39, 2), (39, 3), (39, 4), (39, 5), (39, 6), (39, 7), (39, 8), (39,
    9), (39, 10), (39, 11), (39, 12), (39, 13), (39, 14), (39, 15)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(39, 16), (39, 17), (39, 18), (39, 19), (39, 20), (39, 21), (39, 22), (39,
    23), (39, 24), (39, 25), (39, 26), (39, 27), (39, 28), (39, 29), (39, 30), (39, 31), (39,
    32), (39, 33), (39, 34), (39, 35), (39, 36), (39, 37), (39, 38), (39, 39), (39, 40), (39,
    41), (39, 42), (39, 43), (39, 44), (39, 45), (39, 46), (39, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(39, 48), (39, 49), (39, 50), (39, 51), (39, 52), (39, 53), (39, 54), (39,
    55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 61), (39, 62), (39, 63), (39,
    64), (39, 65), (39, 66), (39, 67), (39, 68), (39, 69), (39, 70), (39, 71), (39, 72), (39,
    73), (39, 74), (39, 75), (39, 76), (39, 77), (39, 78), (39, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(39, 80), (39, 81), (39, 82), (39, 83), (39, 84), (39, 85), (39, 86), (39,
    87), (39, 88), (39, 89), (39, 90), (39, 91), (39, 92), (39, 93), (39, 94), (39, 95), (39,
    96), (39, 97), (39, 98), (39, 99), (39, 100), (39, 101), (39, 102), (39, 103), (39, 104),
    (39, 105), (39, 106), (39, 107), (39, 108), (39, 109), (39, 110), (39, 111)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := #[(41, 0), (41, 1), (41, 3), (41, 4), (41, 5), (41, 6), (41, 7), (41, 8), (41,
    9), (41, 10), (41, 11), (41, 12), (41, 13), (41, 14), (41, 15), (41, 16), (41, 17), (41,
    18), (41, 19), (41, 20), (41, 21), (41, 22), (41, 23), (41, 24), (41, 25), (41, 26), (41,
    27), (41, 37), (41, 38), (41, 39), (41, 41), (41, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := #[(41, 44), (41, 45), (41, 46), (41, 47), (41, 48), (41, 49), (41, 50), (41,
    51), (41, 52), (41, 53), (41, 54), (41, 55), (41, 71), (41, 72), (41, 74), (41, 75), (41,
    77), (41, 78), (41, 79), (41, 80), (41, 81), (41, 82), (41, 83), (41, 104), (41, 105), (41,
    106), (41, 108), (41, 109), (49, 0), (49, 1), (49, 2), (49, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := #[(49, 4), (49, 5), (49, 6), (49, 7), (49, 8), (49, 9), (49, 10), (49, 11),
    (49, 12), (49, 13), (49, 14), (49, 15), (49, 16), (49, 17), (49, 18), (49, 19), (49, 20),
    (49, 21), (49, 22), (49, 23), (49, 24), (49, 25), (49, 26), (49, 27), (49, 28), (49, 29),
    (49, 30), (49, 31), (49, 32), (49, 33), (49, 34), (49, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := #[(49, 36), (49, 37), (49, 38), (49, 39), (49, 40), (49, 41), (49, 42), (49,
    43), (49, 44), (49, 45), (49, 46), (49, 47), (49, 48), (49, 49), (49, 50), (49, 51), (49,
    52), (49, 53), (49, 54), (49, 55), (49, 56), (49, 57), (49, 58), (49, 59), (49, 60), (49,
    61), (49, 62), (49, 63), (49, 64), (49, 65), (49, 66), (49, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := #[(49, 68), (49, 69), (49, 70), (49, 71), (49, 72), (49, 73), (49, 74), (49,
    75), (49, 76), (49, 77), (49, 78), (49, 79), (49, 80), (49, 81), (49, 82), (49, 83), (49,
    84), (49, 85), (49, 86), (49, 87), (49, 88), (49, 89), (49, 90), (49, 91), (49, 92), (49,
    93), (49, 94), (49, 95), (49, 96), (49, 97), (49, 98), (49, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := #[(49, 100), (49, 101), (49, 102), (49, 103), (49, 104), (49, 105), (49, 106),
    (49, 107), (49, 108), (49, 109), (49, 110), (49, 111), (50, 0), (50, 1), (50, 2), (50, 3),
    (50, 4), (50, 5), (50, 6), (50, 7), (50, 8), (50, 9), (50, 10), (50, 11), (50, 12), (50,
    13), (50, 14), (50, 15), (50, 16), (50, 17), (50, 18), (50, 19)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := #[(50, 20), (50, 21), (50, 22), (50, 23), (50, 24), (50, 25), (50, 26), (50,
    27), (50, 28), (50, 29), (50, 30), (50, 31), (50, 32), (50, 33), (50, 34), (50, 35), (50,
    36), (50, 37), (50, 38), (50, 39), (50, 40), (50, 41), (50, 42), (50, 43), (50, 44), (50,
    45), (50, 46), (50, 47), (50, 48), (50, 49), (50, 50), (50, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := #[(50, 52), (50, 53), (50, 54), (50, 55), (50, 56), (50, 57), (50, 58), (50,
    59), (50, 60), (50, 61), (50, 62), (50, 63), (50, 64), (50, 65), (50, 66), (50, 67), (50,
    68), (50, 69), (50, 70), (50, 71), (50, 72), (50, 73), (50, 74), (50, 75), (50, 76), (50,
    77), (50, 78), (50, 79), (50, 80), (50, 81), (50, 82), (50, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := #[(50, 84), (50, 85), (50, 86), (50, 87), (50, 88), (50, 89), (50, 90), (50,
    91), (50, 92), (50, 93), (50, 94), (50, 95), (50, 96), (50, 97), (50, 98), (50, 99), (50,
    100), (50, 101), (50, 102), (50, 103), (50, 104), (50, 105), (50, 106), (50, 107), (50,
    108), (50, 109), (50, 110), (50, 111), (51, 0), (51, 1), (51, 2), (51, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := #[(51, 4), (51, 5), (51, 6), (51, 7), (51, 8), (51, 9), (51, 10), (51, 11),
    (51, 12), (51, 13), (51, 14), (51, 15), (51, 16), (51, 17), (51, 18), (51, 19), (51, 20),
    (51, 21), (51, 22), (51, 23), (51, 24), (51, 25), (51, 26), (51, 27), (51, 28), (51, 29),
    (51, 30), (51, 31), (51, 32), (51, 33), (51, 34), (51, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := #[(51, 36), (51, 37), (51, 38), (51, 39), (51, 40), (51, 41), (51, 42), (51,
    43), (51, 44), (51, 45), (51, 46), (51, 47), (51, 48), (51, 49), (51, 50), (51, 51), (51,
    52), (51, 53), (51, 54), (51, 55), (51, 56), (51, 57), (51, 58), (51, 59), (51, 60), (51,
    61), (51, 62), (51, 63), (51, 64), (51, 65), (51, 66), (51, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := #[(51, 68), (51, 69), (51, 70), (51, 71), (51, 72), (51, 73), (51, 74), (51,
    75), (51, 76), (51, 77), (51, 78), (51, 79), (51, 80), (51, 81), (51, 82), (51, 83), (51,
    84), (51, 85), (51, 86), (51, 87), (51, 88), (51, 89), (51, 90), (51, 91), (51, 92), (51,
    93), (51, 94), (51, 95), (51, 96), (51, 97), (51, 98), (51, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := #[(51, 100), (51, 101), (51, 102), (51, 103), (51, 104), (51, 105), (51, 106),
    (51, 107), (51, 108), (51, 109), (51, 110), (51, 111), (55, 0), (55, 1), (55, 4), (55, 5),
    (55, 6), (55, 7), (55, 8), (55, 9), (55, 10), (55, 11), (55, 12), (55, 22), (55, 23), (55,
    24), (55, 28), (55, 29), (55, 30), (55, 31), (55, 36), (55, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := #[(55, 38), (55, 39), (55, 40), (55, 41), (55, 42), (55, 49), (55, 50), (55,
    51), (55, 55), (55, 56), (55, 57), (55, 58), (55, 59), (55, 64), (55, 65), (55, 66), (55,
    67), (55, 68), (55, 69), (55, 70), (55, 77), (55, 78), (55, 79), (55, 83), (55, 84), (55,
    85), (55, 88), (55, 89), (55, 90), (55, 91), (55, 92), (55, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := #[(55, 94), (55, 95), (55, 96), (55, 104), (55, 105), (55, 106), (55, 110),
    (55, 111), (104, 0), (104, 1), (104, 3), (104, 4), (104, 5), (104, 6), (104, 7), (104, 8),
    (104, 9), (104, 10), (104, 11), (104, 12), (104, 13), (104, 14), (104, 15), (104, 16), (104,
    17), (104, 18), (104, 19), (104, 20), (104, 21), (104, 22), (104, 23), (104, 24)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := #[(104, 25), (104, 26), (104, 27), (104, 37), (104, 38), (104, 39), (104, 41),
    (104, 43), (104, 44), (104, 45), (104, 46), (104, 47), (104, 48), (104, 49), (104, 50),
    (104, 51), (104, 52), (104, 53), (104, 54), (104, 55), (104, 71), (104, 72), (104, 74),
    (104, 75), (104, 77), (104, 78), (104, 79), (104, 80), (104, 81), (104, 82), (104, 83),
    (104, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := #[(104, 105), (104, 106), (104, 108), (104, 109), (106, 0), (106, 2), (106, 4),
    (106, 5), (106, 8), (106, 9), (106, 10), (106, 13), (106, 14), (106, 17), (106, 18), (106,
    21), (106, 22), (106, 24), (106, 25), (106, 27), (106, 28), (106, 29), (106, 30), (106, 31),
    (106, 32), (106, 33), (106, 34), (106, 35), (106, 36), (106, 37), (106, 38), (106, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := #[(106, 40), (106, 41), (106, 42), (106, 43), (106, 44), (106, 45), (106, 46),
    (106, 47), (106, 48), (106, 49), (106, 50), (106, 51), (106, 52), (106, 53), (106, 54),
    (106, 55), (106, 84), (106, 86), (106, 88), (106, 90), (106, 92), (106, 93), (106, 95),
    (106, 97), (106, 99), (106, 101), (106, 102), (106, 104), (106, 106), (106, 107), (106,
    109), (106, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056, page1088, page1120,
    page1152, page1184, page1216, page1248, page1280, page1312, page1344, page1376, page1408,
    page1440, page1472, page1504, page1536, page1568]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "849405852115298734305373378299398440910784118779928243946865673852236\
    9647093726241272925926611435735697974541537155312410074738577954171666171510167305489053\
    3157534279419800498290996181064325885335698756191201612126479784159784818753538")
    ,
    (certificateNumeral% "881324661348922971052298761133171952464632386442942261093350672007654\
    5964229231652943544623099968109225077044923826538640658849223741180465994281040186720752\
    5768405846481926637164339410811291091228565896914617650524733705872171203608577")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 112),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block109
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block109 -/
section
/- EN.Certificate.ReplayFlagActions.Block109.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:10;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:\
    \x3b12:;13:;14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;3:10;4:10;8:10;9:10;5:10;6\
    :10;10:10;11:10;7:10;27:;28:;29:;28:10;30:;29:10;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;4\
    1:;42:;43:;12:10;13:10;16:10;17:10;14:10;15:10;18:10;19:10;20:10;31:10;33:10;36:10;32:10;3\
    4:10;35:10;44:;45:;45:10;46:;47:;47:10;48:;49:;50:;51:;52:;53:;54:;21:10;24:10;22:10;25:10\
    \x3b23:10;26:10;37:10;40:10;43:10;38:10;41:10;39:10;42:10;48:10;51:10;49:10;52:10;54:10;50\
    :10;53:10;55:;56:;57:;56:10;58:;59:;57:10;59:10"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 112) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 112, RouteRow000Check j :=
  Scan000325.checkRow (w := 112) RouteRow000 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 112) :
    let route := (RouteRow000[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow000OK j
  unfold RouteRow000Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70\
    :;71:;72:;73:;74:;75:;76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;\
    93:;94:;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:;105:;106:;107:;108:;109:;110:;111:;11\
    2:;113:;114:;115:;116:;117:;118:;119:;120:;121:;122:;123:;124:;125:;126:;127:;128:;129:;13\
    0:;131:;132:;133:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;14\
    8:;149:;150:;151:;152:;153:;154:;155:;156:;157:;158:;159:;160:;161:;162:;163:;164:;165:;16\
    6:;167:;168:;169:;170:;171:"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 112) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (4, 0 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 112, RouteRow004Check j :=
  Scan000325.checkRow (w := 112) RouteRow004 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (4, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 112) :
    let route := (RouteRow004[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow004OK j
  unfold RouteRow004Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "172:;173:;174:;175:;176:;177:;178:;179:;18\
    0:;181:;182:;183:;184:;185:;186:;187:;188:;189:;190:;191:;192:;193:;194:;195:;196:;197:;19\
    8:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;209:;210:;211:;212:;213:;214:;215:;21\
    6:;217:;218:;219:;220:;221:;222:;223:;224:;225:;226:;227:;228:;229:;230:;231:;232:;233:;23\
    4:;235:;236:;237:;238:;239:;240:;241:;242:;243:;244:;245:;246:;247:;248:;249:;250:;251:;25\
    2:;253:;254:;255:;256:;257:;258:;259:;260:;261:;262:;263:;264:;265:;266:;267:;268:;269:;27\
    0:;271:;272:;273:;274:;275:;276:;277:;278:;279:;280:;281:;282:;283:"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 112) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (5, 0 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 112, RouteRow005Check j :=
  Scan000325.checkRow (w := 112) RouteRow005 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (5, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 112) :
    let route := (RouteRow005[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow005OK j
  unfold RouteRow005Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "284:;284:1;285:;285:1;286:;287:;286:1;287:\
    1;288:;289:;290:;289:1;290:1;291:;292:;291:1;292:1;293:;294:;293:1;294:1;295:;296:;296:1;2\
    97:;298:;298:1;299:;300:;301:;302:;303:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;\
    314:;315:;316:;317:;318:;319:;320:;321:;322:;323:;324:;325:;326:;327:;302:1;303:1;300:1;30\
    1:1;306:1;307:1;304:1;305:1;308:1;310:1;309:1;311:1;313:1;312:1;314:1;316:1;315:1;318:1;31\
    7:1;319:1;320:1;322:1;321:1;323:1;325:1;324:1;326:1;327:1;328:;328:1;329:;329:1;330:;330:1\
    \x3b331:;331:1;332:;333:;333:1;334:;334:1;335:;335:1;336:;336:1;337:;338:;338:1;339:;339:1\
    \x3b340:;341:;341:1;342:;343:;343:1"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 112) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (8, 0 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 112, RouteRow008Check j :=
  Scan000325.checkRow (w := 112) RouteRow008 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (8, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 112) :
    let route := (RouteRow008[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow008OK j
  unfold RouteRow008Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

end EN.Certificate.ReplayFlagActions.Block109
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "344:;345:;346:;347:;348:;349:;350:;351:;35\
    2:;353:;354:;355:;356:;357:;358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;37\
    0:;371:;372:;373:;374:;375:;376:;377:;378:;379:;380:;381:;382:;383:;384:;385:;386:;387:;38\
    8:;389:;390:;391:;392:;393:;394:;395:;396:;397:;398:;399:;400:;401:;402:;403:;404:;405:;40\
    6:;407:;408:;409:;410:;411:;412:;413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;42\
    4:;425:;426:;427:;428:;429:;430:;431:;432:;433:;434:;435:;436:;437:;438:;439:;440:;441:;44\
    2:;443:;444:;445:;446:;447:;448:;449:;450:;451:;452:;453:;454:;455:"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 112) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (9, 0 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 112, RouteRow009Check j :=
  Scan000325.checkRow (w := 112) RouteRow009 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (9, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 112) :
    let route := (RouteRow009[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow009OK j
  unfold RouteRow009Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "456:;457:;458:;459:;460:;461:;462:;463:;46\
    4:;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;477:;478:;479:;480:;481:;48\
    2:;483:;484:;485:;486:;487:;488:;489:;490:;491:;492:;493:;494:;495:;496:;497:;498:;499:;50\
    0:;501:;502:;503:;504:;505:;506:;507:;508:;509:;510:;511:;512:;513:;514:;515:;516:;517:;51\
    8:;519:;520:;521:;522:;523:;524:;525:;526:;527:;528:;529:;530:;531:;532:;533:;534:;535:;53\
    6:;537:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;549:;550:;551:;552:;553:;55\
    4:;555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;567:"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 112) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (10, 0 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 112, RouteRow010Check j :=
  Scan000325.checkRow (w := 112) RouteRow010 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (10, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 112) :
    let route := (RouteRow010[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow010OK j
  unfold RouteRow010Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "568:;569:;570:;571:;572:;573:;574:;575:;57\
    6:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;588:;589:;590:;591:;592:;593:;59\
    4:;595:;596:;597:;598:;599:;600:;601:;602:;603:;604:;605:;606:;607:;608:;609:;610:;611:;61\
    2:;613:;614:;615:;616:;617:;618:;619:;620:;621:;622:;623:;624:;625:;626:;627:;628:;629:;63\
    0:;631:;632:;633:;634:;635:;636:;637:;638:;639:;640:;641:;642:;643:;644:;645:;646:;647:;64\
    8:;649:;650:;651:;652:;653:;654:;655:;656:;657:;658:;659:;660:;661:;662:;663:;664:;665:;66\
    6:;667:;668:;669:;670:;671:;672:;673:;674:;675:;676:;677:;678:;679:"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 112) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (22, 0 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 112, RouteRow022Check j :=
  Scan000325.checkRow (w := 112) RouteRow022 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (22, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 112) :
    let route := (RouteRow022[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow022OK j
  unfold RouteRow022Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "680:;680:1;681:;681:1;682:;683:;682:1;683:\
    1;684:;685:;686:;685:1;686:1;687:;688:;687:1;688:1;689:;690:;689:1;690:1;691:;692:;692:1;6\
    93:;694:;694:1;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;707:;708:;709:;\
    710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;698:1;699:1;696:1;69\
    7:1;702:1;703:1;700:1;701:1;704:1;706:1;705:1;707:1;709:1;708:1;710:1;712:1;711:1;714:1;71\
    3:1;715:1;716:1;718:1;717:1;719:1;721:1;720:1;722:1;723:1;724:;724:1;725:;725:1;726:;726:1\
    \x3b727:;727:1;728:;729:;729:1;730:;730:1;731:;731:1;732:;732:1;733:;734:;734:1;735:;735:1\
    \x3b736:;737:;737:1;738:;739:;739:1"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 112) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (24, 0 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 112, RouteRow024Check j :=
  Scan000325.checkRow (w := 112) RouteRow024 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (24, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 112) :
    let route := (RouteRow024[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow024OK j
  unfold RouteRow024Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

end EN.Certificate.ReplayFlagActions.Block109
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "740:;741:;741:10;742:;743:;744:;745:;746:;\
    747:;748:;749:;750:;751:;752:;753:;754:;755:;756:;757:;758:;759:;760:;761:;762:;763:;764:;\
    765:;766:;743:10;744:10;748:10;749:10;745:10;746:10;750:10;751:10;747:10;767:;768:;769:;76\
    8:10;770:;769:10;771:;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;752:10;7\
    53:10;756:10;757:10;754:10;755:10;758:10;759:10;760:10;771:10;773:10;776:10;772:10;774:10;\
    775:10;784:;785:;785:10;786:;787:;787:10;788:;789:;790:;791:;792:;793:;794:;761:10;764:10;\
    762:10;765:10;763:10;766:10;777:10;780:10;783:10;778:10;781:10;779:10;782:10;788:10;791:10\
    \x3b789:10;792:10;794:10;790:10;793:10;795:;796:;797:;796:10;798:;799:;797:10;799:10"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 112) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (37, 0 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 112, RouteRow037Check j :=
  Scan000325.checkRow (w := 112) RouteRow037 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (37, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 112) :
    let route := (RouteRow037[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow037OK j
  unfold RouteRow037Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "800:;801:;802:;803:;804:;805:;806:;807:;80\
    8:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;820:;821:;822:;823:;824:;825:;82\
    6:;827:;828:;829:;830:;831:;832:;833:;834:;835:;836:;837:;838:;839:;840:;841:;842:;843:;84\
    4:;845:;846:;847:;848:;849:;850:;851:;852:;853:;854:;855:;856:;857:;858:;859:;860:;861:;86\
    2:;863:;864:;865:;866:;867:;868:;869:;870:;871:;872:;873:;874:;875:;876:;877:;878:;879:;88\
    0:;881:;882:;883:;884:;885:;886:;887:;888:;889:;890:;891:;892:;893:;894:;895:;896:;897:;89\
    8:;899:;900:;901:;902:;903:;904:;905:;906:;907:;908:;909:;910:;911:"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 112) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (38, 0 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 112, RouteRow038Check j :=
  Scan000325.checkRow (w := 112) RouteRow038 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (38, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 112) :
    let route := (RouteRow038[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow038OK j
  unfold RouteRow038Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "912:;913:;914:;915:;916:;917:;918:;919:;92\
    0:;921:;922:;923:;924:;925:;926:;927:;928:;929:;930:;931:;932:;933:;934:;935:;936:;937:;93\
    8:;939:;940:;941:;942:;943:;944:;945:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;95\
    6:;957:;958:;959:;960:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;971:;972:;973:;97\
    4:;975:;976:;977:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;991:;99\
    2:;993:;994:;995:;996:;997:;998:;999:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;1008\
    :;1009:;1010:;1011:;1012:;1013:;1014:;1015:;1016:;1017:;1018:;1019:;1020:;1021:;1022:;1023\
    :"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 112) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (39, 0 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 112, RouteRow039Check j :=
  Scan000325.checkRow (w := 112) RouteRow039 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (39, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 112) :
    let route := (RouteRow039[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow039OK j
  unfold RouteRow039Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "1024:;1025:;1025:10;1026:;1027:;1028:;1029:;10\
    30:;1031:;1032:;1033:;1034:;1035:;1036:;1037:;1038:;1039:;1040:;1041:;1042:;1043:;1044:;1045:;\
    1046:;1047:;1048:;1049:;1050:;1027:10;1028:10;1032:10;1033:10;1029:10;1030:10;1034:10;1035:10;\
    1031:10;1051:;1052:;1053:;1052:10;1054:;1053:10;1055:;1056:;1057:;1058:;1059:;1060:;1061:;1062\
    :;1063:;1064:;1065:;1066:;1067:;1036:10;1037:10;1040:10;1041:10;1038:10;1039:10;1042:10;1043:1\
    0;1044:10;1055:10;1057:10;1060:10;1056:10;1058:10;1059:10;1068:;1069:;1069:10;1070:;1071:;1071\
    :10;1072:;1073:;1074:;1075:;1076:;1077:;1078:;1045:10;1048:10;1046:10;1049:10;1047:10;1050:10;\
    1061:10;1064:10;1067:10;1062:10;1065:10;1063:10;1066:10;1072:10;1075:10;1073:10;1076:10;1078:1\
    0;1074:10;1077:10;1079:;1080:;1081:;1080:10;1082:;1083:;1081:10;1083:10"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 112) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (41, 0 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 112, RouteRow041Check j :=
  Scan000325.checkRow (w := 112) RouteRow041 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (41, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 112) :
    let route := (RouteRow041[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow041OK j
  unfold RouteRow041Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

end EN.Certificate.ReplayFlagActions.Block109
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "1084:;1085:;1086:;1087:;1088:;1089:;1090:;1091\
    :;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102:;1103:;1104:;1105:;1106:;11\
    07:;1108:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;1117:;1118:;1119:;1120:;1121:;1122:;\
    1123:;1124:;1125:;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;1136:;1137:;1138\
    :;1139:;1140:;1141:;1142:;1143:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;1153:;11\
    54:;1155:;1156:;1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;\
    1170:;1171:;1172:;1173:;1174:;1175:;1176:;1177:;1178:;1179:;1180:;1181:;1182:;1183:;1184:;1185\
    :;1186:;1187:;1188:;1189:;1190:;1191:;1192:;1193:;1194:;1195:"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 112) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (49, 0 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 112, RouteRow049Check j :=
  Scan000325.checkRow (w := 112) RouteRow049 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (49, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow049Valid (j : Fin 112) :
    let route := (RouteRow049[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow049OK j
  unfold RouteRow049Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 49, j) hk

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "1196:;1197:;1198:;1199:;1200:;1201:;1202:;1203\
    :;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;1214:;1215:;1216:;1217:;1218:;12\
    19:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;1228:;1229:;1230:;1231:;1232:;1233:;1234:;\
    1235:;1236:;1237:;1238:;1239:;1240:;1241:;1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250\
    :;1251:;1252:;1253:;1254:;1255:;1256:;1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1265:;12\
    66:;1267:;1268:;1269:;1270:;1271:;1272:;1273:;1274:;1275:;1276:;1277:;1278:;1279:;1280:;1281:;\
    1282:;1283:;1284:;1285:;1286:;1287:;1288:;1289:;1290:;1291:;1292:;1293:;1294:;1295:;1296:;1297\
    :;1298:;1299:;1300:;1301:;1302:;1303:;1304:;1305:;1306:;1307:"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 112) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (50, 0 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 112, RouteRow050Check j :=
  Scan000325.checkRow (w := 112) RouteRow050 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (50, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow050Valid (j : Fin 112) :
    let route := (RouteRow050[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow050OK j
  unfold RouteRow050Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 50, j) hk

/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "1308:;1309:;1310:;1311:;1312:;1313:;1314:;1315\
    :;1316:;1317:;1318:;1319:;1320:;1321:;1322:;1323:;1324:;1325:;1326:;1327:;1328:;1329:;1330:;13\
    31:;1332:;1333:;1334:;1335:;1336:;1337:;1338:;1339:;1340:;1341:;1342:;1343:;1344:;1345:;1346:;\
    1347:;1348:;1349:;1350:;1351:;1352:;1353:;1354:;1355:;1356:;1357:;1358:;1359:;1360:;1361:;1362\
    :;1363:;1364:;1365:;1366:;1367:;1368:;1369:;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;13\
    78:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1390:;1391:;1392:;1393:;\
    1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;1403:;1404:;1405:;1406:;1407:;1408:;1409\
    :;1410:;1411:;1412:;1413:;1414:;1415:;1416:;1417:;1418:;1419:"

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 112) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (51, 0 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 112, RouteRow051Check j :=
  Scan000325.checkRow (w := 112) RouteRow051 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (51, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow051Valid (j : Fin 112) :
    let route := (RouteRow051[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 51, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow051OK j
  unfold RouteRow051Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 51, j) hk

/-- The flag-action routes for row index 055. -/
def RouteRow055 : Array (Route 2) := doubleRoutes% "1420:;1421:;1420:100;1421:100;1422:;1423:;\
    1424:;1425:;1426:;1427:;1428:;1429:;1430:;1427:100;1428:100;1429:100;1430:100;1422:100;142\
    3:100;1424:100;1425:100;1426:100;1431:;1432:;1433:;1431:100;1432:100;1433:100;1434:;1435:;\
    1436:;1437:;1434:100;1435:100;1436:100;1437:100;1438:;1439:;1440:;1441:;1442:;1443:;1444:;\
    1442:100;1443:100;1439:100;1440:100;1441:100;1444:100;1445:;1446:;1447:;1445:100;1446:100;\
    1447:100;1448:;1449:;1450:;1451:;1452:;1449:100;1450:100;1451:100;1452:100;1453:;1454:;145\
    5:;1456:;1457:;1458:;1459:;1457:100;1458:100;1454:100;1455:100;1456:100;1459:100;1460:;146\
    1:;1462:;1460:100;1461:100;1462:100;1463:;1464:;1465:;1464:100;1465:100;1466:;1467:;1468:;\
    1469:;1470:;1471:;1472:;1473:;1474:;1471:100;1472:100;1468:100;1469:100;1470:100;1473:100;\
    1474:100;1475:;1476:;1477:;1475:100;1476:100;1477:100;1478:;1479:"

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 112) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (55, 0 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 112, RouteRow055Check j :=
  Scan000325.checkRow (w := 112) RouteRow055 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (55, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow055Valid (j : Fin 112) :
    let route := (RouteRow055[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 55, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow055OK j
  unfold RouteRow055Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 55, j) hk

end EN.Certificate.ReplayFlagActions.Block109
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109


open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction

/-- The flag-action routes for row index 104. -/
def RouteRow104 : Array (Route 2) := doubleRoutes% "1480:;1481:;1481:10;1482:;1483:;1484:;1485:;14\
    86:;1487:;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;1501:;\
    1502:;1503:;1504:;1505:;1506:;1483:10;1484:10;1488:10;1489:10;1485:10;1486:10;1490:10;1491:10;\
    1487:10;1507:;1508:;1509:;1508:10;1510:;1509:10;1511:;1512:;1513:;1514:;1515:;1516:;1517:;1518\
    :;1519:;1520:;1521:;1522:;1523:;1492:10;1493:10;1496:10;1497:10;1494:10;1495:10;1498:10;1499:1\
    0;1500:10;1511:10;1513:10;1516:10;1512:10;1514:10;1515:10;1524:;1525:;1525:10;1526:;1527:;1527\
    :10;1528:;1529:;1530:;1531:;1532:;1533:;1534:;1501:10;1504:10;1502:10;1505:10;1503:10;1506:10;\
    1517:10;1520:10;1523:10;1518:10;1521:10;1519:10;1522:10;1528:10;1531:10;1529:10;1532:10;1534:1\
    0;1530:10;1533:10;1535:;1536:;1537:;1536:10;1538:;1539:;1537:10;1539:10"

/-- The route validity condition for a column of row 104. -/
abbrev RouteRow104Check (j : Fin 112) : Prop :=
  let route := (RouteRow104[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (104, 0 + j.val) = true

theorem RouteRow104OK : ∀ j : Fin 112, RouteRow104Check j :=
  Scan000325.checkRow (w := 112) RouteRow104 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (104, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow104Valid (j : Fin 112) :
    let route := (RouteRow104[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 104, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow104OK j
  unfold RouteRow104Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 104, j) hk

/-- The flag-action routes for row index 106. -/
def RouteRow106 : Array (Route 2) := doubleRoutes% "1540:;1540:1;1541:;1541:1;1542:;1543:;1542\
    :1;1543:1;1544:;1545:;1546:;1545:1;1546:1;1547:;1548:;1547:1;1548:1;1549:;1550:;1549:1;155\
    0:1;1551:;1552:;1552:1;1553:;1554:;1554:1;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;\
    1563:;1564:;1565:;1566:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;\
    1578:;1579:;1580:;1581:;1582:;1583:;1558:1;1559:1;1556:1;1557:1;1562:1;1563:1;1560:1;1561:\
    1;1564:1;1566:1;1565:1;1567:1;1569:1;1568:1;1570:1;1572:1;1571:1;1574:1;1573:1;1575:1;1576\
    :1;1578:1;1577:1;1579:1;1581:1;1580:1;1582:1;1583:1;1584:;1584:1;1585:;1585:1;1586:;1586:1\
    \x3b1587:;1587:1;1588:;1589:;1589:1;1590:;1590:1;1591:;1591:1;1592:;1592:1;1593:;1594:;159\
    4:1;1595:;1595:1;1596:;1597:;1597:1;1598:;1599:;1599:1"

/-- The route validity condition for a column of row 106. -/
abbrev RouteRow106Check (j : Fin 112) : Prop :=
  let route := (RouteRow106[j.val]?).getD default
  packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (106, 0 + j.val) = true

theorem RouteRow106OK : ∀ j : Fin 112, RouteRow106Check j :=
  Scan000325.checkRow (w := 112) RouteRow106 (fun j route =>
    packedRouteOK 112 7 32 packedImages representativePages fallbackCoordinates route
    (106, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow106Valid (j : Fin 112) :
    let route := (RouteRow106[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 106, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow106OK j
  unfold RouteRow106Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 106, j) hk

end EN.Certificate.ReplayFlagActions.Block109
end
end
end
end

/- EN.Certificate.ReplayFlagActions.Block109.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block109



open EN.Certificate.ReplayGluingRows.Block109 VerifiedFlagAction



/-- The base positions and action digits for all row routes. -/
def firstRoutes : Array (Fin 18 × List (Fin 2)) := #[(0, []), (0, [0]), (0, [0, 0, 0]), (0, [0,
    0]), (1, []), (2, []), (1, [1]), (2, [1]), (3, []), (4, []), (5, []), (4, [1]), (5, [1]),
    (4, [1, 0, 0]), (5, [1, 0, 0]), (4, [0, 0]), (5, [0, 0]), (1, [1, 0, 0]), (2, [1, 0, 0]),
    (1, [0, 0]), (2, [0, 0]), (3, [0, 0]), (6, []), (6, [1]), (7, []), (6, [1, 0, 0]), (6, [0, 0
    ]), (7, [0, 0]), (1, [1, 0]), (2, [1, 0]), (4, [1, 0]), (5, [1, 0]), (1, [0, 0, 0]), (2, [0,
    0, 0]), (4, [0, 0, 0]), (5, [0, 0, 0]), (3, [1, 0]), (8, []), (9, []), (10, []), (9, [1, 0
    ]), (11, []), (10, [1, 0]), (9, [0, 0, 0]), (11, [0, 0, 0]), (8, [0, 0, 0]), (9, [1, 0, 0]),
    (10, [1, 0, 0]), (10, [0, 0, 0]), (12, []), (13, []), (14, []), (12, [1, 0, 0]), (13, [1, 0,
    0]), (14, [1, 0, 0]), (15, []), (4, [0]), (5, [0]), (1, [0]), (2, [0]), (4, [0, 1]), (5, [0,
    1]), (1, [0, 1]), (2, [0, 1]), (3, [0]), (9, [1]), (8, [0]), (10, [1]), (11, [0]), (9, [0]),
    (10, [0]), (11, [0, 0]), (9, [0, 1]), (9, [0, 0]), (8, [0, 0]), (10, [0, 0]), (10, [0, 1]),
    (13, [1]), (12, [1]), (14, [1]), (13, [0, 0]), (12, [0, 0]), (14, [0, 0]), (15, [1]), (6, [
    1, 0]), (6, [0]), (6, [0, 0, 0]), (6, [0, 1]), (7, [1, 0]), (7, [0]), (12, [1, 0]), (12, [0
    ]), (15, [0]), (13, [1, 0]), (13, [0]), (14, [1, 0]), (14, [0]), (13, [0, 0, 0]), (13, [0, 1
    ]), (12, [0, 0, 0]), (12, [0, 1]), (15, [0, 1]), (14, [0, 0, 0]), (14, [0, 1]), (16, []),
    (16, [0]), (17, []), (16, [0, 0, 0]), (16, [0, 0]), (17, [0, 0]), (17, [1, 0]), (17, [0])]

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 112) : Fin 18 × List (Fin 2) :=
  firstRoutes[i.val]!

/-- The base flag positions from which row routes begin. -/
def bases : Fin 18 → Fin 112 := ![blockIndex 0, blockIndex 4, blockIndex 5, blockIndex 8,
    blockIndex 9, blockIndex 10, blockIndex 22, blockIndex 24, blockIndex 37, blockIndex 38,
    blockIndex 39, blockIndex 41, blockIndex 49, blockIndex 50, blockIndex 51, blockIndex 55,
    blockIndex 104, blockIndex 106]

/-- The validity condition for the first step of the route at this flag. -/
abbrev firstOK (i : Fin 112) : Prop :=
  (run actions (firstRoute i).2 (i, i)).1.val = (bases (firstRoute i).1).val

theorem firstPart0 : ∀ i : Fin (indexSliceWidth 112 (0 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (0 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart1 : ∀ i : Fin (indexSliceWidth 112 (1 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (1 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart2 : ∀ i : Fin (indexSliceWidth 112 (2 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (2 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart3 : ∀ i : Fin (indexSliceWidth 112 (3 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (3 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart4 : ∀ i : Fin (indexSliceWidth 112 (4 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (4 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart5 : ∀ i : Fin (indexSliceWidth 112 (5 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (5 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart6 : ∀ i : Fin (indexSliceWidth 112 (6 : Fin ((112 + 15) / 16))),
    firstOK (indexFromSlice (6 : Fin ((112 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel

theorem firstAll : ∀ i : Fin 112, firstOK i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstPart0
  · exact firstPart1
  · exact firstPart2
  · exact firstPart3
  · exact firstPart4
  · exact firstPart5
  · exact firstPart6

/-- The cell routes for the selected base flag positions. -/
def routeRows : Fin 18 → Array (Route 2) := ![RouteRow000, RouteRow004, RouteRow005,
    RouteRow008, RouteRow009, RouteRow010, RouteRow022, RouteRow024, RouteRow037, RouteRow038,
    RouteRow039, RouteRow041, RouteRow049, RouteRow050, RouteRow051, RouteRow055, RouteRow104,
    RouteRow106]

/-- The output serialization keys for a flag-pair cell on a base row. -/
def rowKeys (a : Fin 18) (j : Fin 112) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative
    ((routeRows a)[j.val]?.getD default)).keys

theorem rowKeys_eq (a : Fin 18) (j : Fin 112) :
    gluing (present := flagsPresent) (bases a, j) = some (rowKeys a j) := by
  fin_cases a
  · exact RouteRow000Valid j
  · exact RouteRow004Valid j
  · exact RouteRow005Valid j
  · exact RouteRow008Valid j
  · exact RouteRow009Valid j
  · exact RouteRow010Valid j
  · exact RouteRow022Valid j
  · exact RouteRow024Valid j
  · exact RouteRow037Valid j
  · exact RouteRow038Valid j
  · exact RouteRow039Valid j
  · exact RouteRow041Valid j
  · exact RouteRow049Valid j
  · exact RouteRow050Valid j
  · exact RouteRow051Valid j
  · exact RouteRow055Valid j
  · exact RouteRow104Valid j
  · exact RouteRow106Valid j

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 112) : List PatternKey :=
  rowKeys (firstRoute i).1 (run actions (firstRoute i).2 (j, j)).2

theorem keys_eq (i j : Fin 112) (_h : i ≤ j) :
    gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  gluing_of_row actions (firstRoute i).2 i (bases (firstRoute i).1)
    (Fin.ext (firstAll i)) (rowKeys (firstRoute i).1) (rowKeys_eq (firstRoute i).1) j

end EN.Certificate.ReplayFlagActions.Block109
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block109 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block109



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block109.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block109.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block109.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block109.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block109.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block109.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block109.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block109.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block109.matrixQ (reflectUpperKeys keys)
    start count h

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


end EN.Certificate.ReplayVerifiedBlock.Block109
end
end
end
