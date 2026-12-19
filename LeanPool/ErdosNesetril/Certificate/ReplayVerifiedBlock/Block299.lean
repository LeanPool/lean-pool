/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock299.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block281.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block299Matrix

/-! Check gluing witnesses and assemble the verified table for block 299. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block299.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block299.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block299.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299



open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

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
    Representatives1024.representativesPart, Representatives1056.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block299
end
end

/- EN.Certificate.ReplayFlagActions.Block299.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 2, 0, 5, 6, 7, 8, 3, 4, 9, 24, 25, 26, 27, 22, 23, 28, 30,
    31, 29, 32, 33, 47, 48, 49, 50, 45, 46, 51, 53, 54, 52, 55, 56, 69, 70, 68, 71, 72, 74, 75,
    73, 76, 77, 78, 12, 13, 14, 15, 10, 11, 16, 18, 19, 17, 20, 21, 35, 36, 34, 38, 37, 40, 41,
    39, 42, 44, 43, 58, 59, 57, 61, 60, 63, 64, 62, 65, 67, 66, 80, 81, 79, 83, 84, 82, 86, 87,
    85, 88, 90, 91, 89, 93, 94, 92]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 95 (0 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (0 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 95 (1 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (1 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 95 (2 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (2 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 95 (3 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (3 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (3 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (3 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 95 (4 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (4 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (4 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (4 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 95 (5 : Fin ((95 + 15) / 16)))) :
    action0Check (indexFromSlice (5 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (5 : Fin ((95 + 15) / 16))),
      action0Check (indexFromSlice (5 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 95, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2
    · exact action0Part3
    · exact action0Part4
    · exact action0Part5

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11, 14, 15, 12, 13, 16, 17,
    19, 18, 20, 21, 45, 46, 49, 50, 47, 48, 51, 52, 54, 53, 55, 56, 57, 59, 58, 60, 61, 62, 64,
    63, 65, 66, 67, 22, 23, 26, 27, 24, 25, 28, 29, 31, 30, 32, 33, 34, 36, 35, 37, 38, 39, 41,
    40, 42, 43, 44, 68, 70, 69, 72, 71, 73, 75, 74, 76, 78, 77, 79, 81, 80, 82, 84, 83, 85, 87,
    86, 88, 89, 91, 90, 92, 94, 93]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 95 (0 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (0 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 95 (1 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (1 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 95 (2 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (2 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 95 (3 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (3 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (3 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (3 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part4 (i : Fin (indexSliceWidth 95 (4 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (4 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (4 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (4 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part5 (i : Fin (indexSliceWidth 95 (5 : Fin ((95 + 15) / 16)))) :
    action1Check (indexFromSlice (5 : Fin ((95 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 95 (5 : Fin ((95 + 15) / 16))),
      action1Check (indexFromSlice (5 : Fin ((95 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 95, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2
    · exact action1Part3
    · exact action1Part4
    · exact action1Part5

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block299
end

/- EN.Certificate.ReplayFlagActions.Block299.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299



open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction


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
  coordinates := #[(0, 0), (0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 9), (0, 10), (0, 11), (0,
    12), (0, 13), (0, 16), (0, 17), (0, 18), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0,
    25), (0, 26), (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 34), (0,
    35), (0, 36), (0, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := #[(0, 38), (0, 39), (0, 40), (0, 41), (0, 42), (0, 43), (0, 44), (0, 68), (0,
    69), (0, 71), (0, 73), (0, 74), (0, 76), (0, 77), (0, 79), (0, 80), (0, 82), (0, 83), (0,
    85), (0, 86), (0, 88), (0, 89), (0, 90), (0, 92), (0, 93), (3, 3), (3, 4), (3, 5), (3, 6),
    (3, 9), (3, 10), (3, 11)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(3, 12), (3, 13), (3, 16), (3, 17), (3, 18), (3, 20), (3, 21), (3, 22), (3,
    23), (3, 24), (3, 25), (3, 26), (3, 27), (3, 28), (3, 29), (3, 30), (3, 31), (3, 32), (3,
    33), (3, 34), (3, 35), (3, 36), (3, 37), (3, 38), (3, 39), (3, 40), (3, 41), (3, 42), (3,
    43), (3, 44), (3, 68), (3, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(3, 71), (3, 73), (3, 74), (3, 76), (3, 77), (3, 79), (3, 80), (3, 82), (3,
    83), (3, 85), (3, 86), (3, 88), (3, 89), (3, 90), (3, 92), (3, 93), (4, 4), (4, 5), (4, 6),
    (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 16), (4, 17), (4, 18), (4, 20), (4, 21), (4,
    22), (4, 23), (4, 24)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(4, 25), (4, 26), (4, 27), (4, 28), (4, 29), (4, 30), (4, 31), (4, 32), (4,
    33), (4, 34), (4, 35), (4, 36), (4, 37), (4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4,
    43), (4, 44), (4, 68), (4, 69), (4, 71), (4, 73), (4, 74), (4, 76), (4, 77), (4, 79), (4,
    80), (4, 82), (4, 83), (4, 85)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(4, 86), (4, 88), (4, 89), (4, 90), (4, 92), (4, 93), (9, 9), (9, 10), (9,
    11), (9, 12), (9, 13), (9, 16), (9, 17), (9, 18), (9, 20), (9, 21), (9, 34), (9, 36), (9,
    37), (9, 39), (9, 41), (9, 42), (9, 43), (9, 79), (9, 82), (9, 85), (9, 88), (9, 89), (9,
    92), (10, 10), (10, 11), (10, 12)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(10, 13), (10, 16), (10, 17), (10, 18), (10, 20), (10, 21), (10, 22), (10,
    23), (10, 24), (10, 25), (10, 26), (10, 27), (10, 28), (10, 29), (10, 30), (10, 31), (10,
    32), (10, 33), (10, 34), (10, 35), (10, 36), (10, 37), (10, 38), (10, 39), (10, 40), (10,
    41), (10, 42), (10, 43), (10, 44), (10, 68), (10, 69), (10, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(10, 73), (10, 74), (10, 76), (10, 77), (10, 79), (10, 80), (10, 82), (10,
    83), (10, 85), (10, 86), (10, 88), (10, 89), (10, 90), (10, 92), (10, 93), (11, 11), (11,
    12), (11, 13), (11, 16), (11, 17), (11, 18), (11, 20), (11, 21), (11, 22), (11, 23), (11,
    24), (11, 25), (11, 26), (11, 27), (11, 28), (11, 29), (11, 30)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(11, 31), (11, 32), (11, 33), (11, 34), (11, 35), (11, 36), (11, 37), (11,
    38), (11, 39), (11, 40), (11, 41), (11, 42), (11, 43), (11, 44), (11, 68), (11, 69), (11,
    71), (11, 73), (11, 74), (11, 76), (11, 77), (11, 79), (11, 80), (11, 82), (11, 83), (11,
    85), (11, 86), (11, 88), (11, 89), (11, 90), (11, 92), (11, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(12, 12), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12,
    19), (12, 20), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12,
    28), (12, 29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12,
    37), (12, 38), (12, 39), (12, 40), (12, 41), (12, 42), (12, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(12, 44), (12, 45), (12, 46), (12, 47), (12, 48), (12, 49), (12, 50), (12,
    51), (12, 52), (12, 53), (12, 54), (12, 55), (12, 56), (12, 57), (12, 58), (12, 59), (12,
    60), (12, 61), (12, 62), (12, 63), (12, 64), (12, 65), (12, 66), (12, 67), (12, 68), (12,
    69), (12, 70), (12, 71), (12, 72), (12, 73), (12, 74), (12, 75)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(12, 76), (12, 77), (12, 78), (12, 79), (12, 80), (12, 81), (12, 82), (12,
    83), (12, 84), (12, 85), (12, 86), (12, 87), (12, 88), (12, 89), (12, 90), (12, 91), (12,
    92), (12, 93), (12, 94), (13, 13), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13,
    19), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(13, 26), (13, 27), (13, 28), (13, 29), (13, 30), (13, 31), (13, 32), (13,
    33), (13, 34), (13, 35), (13, 36), (13, 37), (13, 38), (13, 39), (13, 40), (13, 41), (13,
    42), (13, 43), (13, 44), (13, 45), (13, 46), (13, 47), (13, 48), (13, 49), (13, 50), (13,
    51), (13, 52), (13, 53), (13, 54), (13, 55), (13, 56), (13, 57)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(13, 58), (13, 59), (13, 60), (13, 61), (13, 62), (13, 63), (13, 64), (13,
    65), (13, 66), (13, 67), (13, 68), (13, 69), (13, 70), (13, 71), (13, 72), (13, 73), (13,
    74), (13, 75), (13, 76), (13, 77), (13, 78), (13, 79), (13, 80), (13, 81), (13, 82), (13,
    83), (13, 84), (13, 85), (13, 86), (13, 87), (13, 88), (13, 89)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(13, 90), (13, 91), (13, 92), (13, 93), (13, 94), (16, 16), (16, 17), (16,
    18), (16, 20), (16, 21), (16, 22), (16, 23), (16, 24), (16, 25), (16, 26), (16, 27), (16,
    28), (16, 29), (16, 30), (16, 31), (16, 32), (16, 33), (16, 34), (16, 35), (16, 36), (16,
    37), (16, 38), (16, 39), (16, 40), (16, 41), (16, 42), (16, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(16, 44), (16, 68), (16, 69), (16, 71), (16, 73), (16, 74), (16, 76), (16,
    77), (16, 79), (16, 80), (16, 82), (16, 83), (16, 85), (16, 86), (16, 88), (16, 89), (16,
    90), (16, 92), (16, 93), (17, 17), (17, 18), (17, 20), (17, 21), (17, 22), (17, 23), (17,
    24), (17, 25), (17, 26), (17, 27), (17, 28), (17, 29), (17, 30)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(17, 31), (17, 32), (17, 33), (17, 34), (17, 35), (17, 36), (17, 37), (17,
    38), (17, 39), (17, 40), (17, 41), (17, 42), (17, 43), (17, 44), (17, 68), (17, 69), (17,
    71), (17, 73), (17, 74), (17, 76), (17, 77), (17, 79), (17, 80), (17, 82), (17, 83), (17,
    85), (17, 86), (17, 88), (17, 89), (17, 90), (17, 92), (17, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(18, 18), (18, 19), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18,
    25), (18, 26), (18, 27), (18, 28), (18, 29), (18, 30), (18, 31), (18, 32), (18, 33), (18,
    34), (18, 35), (18, 36), (18, 37), (18, 38), (18, 39), (18, 40), (18, 41), (18, 42), (18,
    43), (18, 44), (18, 45), (18, 46), (18, 47), (18, 48), (18, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(18, 50), (18, 51), (18, 52), (18, 53), (18, 54), (18, 55), (18, 56), (18,
    57), (18, 58), (18, 59), (18, 60), (18, 61), (18, 62), (18, 63), (18, 64), (18, 65), (18,
    66), (18, 67), (18, 68), (18, 69), (18, 70), (18, 71), (18, 72), (18, 73), (18, 74), (18,
    75), (18, 76), (18, 77), (18, 78), (18, 79), (18, 80), (18, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(18, 82), (18, 83), (18, 84), (18, 85), (18, 86), (18, 87), (18, 88), (18,
    89), (18, 90), (18, 91), (18, 92), (18, 93), (18, 94), (20, 20), (20, 21), (20, 22), (20,
    23), (20, 24), (20, 25), (20, 26), (20, 27), (20, 28), (20, 29), (20, 30), (20, 31), (20,
    32), (20, 33), (20, 34), (20, 35), (20, 36), (20, 37), (20, 38)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(20, 39), (20, 40), (20, 41), (20, 42), (20, 43), (20, 44), (20, 68), (20,
    69), (20, 71), (20, 73), (20, 74), (20, 76), (20, 77), (20, 79), (20, 80), (20, 82), (20,
    83), (20, 85), (20, 86), (20, 88), (20, 89), (20, 90), (20, 92), (20, 93), (21, 21), (21,
    22), (21, 23), (21, 24), (21, 25), (21, 26), (21, 27), (21, 28)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(21, 29), (21, 30), (21, 31), (21, 32), (21, 33), (21, 34), (21, 35), (21,
    36), (21, 37), (21, 38), (21, 39), (21, 40), (21, 41), (21, 42), (21, 43), (21, 44), (21,
    68), (21, 69), (21, 71), (21, 73), (21, 74), (21, 76), (21, 77), (21, 79), (21, 80), (21,
    82), (21, 83), (21, 85), (21, 86), (21, 88), (21, 89), (21, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(21, 92), (21, 93), (22, 24), (22, 25), (23, 24), (23, 25), (29, 30), (34,
    34), (34, 35), (34, 36), (34, 37), (34, 38), (34, 39), (34, 40), (34, 41), (34, 42), (34,
    43), (34, 44), (34, 45), (34, 46), (34, 47), (34, 48), (34, 49), (34, 50), (34, 51), (34,
    52), (34, 53), (34, 54), (34, 55), (34, 56), (34, 57), (34, 58)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(34, 59), (34, 60), (34, 61), (34, 62), (34, 63), (34, 64), (34, 65), (34,
    66), (34, 67), (34, 68), (34, 69), (34, 70), (34, 71), (34, 72), (34, 73), (34, 74), (34,
    75), (34, 76), (34, 77), (34, 78), (34, 79), (34, 80), (34, 81), (34, 82), (34, 83), (34,
    84), (34, 85), (34, 86), (34, 87), (34, 88), (34, 89), (34, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(34, 91), (34, 92), (34, 93), (34, 94), (36, 36), (36, 37), (36, 39), (36,
    41), (36, 42), (36, 43), (36, 45), (36, 46), (36, 49), (36, 50), (36, 51), (36, 52), (36,
    54), (36, 55), (36, 56), (36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36, 62), (36,
    63), (36, 64), (36, 65), (36, 66), (36, 67), (36, 79), (36, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(36, 82), (36, 84), (36, 85), (36, 87), (36, 88), (36, 89), (36, 91), (36,
    92), (36, 94), (37, 37), (37, 38), (37, 39), (37, 40), (37, 41), (37, 42), (37, 43), (37,
    44), (37, 45), (37, 46), (37, 47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37,
    53), (37, 54), (37, 55), (37, 56), (37, 57), (37, 58), (37, 59)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(37, 60), (37, 61), (37, 62), (37, 63), (37, 64), (37, 65), (37, 66), (37,
    67), (37, 68), (37, 69), (37, 70), (37, 71), (37, 72), (37, 73), (37, 74), (37, 75), (37,
    76), (37, 77), (37, 78), (37, 79), (37, 80), (37, 81), (37, 82), (37, 83), (37, 84), (37,
    85), (37, 86), (37, 87), (37, 88), (37, 89), (37, 90), (37, 91)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(37, 92), (37, 93), (37, 94), (39, 39), (39, 40), (39, 41), (39, 42), (39,
    43), (39, 44), (39, 45), (39, 46), (39, 47), (39, 48), (39, 49), (39, 50), (39, 51), (39,
    52), (39, 53), (39, 54), (39, 55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39,
    61), (39, 62), (39, 63), (39, 64), (39, 65), (39, 66), (39, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(39, 68), (39, 69), (39, 70), (39, 71), (39, 72), (39, 73), (39, 74), (39,
    75), (39, 76), (39, 77), (39, 78), (39, 79), (39, 80), (39, 81), (39, 82), (39, 83), (39,
    84), (39, 85), (39, 86), (39, 87), (39, 88), (39, 89), (39, 90), (39, 91), (39, 92), (39,
    93), (39, 94), (41, 41), (41, 42), (41, 43), (41, 45), (41, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(41, 49), (41, 50), (41, 51), (41, 52), (41, 54), (41, 55), (41, 56), (41,
    57), (41, 58), (41, 59), (41, 60), (41, 61), (41, 62), (41, 63), (41, 64), (41, 65), (41,
    66), (41, 67), (41, 79), (41, 81), (41, 82), (41, 84), (41, 85), (41, 87), (41, 88), (41,
    89), (41, 91), (41, 92), (41, 94), (42, 42), (42, 43), (42, 45)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(42, 46), (42, 49), (42, 50), (42, 51), (42, 52), (42, 54), (42, 55), (42,
    56), (42, 57), (42, 58), (42, 59), (42, 60), (42, 61), (42, 62), (42, 63), (42, 64), (42,
    65), (42, 66), (42, 67), (42, 79), (42, 81), (42, 82), (42, 84), (42, 85), (42, 87), (42,
    88), (42, 89), (42, 91), (42, 92), (42, 94), (43, 43), (43, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(43, 45), (43, 46), (43, 47), (43, 48), (43, 49), (43, 50), (43, 51), (43,
    52), (43, 53), (43, 54), (43, 55), (43, 56), (43, 57), (43, 58), (43, 59), (43, 60), (43,
    61), (43, 62), (43, 63), (43, 64), (43, 65), (43, 66), (43, 67), (43, 68), (43, 69), (43,
    70), (43, 71), (43, 72), (43, 73), (43, 74), (43, 75), (43, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := #[(43, 77), (43, 78), (43, 79), (43, 80), (43, 81), (43, 82), (43, 83), (43,
    84), (43, 85), (43, 86), (43, 87), (43, 88), (43, 89), (43, 90), (43, 91), (43, 92), (43,
    93), (43, 94), (58, 59), (63, 64), (79, 79), (79, 80), (79, 82), (79, 83), (79, 85), (79,
    86), (79, 88), (79, 89), (79, 90), (79, 92), (79, 93), (82, 82)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := #[(82, 83), (82, 85), (82, 86), (82, 88), (82, 89), (82, 90), (82, 92), (82,
    93), (85, 85), (85, 86), (85, 88), (85, 89), (85, 90), (85, 92), (85, 93), (88, 88), (88,
    89), (88, 92), (89, 89), (89, 90), (89, 92), (89, 93), (92, 92), (92, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992, page1024, page1056]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "110918676506046387485909440700999747103786601549431651183813492196256\
    1274801485710284523986772648818695926712487806642910538632618101364637895083087961792837\
    01583574174299266957669371253696250662355201")
    ,
    (certificateNumeral% "112114620510532728941881888322741220384359859413675237205481871579696\
    7143572113023942743022606822075154358966618730894127476541984255435993511453511346541812\
    38935606094057857572099877627658626805022976")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 95),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block299
end
end
end

/- EN.Certificate.ReplayFlagActions.Block299.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:1;2:;3:;4:;5:;4:1;5:1;6:;7:;8:;9:;10:;\
    9:1;10:1;11:;12:;13:;13:1;14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;\
    31:;32:;33:;34:;35:;36:;37:;38:;16:1;17:1;20:1;21:1;18:1;19:1;22:1;23:1;25:1;24:1;26:1;27:1;28\
    :1;30:1;29:1;31:1;32:1;33:1;35:1;34:1;36:1;37:1;38:1;39:;40:;40:1;41:;41:1;42:;43:;43:1;44:;45\
    :;45:1;46:;47:;47:1;48:;49:;49:1;50:;51:;51:1;52:;53:;54:;54:1;55:;56:;56:1"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 95) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 95, RouteRow000Check j :=
  Scan000325.checkRow (w := 95) RouteRow000 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 95) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 95 := @Nat.sub_lt_sub_right j.val 95 0 h j.isLt
  let k : Fin 95 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "0:00;1:00;4:10;5:10;2:00;3:00;4:00;5:00;6:\
    00;18:10;19:10;16:10;17:10;20:10;21:10;22:10;24:10;23:10;25:10;26:10;27:10;9:10;10:10;7:00\
    \x3b8:00;9:00;10:00;11:00;13:10;12:00;13:00;14:00;15:00;29:10;28:10;30:10;32:10;31:10;34:1\
    0;33:10;35:10;36:10;38:10;37:10;20:00;21:00;16:00;17:00;18:00;19:00;22:00;25:00;23:00;24:0\
    0;26:00;27:00;40:10;39:00;40:00;41:10;41:00;43:10;42:00;43:00;44:00;45:10;45:00;30:00;28:0\
    0;29:00;31:00;32:00;35:00;33:00;34:00;36:00;37:00;38:00;47:10;46:00;47:00;49:10;48:00;49:0\
    0;51:10;50:00;51:00;52:00;54:10;53:00;54:00;56:10;55:00;56:00"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 94) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 94, RouteRow001Check j :=
  Scan000325.checkRow (w := 94) RouteRow001 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 95) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 94 := @Nat.sub_lt_sub_right j.val 95 1 h j.isLt
  let k : Fin 94 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 2) := doubleRoutes% "0:0;4:0;5:0;4:01;5:01;2:0;3:0;6:0;18:0;19:\
    0;20:0;21:0;16:0;17:0;22:0;24:0;25:0;23:0;26:0;27:0;20:01;21:01;18:01;19:01;16:01;17:01;22\
    :01;25:01;24:01;23:01;26:01;27:01;40:0;40:01;39:0;41:0;41:01;43:0;43:01;42:0;44:0;45:0;45:\
    01;9:0;10:0;9:01;10:01;7:0;8:0;11:0;13:0;13:01;12:0;14:0;15:0;29:0;30:0;28:0;32:0;31:0;34:\
    0;35:0;33:0;36:0;38:0;37:0;30:01;29:01;28:01;32:01;31:01;35:01;34:01;33:01;36:01;38:01;37:\
    01;47:0;47:01;46:0;49:0;49:01;48:0;51:0;51:01;50:0;52:0;54:0;54:01;53:0;56:0;56:01;55:0"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 93) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 93, RouteRow002Check j :=
  Scan000325.checkRow (w := 93) RouteRow002 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 95) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 93 := @Nat.sub_lt_sub_right j.val 95 2 h j.isLt
  let k : Fin 93 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "57:;58:;59:;60:;59:1;60:1;61:;62:;63:;64:;\
    65:;64:1;65:1;66:;67:;68:;68:1;69:;70:;71:;72:;73:;74:;75:;76:;77:;78:;79:;80:;81:;82:;83:\
    \x3b84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;71:1;72:1;75:1;76:1;73:1;74:1;77:1;78:1;80:1;7\
    9:1;81:1;82:1;83:1;85:1;84:1;86:1;87:1;88:1;90:1;89:1;91:1;92:1;93:1;94:;95:;95:1;96:;96:1\
    \x3b97:;98:;98:1;99:;100:;100:1;101:;102:;102:1;103:;104:;104:1;105:;106:;106:1;107:;108:;\
    109:;109:1;110:;111:;111:1"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 92) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 92, RouteRow003Check j :=
  Scan000325.checkRow (w := 92) RouteRow003 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 95) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 92 := @Nat.sub_lt_sub_right j.val 95 3 h j.isLt
  let k : Fin 92 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "112:;113:;114:;113:1;114:1;115:;116:;117:;\
    118:;119:;118:1;119:1;120:;121:;122:;122:1;123:;124:;125:;126:;127:;128:;129:;130:;131:;13\
    2:;133:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;125:1;126:1;\
    129:1;130:1;127:1;128:1;131:1;132:1;134:1;133:1;135:1;136:1;137:1;139:1;138:1;140:1;141:1;\
    142:1;144:1;143:1;145:1;146:1;147:1;148:;149:;149:1;150:;150:1;151:;152:;152:1;153:;154:;1\
    54:1;155:;156:;156:1;157:;158:;158:1;159:;160:;160:1;161:;162:;163:;163:1;164:;165:;165:1"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 91) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 91, RouteRow004Check j :=
  Scan000325.checkRow (w := 91) RouteRow004 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 95) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 91 := @Nat.sub_lt_sub_right j.val 95 4 h j.isLt
  let k : Fin 91 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "57:00;58:00;59:00;60:00;61:00;73:10;74:10;71:1\
    0;72:10;75:10;76:10;77:10;79:10;78:10;80:10;81:10;82:10;64:10;65:10;62:00;63:00;64:00;65:00;66\
    :00;68:10;67:00;68:00;69:00;70:00;84:10;83:10;85:10;87:10;86:10;89:10;88:10;90:10;91:10;93:10;\
    92:10;75:00;76:00;71:00;72:00;73:00;74:00;77:00;80:00;78:00;79:00;81:00;82:00;95:10;94:00;95:0\
    0;96:10;96:00;98:10;97:00;98:00;99:00;100:10;100:00;85:00;83:00;84:00;86:00;87:00;90:00;88:00;\
    89:00;91:00;92:00;93:00;102:10;101:00;102:00;104:10;103:00;104:00;106:10;105:00;106:00;107:00;\
    109:10;108:00;109:00;111:10;110:00;111:00"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 90) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 90, RouteRow005Check j :=
  Scan000325.checkRow (w := 90) RouteRow005 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 95) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 90 := @Nat.sub_lt_sub_right j.val 95 5 h j.isLt
  let k : Fin 90 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "112:00;113:00;114:00;115:00;127:10;128:10;\
    125:10;126:10;129:10;130:10;131:10;133:10;132:10;134:10;135:10;136:10;118:10;119:10;116:00\
    \x3b117:00;118:00;119:00;120:00;122:10;121:00;122:00;123:00;124:00;138:10;137:10;139:10;14\
    1:10;140:10;143:10;142:10;144:10;145:10;147:10;146:10;129:00;130:00;125:00;126:00;127:00;1\
    28:00;131:00;134:00;132:00;133:00;135:00;136:00;149:10;148:00;149:00;150:10;150:00;152:10;\
    151:00;152:00;153:00;154:10;154:00;139:00;137:00;138:00;140:00;141:00;144:00;142:00;143:00\
    \x3b145:00;146:00;147:00;156:10;155:00;156:00;158:10;157:00;158:00;160:10;159:00;160:00;16\
    1:00;163:10;162:00;163:00;165:10;164:00;165:00"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 89) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 89, RouteRow006Check j :=
  Scan000325.checkRow (w := 89) RouteRow006 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 95) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 89 := @Nat.sub_lt_sub_right j.val 95 6 h j.isLt
  let k : Fin 89 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "57:0;58:0;61:0;73:0;74:0;75:0;76:0;71:0;72\
    :0;77:0;79:0;80:0;78:0;81:0;82:0;75:01;76:01;73:01;74:01;71:01;72:01;77:01;80:01;79:01;78:\
    01;81:01;82:01;95:0;95:01;94:0;96:0;96:01;98:0;98:01;97:0;99:0;100:0;100:01;64:0;65:0;64:0\
    1;65:01;62:0;63:0;66:0;68:0;68:01;67:0;69:0;70:0;84:0;85:0;83:0;87:0;86:0;89:0;90:0;88:0;9\
    1:0;93:0;92:0;85:01;84:01;83:01;87:01;86:01;90:01;89:01;88:01;91:01;93:01;92:01;102:0;102:\
    01;101:0;104:0;104:01;103:0;106:0;106:01;105:0;107:0;109:0;109:01;108:0;111:0;111:01;110:0"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 88) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 88, RouteRow007Check j :=
  Scan000325.checkRow (w := 88) RouteRow007 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 95) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 88 := @Nat.sub_lt_sub_right j.val 95 7 h j.isLt
  let k : Fin 88 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "112:0;115:0;127:0;128:0;129:0;130:0;125:0;126:\
    0;131:0;133:0;134:0;132:0;135:0;136:0;129:01;130:01;127:01;128:01;125:01;126:01;131:01;134:01;\
    133:01;132:01;135:01;136:01;149:0;149:01;148:0;150:0;150:01;152:0;152:01;151:0;153:0;154:0;154\
    :01;118:0;119:0;118:01;119:01;116:0;117:0;120:0;122:0;122:01;121:0;123:0;124:0;138:0;139:0;137\
    :0;141:0;140:0;143:0;144:0;142:0;145:0;147:0;146:0;139:01;138:01;137:01;141:01;140:01;144:01;1\
    43:01;142:01;145:01;147:01;146:01;156:0;156:01;155:0;158:0;158:01;157:0;160:0;160:01;159:0;161\
    :0;163:0;163:01;162:0;165:0;165:01;164:0"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 87) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 87, RouteRow008Check j :=
  Scan000325.checkRow (w := 87) RouteRow008 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 95) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 87 := @Nat.sub_lt_sub_right j.val 95 8 h j.isLt
  let k : Fin 87 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "166:;167:;168:;169:;170:;169:1;170:1;171:;\
    172:;173:;173:1;174:;175:;169:10;170:10;167:00;168:00;169:00;170:00;171:00;173:10;172:00;1\
    73:00;174:00;175:00;176:;176:10;177:;178:;178:10;179:;179:10;180:;181:;182:;182:10;169:0;1\
    70:0;169:01;170:01;167:0;168:0;171:0;173:0;173:01;172:0;174:0;175:0;176:1;177:0;176:0;178:\
    1;178:0;179:1;180:0;179:0;181:0;182:1;182:0;177:00;176:00;176:01;178:00;178:01;180:00;179:\
    00;179:01;181:00;182:00;182:01;183:;183:00;183:0;184:;184:00;184:0;185:;185:00;185:0;186:;\
    187:;187:00;187:0;188:;188:00;188:0"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 86) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 86, RouteRow009Check j :=
  Scan000325.checkRow (w := 86) RouteRow009 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 95) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 86 := @Nat.sub_lt_sub_right j.val 95 9 h j.isLt
  let k : Fin 86 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "189:;190:;191:;192:;191:1;192:1;193:;194:;\
    195:;195:1;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;209:;210:;211:\
    \x3b212:;213:;214:;215:;216:;217:;218:;219:;220:;198:1;199:1;202:1;203:1;200:1;201:1;204:1\
    \x3b205:1;207:1;206:1;208:1;209:1;210:1;212:1;211:1;213:1;214:1;215:1;217:1;216:1;218:1;21\
    9:1;220:1;221:;222:;222:1;223:;223:1;224:;225:;225:1;226:;227:;227:1;228:;229:;229:1;230:;\
    231:;231:1;232:;233:;233:1;234:;235:;236:;236:1;237:;238:;238:1"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 85) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 85, RouteRow010Check j :=
  Scan000325.checkRow (w := 85) RouteRow010 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 95) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 85 := @Nat.sub_lt_sub_right j.val 95 10 h j.isLt
  let k : Fin 85 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "239:;240:;241:;240:1;241:1;242:;243:;244:;\
    244:1;245:;246:;247:;248:;249:;250:;251:;252:;253:;254:;255:;256:;257:;258:;259:;260:;261:\
    \x3b262:;263:;264:;265:;266:;267:;268:;269:;247:1;248:1;251:1;252:1;249:1;250:1;253:1;254:\
    1;256:1;255:1;257:1;258:1;259:1;261:1;260:1;262:1;263:1;264:1;266:1;265:1;267:1;268:1;269:\
    1;270:;271:;271:1;272:;272:1;273:;274:;274:1;275:;276:;276:1;277:;278:;278:1;279:;280:;280\
    :1;281:;282:;282:1;283:;284:;285:;285:1;286:;287:;287:1"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 84) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 84, RouteRow011Check j :=
  Scan000325.checkRow (w := 84) RouteRow011 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 95) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 84 := @Nat.sub_lt_sub_right j.val 95 11 h j.isLt
  let k : Fin 84 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "288:;289:;290:;291:;292:;293:;294:;295:;29\
    6:;297:;298:;299:;300:;301:;302:;303:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;31\
    4:;315:;316:;317:;318:;319:;320:;321:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;33\
    2:;333:;334:;335:;336:;337:;338:;339:;340:;341:;342:;343:;344:;345:;346:;347:;348:;349:;35\
    0:;351:;352:;353:;354:;355:;356:;357:;358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;36\
    8:;369:;370:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 83) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 83, RouteRow012Check j :=
  Scan000325.checkRow (w := 83) RouteRow012 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 95) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 83 := @Nat.sub_lt_sub_right j.val 95 12 h j.isLt
  let k : Fin 83 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "371:;372:;373:;374:;375:;376:;377:;378:;37\
    9:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;394:;395:;396:;39\
    7:;398:;399:;400:;401:;402:;403:;404:;405:;406:;407:;408:;409:;410:;411:;412:;413:;414:;41\
    5:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;43\
    3:;434:;435:;436:;437:;438:;439:;440:;441:;442:;443:;444:;445:;446:;447:;448:;449:;450:;45\
    1:;452:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 82) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 82, RouteRow013Check j :=
  Scan000325.checkRow (w := 82) RouteRow013 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 95) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 82 := @Nat.sub_lt_sub_right j.val 95 13 h j.isLt
  let k : Fin 82 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "288:1;289:1;292:1;293:1;295:1;294:1;296:1;297:\
    1;321:1;322:1;325:1;326:1;323:1;324:1;327:1;328:1;330:1;329:1;331:1;332:1;333:1;335:1;334:1;33\
    6:1;337:1;338:1;340:1;339:1;341:1;342:1;343:1;298:1;299:1;302:1;303:1;300:1;301:1;304:1;305:1;\
    307:1;306:1;308:1;309:1;310:1;312:1;311:1;313:1;314:1;315:1;317:1;316:1;318:1;319:1;320:1;344:\
    1;346:1;345:1;348:1;347:1;349:1;351:1;350:1;352:1;354:1;353:1;355:1;357:1;356:1;358:1;360:1;35\
    9:1;361:1;363:1;362:1;364:1;365:1;367:1;366:1;368:1;370:1;369:1"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 81) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 81, RouteRow014Check j :=
  Scan000325.checkRow (w := 81) RouteRow014 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 95) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 81 := @Nat.sub_lt_sub_right j.val 95 14 h j.isLt
  let k : Fin 81 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "371:1;374:1;375:1;377:1;376:1;378:1;379:1;403:\
    1;404:1;407:1;408:1;405:1;406:1;409:1;410:1;412:1;411:1;413:1;414:1;415:1;417:1;416:1;418:1;41\
    9:1;420:1;422:1;421:1;423:1;424:1;425:1;380:1;381:1;384:1;385:1;382:1;383:1;386:1;387:1;389:1;\
    388:1;390:1;391:1;392:1;394:1;393:1;395:1;396:1;397:1;399:1;398:1;400:1;401:1;402:1;426:1;428:\
    1;427:1;430:1;429:1;431:1;433:1;432:1;434:1;436:1;435:1;437:1;439:1;438:1;440:1;442:1;441:1;44\
    3:1;445:1;444:1;446:1;447:1;449:1;448:1;450:1;452:1;451:1"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 80) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 80, RouteRow015Check j :=
  Scan000325.checkRow (w := 80) RouteRow015 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 95) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 80 := @Nat.sub_lt_sub_right j.val 95 15 h j.isLt
  let k : Fin 80 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "453:;454:;455:;455:1;456:;457:;458:;459:;4\
    60:;461:;462:;463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;474:;475:;476:;477:;4\
    78:;479:;480:;458:1;459:1;462:1;463:1;460:1;461:1;464:1;465:1;467:1;466:1;468:1;469:1;470:\
    1;472:1;471:1;473:1;474:1;475:1;477:1;476:1;478:1;479:1;480:1;481:;482:;482:1;483:;483:1;4\
    84:;485:;485:1;486:;487:;487:1;488:;489:;489:1;490:;491:;491:1;492:;493:;493:1;494:;495:;4\
    96:;496:1;497:;498:;498:1"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 79) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 79, RouteRow016Check j :=
  Scan000325.checkRow (w := 79) RouteRow016 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 95) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 79 := @Nat.sub_lt_sub_right j.val 95 16 h j.isLt
  let k : Fin 79 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "499:;500:;500:1;501:;502:;503:;504:;505:;5\
    06:;507:;508:;509:;510:;511:;512:;513:;514:;515:;516:;517:;518:;519:;520:;521:;522:;523:;5\
    24:;525:;503:1;504:1;507:1;508:1;505:1;506:1;509:1;510:1;512:1;511:1;513:1;514:1;515:1;517\
    :1;516:1;518:1;519:1;520:1;522:1;521:1;523:1;524:1;525:1;526:;527:;527:1;528:;528:1;529:;5\
    30:;530:1;531:;532:;532:1;533:;534:;534:1;535:;536:;536:1;537:;538:;538:1;539:;540:;541:;5\
    41:1;542:;543:;543:1"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 78) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 78, RouteRow017Check j :=
  Scan000325.checkRow (w := 78) RouteRow017 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 95) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 78 := @Nat.sub_lt_sub_right j.val 95 17 h j.isLt
  let k : Fin 78 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "544:;545:;546:;547:;548:;549:;550:;551:;55\
    2:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;567:;568:;569:;57\
    0:;571:;572:;573:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;58\
    8:;589:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;602:;603:;604:;605:;60\
    6:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;619:;620:"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 77) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 77, RouteRow018Check j :=
  Scan000325.checkRow (w := 77) RouteRow018 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 95) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 77 := @Nat.sub_lt_sub_right j.val 95 18 h j.isLt
  let k : Fin 77 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "544:1;546:1;547:1;571:1;572:1;575:1;576:1;573:\
    1;574:1;577:1;578:1;580:1;579:1;581:1;582:1;583:1;585:1;584:1;586:1;587:1;588:1;590:1;589:1;59\
    1:1;592:1;593:1;548:1;549:1;552:1;553:1;550:1;551:1;554:1;555:1;557:1;556:1;558:1;559:1;560:1;\
    562:1;561:1;563:1;564:1;565:1;567:1;566:1;568:1;569:1;570:1;594:1;596:1;595:1;598:1;597:1;599:\
    1;601:1;600:1;602:1;604:1;603:1;605:1;607:1;606:1;608:1;610:1;609:1;611:1;613:1;612:1;614:1;61\
    5:1;617:1;616:1;618:1;620:1;619:1"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 76) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 76, RouteRow019Check j :=
  Scan000325.checkRow (w := 76) RouteRow019 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 95) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 76 := @Nat.sub_lt_sub_right j.val 95 19 h j.isLt
  let k : Fin 76 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "621:;622:;623:;624:;625:;626:;627:;628:;629:;6\
    30:;631:;632:;633:;634:;635:;636:;637:;638:;639:;640:;641:;642:;643:;644:;645:;623:1;624:1;627\
    :1;628:1;625:1;626:1;629:1;630:1;632:1;631:1;633:1;634:1;635:1;637:1;636:1;638:1;639:1;640:1;6\
    42:1;641:1;643:1;644:1;645:1;646:;647:;647:1;648:;648:1;649:;650:;650:1;651:;652:;652:1;653:;6\
    54:;654:1;655:;656:;656:1;657:;658:;658:1;659:;660:;661:;661:1;662:;663:;663:1"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 75) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 75, RouteRow020Check j :=
  Scan000325.checkRow (w := 75) RouteRow020 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 95) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 75 := @Nat.sub_lt_sub_right j.val 95 20 h j.isLt
  let k : Fin 75 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "664:;665:;666:;667:;668:;669:;670:;671:;672:;6\
    73:;674:;675:;676:;677:;678:;679:;680:;681:;682:;683:;684:;685:;686:;687:;665:1;666:1;669:1;67\
    0:1;667:1;668:1;671:1;672:1;674:1;673:1;675:1;676:1;677:1;679:1;678:1;680:1;681:1;682:1;684:1;\
    683:1;685:1;686:1;687:1;688:;689:;689:1;690:;690:1;691:;692:;692:1;693:;694:;694:1;695:;696:;6\
    96:1;697:;698:;698:1;699:;700:;700:1;701:;702:;703:;703:1;704:;705:;705:1"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 74) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 74, RouteRow021Check j :=
  Scan000325.checkRow (w := 74) RouteRow021 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 95) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 74 := @Nat.sub_lt_sub_right j.val 95 21 h j.isLt
  let k : Fin 74 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "288:10;289:10;706:;707:;290:10;291:10;292:\
    10;294:10;293:10;295:10;296:10;297:10;311:10;310:10;312:10;314:10;313:10;316:10;315:10;317\
    :10;318:10;320:10;319:10;323:10;324:10;321:10;322:10;325:10;326:10;327:10;329:10;328:10;33\
    0:10;331:10;332:10;345:10;344:10;346:10;347:10;348:10;350:10;349:10;351:10;352:10;353:10;3\
    54:10;334:10;333:10;335:10;336:10;337:10;339:10;338:10;340:10;341:10;342:10;343:10;356:10;\
    355:10;357:10;359:10;358:10;360:10;362:10;361:10;363:10;364:10;366:10;365:10;367:10;369:10\
    \x3b368:10;370:10"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 73) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 73, RouteRow022Check j :=
  Scan000325.checkRow (w := 73) RouteRow022 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 95) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 73 := @Nat.sub_lt_sub_right j.val 95 22 h j.isLt
  let k : Fin 73 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "371:10;708:;709:;372:10;373:10;374:10;376:\
    10;375:10;377:10;378:10;379:10;393:10;392:10;394:10;396:10;395:10;398:10;397:10;399:10;400\
    :10;402:10;401:10;405:10;406:10;403:10;404:10;407:10;408:10;409:10;411:10;410:10;412:10;41\
    3:10;414:10;427:10;426:10;428:10;429:10;430:10;432:10;431:10;433:10;434:10;435:10;436:10;4\
    16:10;415:10;417:10;418:10;419:10;421:10;420:10;422:10;423:10;424:10;425:10;438:10;437:10;\
    439:10;441:10;440:10;442:10;444:10;443:10;445:10;446:10;448:10;447:10;449:10;451:10;450:10\
    \x3b452:10"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 72) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 72, RouteRow023Check j :=
  Scan000325.checkRow (w := 72) RouteRow023 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 95) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 72 := @Nat.sub_lt_sub_right j.val 95 23 h j.isLt
  let k : Fin 72 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "189:00;190:00;191:00;192:00;193:00;195:10;\
    194:00;195:00;196:00;197:00;211:10;210:10;212:10;214:10;213:10;216:10;215:10;217:10;218:10\
    \x3b220:10;219:10;202:00;203:00;198:00;199:00;200:00;201:00;204:00;207:00;205:00;206:00;20\
    8:00;209:00;222:10;221:00;222:00;223:10;223:00;225:10;224:00;225:00;226:00;227:10;227:00;2\
    12:00;210:00;211:00;213:00;214:00;217:00;215:00;216:00;218:00;219:00;220:00;229:10;228:00;\
    229:00;231:10;230:00;231:00;233:10;232:00;233:00;234:00;236:10;235:00;236:00;238:10;237:00\
    \x3b238:00"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 71) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 71, RouteRow024Check j :=
  Scan000325.checkRow (w := 71) RouteRow024 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 95) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 71 := @Nat.sub_lt_sub_right j.val 95 24 h j.isLt
  let k : Fin 71 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "239:00;240:00;241:00;242:00;244:10;243:00;\
    244:00;245:00;246:00;260:10;259:10;261:10;263:10;262:10;265:10;264:10;266:10;267:10;269:10\
    \x3b268:10;251:00;252:00;247:00;248:00;249:00;250:00;253:00;256:00;254:00;255:00;257:00;25\
    8:00;271:10;270:00;271:00;272:10;272:00;274:10;273:00;274:00;275:00;276:10;276:00;261:00;2\
    59:00;260:00;262:00;263:00;266:00;264:00;265:00;267:00;268:00;269:00;278:10;277:00;278:00;\
    280:10;279:00;280:00;282:10;281:00;282:00;283:00;285:10;284:00;285:00;287:10;286:00;287:00"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 70) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 70, RouteRow025Check j :=
  Scan000325.checkRow (w := 70) RouteRow025 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 95) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 70 := @Nat.sub_lt_sub_right j.val 95 25 h j.isLt
  let k : Fin 70 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "288:00;289:00;292:00;295:00;293:00;294:00;\
    296:00;297:00;335:00;333:00;334:00;337:00;336:00;340:00;338:00;339:00;341:00;343:00;342:00\
    \x3b302:00;303:00;298:00;299:00;300:00;301:00;304:00;307:00;305:00;306:00;308:00;309:00;34\
    6:00;344:00;345:00;348:00;347:00;351:00;349:00;350:00;352:00;354:00;353:00;312:00;310:00;3\
    11:00;313:00;314:00;317:00;315:00;316:00;318:00;319:00;320:00;357:00;355:00;356:00;360:00;\
    358:00;359:00;363:00;361:00;362:00;364:00;367:00;365:00;366:00;370:00;368:00;369:00"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 69) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 69, RouteRow026Check j :=
  Scan000325.checkRow (w := 69) RouteRow026 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 95) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 69 := @Nat.sub_lt_sub_right j.val 95 26 h j.isLt
  let k : Fin 69 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "371:00;374:00;377:00;375:00;376:00;378:00;\
    379:00;417:00;415:00;416:00;419:00;418:00;422:00;420:00;421:00;423:00;425:00;424:00;384:00\
    \x3b385:00;380:00;381:00;382:00;383:00;386:00;389:00;387:00;388:00;390:00;391:00;428:00;42\
    6:00;427:00;430:00;429:00;433:00;431:00;432:00;434:00;436:00;435:00;394:00;392:00;393:00;3\
    95:00;396:00;399:00;397:00;398:00;400:00;401:00;402:00;439:00;437:00;438:00;442:00;440:00;\
    441:00;445:00;443:00;444:00;446:00;449:00;447:00;448:00;452:00;450:00;451:00"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 68) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 68, RouteRow027Check j :=
  Scan000325.checkRow (w := 68) RouteRow027 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 95) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 68 := @Nat.sub_lt_sub_right j.val 95 27 h j.isLt
  let k : Fin 68 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "453:00;455:10;454:00;455:00;456:00;457:00;\
    471:10;470:10;472:10;474:10;473:10;476:10;475:10;477:10;478:10;480:10;479:10;462:00;463:00\
    \x3b458:00;459:00;460:00;461:00;464:00;467:00;465:00;466:00;468:00;469:00;482:10;481:00;48\
    2:00;483:10;483:00;485:10;484:00;485:00;486:00;487:10;487:00;472:00;470:00;471:00;473:00;4\
    74:00;477:00;475:00;476:00;478:00;479:00;480:00;489:10;488:00;489:00;491:10;490:00;491:00;\
    493:10;492:00;493:00;494:00;496:10;495:00;496:00;498:10;497:00;498:00"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 67) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 67, RouteRow028Check j :=
  Scan000325.checkRow (w := 67) RouteRow028 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 95) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 67 := @Nat.sub_lt_sub_right j.val 95 28 h j.isLt
  let k : Fin 67 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "544:10;710:;545:10;546:10;547:10;561:10;56\
    0:10;562:10;564:10;563:10;566:10;565:10;567:10;568:10;570:10;569:10;573:10;574:10;571:10;5\
    72:10;575:10;576:10;577:10;579:10;578:10;580:10;581:10;582:10;595:10;594:10;596:10;597:10;\
    598:10;600:10;599:10;601:10;602:10;603:10;604:10;584:10;583:10;585:10;586:10;587:10;589:10\
    \x3b588:10;590:10;591:10;592:10;593:10;606:10;605:10;607:10;609:10;608:10;610:10;612:10;61\
    1:10;613:10;614:10;616:10;615:10;617:10;619:10;618:10;620:10"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 66) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 66, RouteRow029Check j :=
  Scan000325.checkRow (w := 66) RouteRow029 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 95) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 66 := @Nat.sub_lt_sub_right j.val 95 29 h j.isLt
  let k : Fin 66 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "499:00;500:00;501:00;502:00;516:10;515:10;\
    517:10;519:10;518:10;521:10;520:10;522:10;523:10;525:10;524:10;507:00;508:00;503:00;504:00\
    \x3b505:00;506:00;509:00;512:00;510:00;511:00;513:00;514:00;527:10;526:00;527:00;528:10;52\
    8:00;530:10;529:00;530:00;531:00;532:10;532:00;517:00;515:00;516:00;518:00;519:00;522:00;5\
    20:00;521:00;523:00;524:00;525:00;534:10;533:00;534:00;536:10;535:00;536:00;538:10;537:00;\
    538:00;539:00;541:10;540:00;541:00;543:10;542:00;543:00"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 65) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 65, RouteRow030Check j :=
  Scan000325.checkRow (w := 65) RouteRow030 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 95) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 65 := @Nat.sub_lt_sub_right j.val 95 30 h j.isLt
  let k : Fin 65 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "544:00;546:00;547:00;585:00;583:00;584:00;\
    587:00;586:00;590:00;588:00;589:00;591:00;593:00;592:00;552:00;553:00;548:00;549:00;550:00\
    \x3b551:00;554:00;557:00;555:00;556:00;558:00;559:00;596:00;594:00;595:00;598:00;597:00;60\
    1:00;599:00;600:00;602:00;604:00;603:00;562:00;560:00;561:00;563:00;564:00;567:00;565:00;5\
    66:00;568:00;569:00;570:00;607:00;605:00;606:00;610:00;608:00;609:00;613:00;611:00;612:00;\
    614:00;617:00;615:00;616:00;620:00;618:00;619:00"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 64) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 64, RouteRow031Check j :=
  Scan000325.checkRow (w := 64) RouteRow031 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 95) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 64 := @Nat.sub_lt_sub_right j.val 95 31 h j.isLt
  let k : Fin 64 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "621:00;622:00;636:10;635:10;637:10;639:10;\
    638:10;641:10;640:10;642:10;643:10;645:10;644:10;627:00;628:00;623:00;624:00;625:00;626:00\
    \x3b629:00;632:00;630:00;631:00;633:00;634:00;647:10;646:00;647:00;648:10;648:00;650:10;64\
    9:00;650:00;651:00;652:10;652:00;637:00;635:00;636:00;638:00;639:00;642:00;640:00;641:00;6\
    43:00;644:00;645:00;654:10;653:00;654:00;656:10;655:00;656:00;658:10;657:00;658:00;659:00;\
    661:10;660:00;661:00;663:10;662:00;663:00"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 63) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 63, RouteRow032Check j :=
  Scan000325.checkRow (w := 63) RouteRow032 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 95) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 63 := @Nat.sub_lt_sub_right j.val 95 32 h j.isLt
  let k : Fin 63 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "664:00;678:10;677:10;679:10;681:10;680:10;\
    683:10;682:10;684:10;685:10;687:10;686:10;669:00;670:00;665:00;666:00;667:00;668:00;671:00\
    \x3b674:00;672:00;673:00;675:00;676:00;689:10;688:00;689:00;690:10;690:00;692:10;691:00;69\
    2:00;693:00;694:10;694:00;679:00;677:00;678:00;680:00;681:00;684:00;682:00;683:00;685:00;6\
    86:00;687:00;696:10;695:00;696:00;698:10;697:00;698:00;700:10;699:00;700:00;701:00;703:10;\
    702:00;703:00;705:10;704:00;705:00"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 62) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 62, RouteRow033Check j :=
  Scan000325.checkRow (w := 62) RouteRow033 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 95) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 62 := @Nat.sub_lt_sub_right j.val 95 33 h j.isLt
  let k : Fin 62 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "711:;712:;713:;714:;715:;716:;717:;718:;71\
    9:;720:;721:;722:;723:;724:;725:;726:;727:;728:;729:;730:;731:;732:;733:;734:;735:;736:;73\
    7:;738:;739:;740:;741:;742:;743:;744:;745:;746:;747:;748:;749:;750:;751:;752:;753:;754:;75\
    5:;756:;757:;758:;759:;760:;761:;762:;763:;764:;765:;766:;767:;768:;769:;770:;771:"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 61) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 61, RouteRow034Check j :=
  Scan000325.checkRow (w := 61) RouteRow034 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 95) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 61 := @Nat.sub_lt_sub_right j.val 95 34 h j.isLt
  let k : Fin 61 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "711:10;713:10;715:10;714:10;717:10;716:10;\
    718:10;719:10;721:10;720:10;724:10;725:10;722:10;723:10;726:10;727:10;728:10;730:10;729:10\
    \x3b731:10;732:10;733:10;746:10;745:10;747:10;748:10;749:10;751:10;750:10;752:10;753:10;75\
    4:10;755:10;735:10;734:10;736:10;737:10;738:10;740:10;739:10;741:10;742:10;743:10;744:10;7\
    57:10;756:10;758:10;760:10;759:10;761:10;763:10;762:10;764:10;765:10;767:10;766:10;768:10;\
    770:10;769:10;771:10"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 60) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 60, RouteRow035Check j :=
  Scan000325.checkRow (w := 60) RouteRow035 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 95) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 60 := @Nat.sub_lt_sub_right j.val 95 35 h j.isLt
  let k : Fin 60 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "772:;773:;773:10;774:;774:10;775:;776:;777\
    :;777:10;778:;779:;778:10;779:10;780:;781:;782:;783:;783:10;784:;785:;786:;787:;788:;789:;\
    790:;791:;792:;793:;794:;795:;796:;797:;788:10;787:10;789:10;790:10;791:10;793:10;792:10;7\
    94:10;795:10;796:10;797:10;798:;798:10;799:;800:;800:10;801:;802:;802:10;803:;804:;805:;80\
    5:10;806:;807:;807:10;808:"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 59) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 59, RouteRow036Check j :=
  Scan000325.checkRow (w := 59) RouteRow036 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 95) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 59 := @Nat.sub_lt_sub_right j.val 95 36 h j.isLt
  let k : Fin 59 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "809:;810:;811:;812:;813:;814:;815:;816:;81\
    7:;818:;819:;820:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:;83\
    5:;836:;837:;838:;839:;840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;852:;85\
    3:;854:;855:;856:;857:;858:;859:;860:;861:;862:;863:;864:;865:;866:"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 58) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 58, RouteRow037Check j :=
  Scan000325.checkRow (w := 58) RouteRow037 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 95) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 58 := @Nat.sub_lt_sub_right j.val 95 37 h j.isLt
  let k : Fin 58 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "809:10;812:10;811:10;813:10;814:10;816:10;\
    815:10;819:10;820:10;817:10;818:10;821:10;822:10;823:10;825:10;824:10;826:10;827:10;828:10\
    \x3b841:10;840:10;842:10;843:10;844:10;846:10;845:10;847:10;848:10;849:10;850:10;830:10;82\
    9:10;831:10;832:10;833:10;835:10;834:10;836:10;837:10;838:10;839:10;852:10;851:10;853:10;8\
    55:10;854:10;856:10;858:10;857:10;859:10;860:10;862:10;861:10;863:10;865:10;864:10;866:10"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 57) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 57, RouteRow038Check j :=
  Scan000325.checkRow (w := 57) RouteRow038 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 95) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 57 := @Nat.sub_lt_sub_right j.val 95 38 h j.isLt
  let k : Fin 57 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "867:;868:;869:;870:;871:;872:;873:;874:;87\
    5:;876:;877:;878:;879:;880:;881:;882:;883:;884:;885:;886:;887:;888:;889:;890:;891:;892:;89\
    3:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;904:;905:;906:;907:;908:;909:;910:;91\
    1:;912:;913:;914:;915:;916:;917:;918:;919:;920:;921:;922:"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 56) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 56, RouteRow039Check j :=
  Scan000325.checkRow (w := 56) RouteRow039 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 95) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 56 := @Nat.sub_lt_sub_right j.val 95 39 h j.isLt
  let k : Fin 56 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "867:10;869:10;870:10;872:10;871:10;875:10;\
    876:10;873:10;874:10;877:10;878:10;879:10;881:10;880:10;882:10;883:10;884:10;897:10;896:10\
    \x3b898:10;899:10;900:10;902:10;901:10;903:10;904:10;905:10;906:10;886:10;885:10;887:10;88\
    8:10;889:10;891:10;890:10;892:10;893:10;894:10;895:10;908:10;907:10;909:10;911:10;910:10;9\
    12:10;914:10;913:10;915:10;916:10;918:10;917:10;919:10;921:10;920:10;922:10"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 55) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 55, RouteRow040Check j :=
  Scan000325.checkRow (w := 55) RouteRow040 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow040Valid (j : Fin 95) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 55 := @Nat.sub_lt_sub_right j.val 95 40 h j.isLt
  let k : Fin 55 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 40, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "923:;924:;925:;925:10;926:;927:;926:10;927:10;\
    928:;929:;930:;931:;931:10;932:;933:;934:;935:;936:;937:;938:;939:;940:;941:;942:;943:;944:;94\
    5:;936:10;935:10;937:10;938:10;939:10;941:10;940:10;942:10;943:10;944:10;945:10;946:;946:10;94\
    7:;948:;948:10;949:;950:;950:10;951:;952:;953:;953:10;954:;955:;955:10;956:"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 54) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 54, RouteRow041Check j :=
  Scan000325.checkRow (w := 54) RouteRow041 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 95) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 54 := @Nat.sub_lt_sub_right j.val 95 41 h j.isLt
  let k : Fin 54 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

/-- The flag-action routes for row index 042. -/
def RouteRow042 : Array (Route 2) := doubleRoutes% "957:;958:;958:10;959:;960:;959:10;960:10;961:;\
    962:;963:;964:;964:10;965:;966:;967:;968:;969:;970:;971:;972:;973:;974:;975:;976:;977:;978:;96\
    9:10;968:10;970:10;971:10;972:10;974:10;973:10;975:10;976:10;977:10;978:10;979:;979:10;980:;98\
    1:;981:10;982:;983:;983:10;984:;985:;986:;986:10;987:;988:;988:10;989:"

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 53) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 53, RouteRow042Check j :=
  Scan000325.checkRow (w := 53) RouteRow042 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow042Valid (j : Fin 95) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluing (present := flagsPresent) (blockIndex 42, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 53 := @Nat.sub_lt_sub_right j.val 95 42 h j.isLt
  let k : Fin 53 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 42, j) hk

/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 2) := doubleRoutes% "990:;991:;992:;993:;994:;995:;996:;997:;998:;9\
    99:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;1014:;\
    1015:;1016:;1017:;1018:;1019:;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1029:;1030\
    :;1031:;1032:;1033:;1034:;1035:;1036:;1037:;1038:;1039:;1040:;1041:"

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 52) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 52, RouteRow043Check j :=
  Scan000325.checkRow (w := 52) RouteRow043 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow043Valid (j : Fin 95) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluing (present := flagsPresent) (blockIndex 43, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 52 := @Nat.sub_lt_sub_right j.val 95 43 h j.isLt
  let k : Fin 52 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 43, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 2) := doubleRoutes% "990:10;994:10;995:10;992:10;993:10;996:10;997:\
    10;998:10;1000:10;999:10;1001:10;1002:10;1003:10;1016:10;1015:10;1017:10;1018:10;1019:10;1021:\
    10;1020:10;1022:10;1023:10;1024:10;1025:10;1005:10;1004:10;1006:10;1007:10;1008:10;1010:10;100\
    9:10;1011:10;1012:10;1013:10;1014:10;1027:10;1026:10;1028:10;1030:10;1029:10;1031:10;1033:10;1\
    032:10;1034:10;1035:10;1037:10;1036:10;1038:10;1040:10;1039:10;1041:10"

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 51) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 51, RouteRow044Check j :=
  Scan000325.checkRow (w := 51) RouteRow044 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow044Valid (j : Fin 95) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluing (present := flagsPresent) (blockIndex 44, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 51 := @Nat.sub_lt_sub_right j.val 95 44 h j.isLt
  let k : Fin 51 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 44, j) hk

/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "288:0;289:0;290:0;291:0;706:1;707:1;292:0;294:\
    0;295:0;293:0;296:0;297:0;311:0;312:0;310:0;314:0;313:0;316:0;317:0;315:0;318:0;320:0;319:0;33\
    4:0;335:0;333:0;337:0;336:0;339:0;340:0;338:0;341:0;343:0;342:0;356:0;357:0;355:0;359:0;360:0;\
    358:0;362:0;363:0;361:0;364:0;366:0;367:0;365:0;369:0;370:0;368:0"

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 50) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 50, RouteRow045Check j :=
  Scan000325.checkRow (w := 50) RouteRow045 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow045Valid (j : Fin 95) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluing (present := flagsPresent) (blockIndex 45, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 50 := @Nat.sub_lt_sub_right j.val 95 45 h j.isLt
  let k : Fin 50 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 45, j) hk

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "371:0;372:0;373:0;708:1;709:1;374:0;376:0;377:\
    0;375:0;378:0;379:0;393:0;394:0;392:0;396:0;395:0;398:0;399:0;397:0;400:0;402:0;401:0;416:0;41\
    7:0;415:0;419:0;418:0;421:0;422:0;420:0;423:0;425:0;424:0;438:0;439:0;437:0;441:0;442:0;440:0;\
    444:0;445:0;443:0;446:0;448:0;449:0;447:0;451:0;452:0;450:0"

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 49) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 49, RouteRow046Check j :=
  Scan000325.checkRow (w := 49) RouteRow046 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow046Valid (j : Fin 95) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluing (present := flagsPresent) (blockIndex 46, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 49 := @Nat.sub_lt_sub_right j.val 95 46 h j.isLt
  let k : Fin 49 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 46, j) hk

/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "288:01;289:01;706:00;707:00;292:01;295:01;\
    294:01;293:01;296:01;297:01;335:01;334:01;333:01;337:01;336:01;340:01;339:01;338:01;341:01\
    \x3b343:01;342:01;312:01;311:01;310:01;314:01;313:01;317:01;316:01;315:01;318:01;320:01;31\
    9:01;357:01;356:01;355:01;360:01;359:01;358:01;363:01;362:01;361:01;364:01;367:01;366:01;3\
    65:01;370:01;369:01;368:01"

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 48) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 48, RouteRow047Check j :=
  Scan000325.checkRow (w := 48) RouteRow047 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow047Valid (j : Fin 95) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluing (present := flagsPresent) (blockIndex 47, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 48 := @Nat.sub_lt_sub_right j.val 95 47 h j.isLt
  let k : Fin 48 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 47, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "371:01;708:00;709:00;374:01;377:01;376:01;375:\
    01;378:01;379:01;417:01;416:01;415:01;419:01;418:01;422:01;421:01;420:01;423:01;425:01;424:01;\
    394:01;393:01;392:01;396:01;395:01;399:01;398:01;397:01;400:01;402:01;401:01;439:01;438:01;437\
    :01;442:01;441:01;440:01;445:01;444:01;443:01;446:01;449:01;448:01;447:01;452:01;451:01;450:01"

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 47) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 47, RouteRow048Check j :=
  Scan000325.checkRow (w := 47) RouteRow048 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow048Valid (j : Fin 95) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluing (present := flagsPresent) (blockIndex 48, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 47 := @Nat.sub_lt_sub_right j.val 95 48 h j.isLt
  let k : Fin 47 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 48, j) hk

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "189:0;190:0;193:0;195:0;195:01;194:0;196:0;197\
    :0;211:0;212:0;210:0;214:0;213:0;216:0;217:0;215:0;218:0;220:0;219:0;212:01;211:01;210:01;214:\
    01;213:01;217:01;216:01;215:01;218:01;220:01;219:01;229:0;229:01;228:0;231:0;231:01;230:0;233:\
    0;233:01;232:0;234:0;236:0;236:01;235:0;238:0;238:01;237:0"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 46) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 46, RouteRow049Check j :=
  Scan000325.checkRow (w := 46) RouteRow049 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow049Valid (j : Fin 95) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 46 := @Nat.sub_lt_sub_right j.val 95 49 h j.isLt
  let k : Fin 46 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 49, j) hk

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "239:0;242:0;244:0;244:01;243:0;245:0;246:0;260\
    :0;261:0;259:0;263:0;262:0;265:0;266:0;264:0;267:0;269:0;268:0;261:01;260:01;259:01;263:01;262\
    :01;266:01;265:01;264:01;267:01;269:01;268:01;278:0;278:01;277:0;280:0;280:01;279:0;282:0;282:\
    01;281:0;283:0;285:0;285:01;284:0;287:0;287:01;286:0"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 45) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 45, RouteRow050Check j :=
  Scan000325.checkRow (w := 45) RouteRow050 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow050Valid (j : Fin 95) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 45 := @Nat.sub_lt_sub_right j.val 95 50 h j.isLt
  let k : Fin 45 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 50, j) hk

/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "453:0;455:0;455:01;454:0;456:0;457:0;471:0;472\
    :0;470:0;474:0;473:0;476:0;477:0;475:0;478:0;480:0;479:0;472:01;471:01;470:01;474:01;473:01;47\
    7:01;476:01;475:01;478:01;480:01;479:01;489:0;489:01;488:0;491:0;491:01;490:0;493:0;493:01;492\
    :0;494:0;496:0;496:01;495:0;498:0;498:01;497:0"

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 44) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 44, RouteRow051Check j :=
  Scan000325.checkRow (w := 44) RouteRow051 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow051Valid (j : Fin 95) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluing (present := flagsPresent) (blockIndex 51, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 44 := @Nat.sub_lt_sub_right j.val 95 51 h j.isLt
  let k : Fin 44 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 51, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 2) := doubleRoutes% "544:0;545:0;710:1;546:0;547:0;561:0;562:0;560:\
    0;564:0;563:0;566:0;567:0;565:0;568:0;570:0;569:0;584:0;585:0;583:0;587:0;586:0;589:0;590:0;58\
    8:0;591:0;593:0;592:0;606:0;607:0;605:0;609:0;610:0;608:0;612:0;613:0;611:0;614:0;616:0;617:0;\
    615:0;619:0;620:0;618:0"

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 43) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 43, RouteRow052Check j :=
  Scan000325.checkRow (w := 43) RouteRow052 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow052Valid (j : Fin 95) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluing (present := flagsPresent) (blockIndex 52, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 43 := @Nat.sub_lt_sub_right j.val 95 52 h j.isLt
  let k : Fin 43 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 52, j) hk

/-- The flag-action routes for row index 053. -/
def RouteRow053 : Array (Route 2) := doubleRoutes% "544:01;710:00;546:01;547:01;585:01;584:01;583:\
    01;587:01;586:01;590:01;589:01;588:01;591:01;593:01;592:01;562:01;561:01;560:01;564:01;563:01;\
    567:01;566:01;565:01;568:01;570:01;569:01;607:01;606:01;605:01;610:01;609:01;608:01;613:01;612\
    :01;611:01;614:01;617:01;616:01;615:01;620:01;619:01;618:01"

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 42) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 42, RouteRow053Check j :=
  Scan000325.checkRow (w := 42) RouteRow053 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow053Valid (j : Fin 95) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluing (present := flagsPresent) (blockIndex 53, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 42 := @Nat.sub_lt_sub_right j.val 95 53 h j.isLt
  let k : Fin 42 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 53, j) hk

/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 2) := doubleRoutes% "499:0;501:0;502:0;516:0;517:0;515:0;519:0;518:\
    0;521:0;522:0;520:0;523:0;525:0;524:0;517:01;516:01;515:01;519:01;518:01;522:01;521:01;520:01;\
    523:01;525:01;524:01;534:0;534:01;533:0;536:0;536:01;535:0;538:0;538:01;537:0;539:0;541:0;541:\
    01;540:0;543:0;543:01;542:0"

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 41) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 41, RouteRow054Check j :=
  Scan000325.checkRow (w := 41) RouteRow054 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow054Valid (j : Fin 95) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluing (present := flagsPresent) (blockIndex 54, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 41 := @Nat.sub_lt_sub_right j.val 95 54 h j.isLt
  let k : Fin 41 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 54, j) hk

/-- The flag-action routes for row index 055. -/
def RouteRow055 : Array (Route 2) := doubleRoutes% "621:0;622:0;636:0;637:0;635:0;639:0;638:0;\
    641:0;642:0;640:0;643:0;645:0;644:0;637:01;636:01;635:01;639:01;638:01;642:01;641:01;640:0\
    1;643:01;645:01;644:01;654:0;654:01;653:0;656:0;656:01;655:0;658:0;658:01;657:0;659:0;661:\
    0;661:01;660:0;663:0;663:01;662:0"

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 40) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 40, RouteRow055Check j :=
  Scan000325.checkRow (w := 40) RouteRow055 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow055Valid (j : Fin 95) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluing (present := flagsPresent) (blockIndex 55, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 40 := @Nat.sub_lt_sub_right j.val 95 55 h j.isLt
  let k : Fin 40 := ⟨j.val - 55, hj⟩
  have he : 55 + (j.val - 55) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow055OK k
  unfold RouteRow055Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 55, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 2) := doubleRoutes% "664:0;678:0;679:0;677:0;681:0;680:0;683:0;684:\
    0;682:0;685:0;687:0;686:0;679:01;678:01;677:01;681:01;680:01;684:01;683:01;682:01;685:01;687:0\
    1;686:01;696:0;696:01;695:0;698:0;698:01;697:0;700:0;700:01;699:0;701:0;703:0;703:01;702:0;705\
    :0;705:01;704:0"

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 39) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 39, RouteRow056Check j :=
  Scan000325.checkRow (w := 39) RouteRow056 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow056Valid (j : Fin 95) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluing (present := flagsPresent) (blockIndex 56, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 39 := @Nat.sub_lt_sub_right j.val 95 56 h j.isLt
  let k : Fin 39 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 56, j) hk

/-- The flag-action routes for row index 057. -/
def RouteRow057 : Array (Route 2) := doubleRoutes% "711:1;713:1;712:1;714:1;715:1;716:1;718:1;717:\
    1;719:1;720:1;721:1;745:1;747:1;746:1;749:1;748:1;750:1;752:1;751:1;753:1;755:1;754:1;756:1;75\
    8:1;757:1;759:1;761:1;760:1;762:1;764:1;763:1;765:1;766:1;768:1;767:1;769:1;771:1;770:1"

/-- The route validity condition for a column of row 057. -/
abbrev RouteRow057Check (j : Fin 38) : Prop :=
  let route := (RouteRow057[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j.val) = true

theorem RouteRow057OK : ∀ j : Fin 38, RouteRow057Check j :=
  Scan000325.checkRow (w := 38) RouteRow057 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow057Valid (j : Fin 95) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluing (present := flagsPresent) (blockIndex 57, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 38 := @Nat.sub_lt_sub_right j.val 95 57 h j.isLt
  let k : Fin 38 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 57, j) hk

/-- The flag-action routes for row index 058. -/
def RouteRow058 : Array (Route 2) := doubleRoutes% "772:0;1042:;773:1;773:0;774:1;775:0;774:0;776:\
    0;777:1;777:0;788:0;789:0;787:0;791:0;790:0;793:0;794:0;792:0;795:0;797:0;796:0;798:1;799:0;79\
    8:0;800:1;801:0;800:0;802:1;803:0;802:0;804:0;805:1;806:0;805:0;807:1;808:0;807:0"

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 37) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 37, RouteRow058Check j :=
  Scan000325.checkRow (w := 37) RouteRow058 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow058Valid (j : Fin 95) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluing (present := flagsPresent) (blockIndex 58, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 37 := @Nat.sub_lt_sub_right j.val 95 58 h j.isLt
  let k : Fin 37 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 58, j) hk

/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 2) := doubleRoutes% "711:0;715:0;714:0;717:0;718:0;716:0;719:0;721:\
    0;720:0;735:0;736:0;734:0;738:0;737:0;740:0;741:0;739:0;742:0;744:0;743:0;757:0;758:0;756:0;76\
    0:0;761:0;759:0;763:0;764:0;762:0;765:0;767:0;768:0;766:0;770:0;771:0;769:0"

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 36) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 36, RouteRow059Check j :=
  Scan000325.checkRow (w := 36) RouteRow059 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow059Valid (j : Fin 95) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluing (present := flagsPresent) (blockIndex 59, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 36 := @Nat.sub_lt_sub_right j.val 95 59 h j.isLt
  let k : Fin 36 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 59, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "809:1;810:1;811:1;813:1;812:1;814:1;815:1;816:\
    1;840:1;842:1;841:1;844:1;843:1;845:1;847:1;846:1;848:1;850:1;849:1;851:1;853:1;852:1;854:1;85\
    6:1;855:1;857:1;859:1;858:1;860:1;861:1;863:1;862:1;864:1;866:1;865:1"

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 35) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 35, RouteRow060Check j :=
  Scan000325.checkRow (w := 35) RouteRow060 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow060Valid (j : Fin 95) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluing (present := flagsPresent) (blockIndex 60, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 35 := @Nat.sub_lt_sub_right j.val 95 60 h j.isLt
  let k : Fin 35 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 60, j) hk

/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "809:0;812:0;813:0;811:0;814:0;816:0;815:0;830:\
    0;831:0;829:0;833:0;832:0;835:0;836:0;834:0;837:0;839:0;838:0;852:0;853:0;851:0;855:0;856:0;85\
    4:0;858:0;859:0;857:0;860:0;862:0;863:0;861:0;865:0;866:0;864:0"

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 34) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 34, RouteRow061Check j :=
  Scan000325.checkRow (w := 34) RouteRow061 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow061Valid (j : Fin 95) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluing (present := flagsPresent) (blockIndex 61, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 34 := @Nat.sub_lt_sub_right j.val 95 61 h j.isLt
  let k : Fin 34 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 61, j) hk

/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "867:1;869:1;868:1;870:1;871:1;872:1;896:1;898:\
    1;897:1;900:1;899:1;901:1;903:1;902:1;904:1;906:1;905:1;907:1;909:1;908:1;910:1;912:1;911:1;91\
    3:1;915:1;914:1;916:1;917:1;919:1;918:1;920:1;922:1;921:1"

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 33) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 33, RouteRow062Check j :=
  Scan000325.checkRow (w := 33) RouteRow062 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow062Valid (j : Fin 95) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluing (present := flagsPresent) (blockIndex 62, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 33 := @Nat.sub_lt_sub_right j.val 95 62 h j.isLt
  let k : Fin 33 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 62, j) hk

/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "923:0;1043:;924:0;925:1;925:0;936:0;937:0;935:\
    0;939:0;938:0;941:0;942:0;940:0;943:0;945:0;944:0;946:1;947:0;946:0;948:1;949:0;948:0;950:1;95\
    1:0;950:0;952:0;953:1;954:0;953:0;955:1;956:0;955:0"

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 32) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 32, RouteRow063Check j :=
  Scan000325.checkRow (w := 32) RouteRow063 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow063Valid (j : Fin 95) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluing (present := flagsPresent) (blockIndex 63, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 32 := @Nat.sub_lt_sub_right j.val 95 63 h j.isLt
  let k : Fin 32 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 63, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 2) := doubleRoutes% "867:0;870:0;872:0;871:0;886:0;887:0;885:0;889:\
    0;888:0;891:0;892:0;890:0;893:0;895:0;894:0;908:0;909:0;907:0;911:0;912:0;910:0;914:0;915:0;91\
    3:0;916:0;918:0;919:0;917:0;921:0;922:0;920:0"

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 31) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 31, RouteRow064Check j :=
  Scan000325.checkRow (w := 31) RouteRow064 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow064Valid (j : Fin 95) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluing (present := flagsPresent) (blockIndex 64, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 31 := @Nat.sub_lt_sub_right j.val 95 64 h j.isLt
  let k : Fin 31 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 64, j) hk

/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "957:0;958:1;958:0;969:0;970:0;968:0;972:0;971:\
    0;974:0;975:0;973:0;976:0;978:0;977:0;979:1;980:0;979:0;981:1;982:0;981:0;983:1;984:0;983:0;98\
    5:0;986:1;987:0;986:0;988:1;989:0;988:0"

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 30) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 30, RouteRow065Check j :=
  Scan000325.checkRow (w := 30) RouteRow065 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow065Valid (j : Fin 95) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluing (present := flagsPresent) (blockIndex 65, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 30 := @Nat.sub_lt_sub_right j.val 95 65 h j.isLt
  let k : Fin 30 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 65, j) hk

/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "990:1;991:1;1015:1;1017:1;1016:1;1019:1;10\
    18:1;1020:1;1022:1;1021:1;1023:1;1025:1;1024:1;1026:1;1028:1;1027:1;1029:1;1031:1;1030:1;1\
    032:1;1034:1;1033:1;1035:1;1036:1;1038:1;1037:1;1039:1;1041:1;1040:1"

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 29) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 29, RouteRow066Check j :=
  Scan000325.checkRow (w := 29) RouteRow066 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow066Valid (j : Fin 95) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluing (present := flagsPresent) (blockIndex 66, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 29 := @Nat.sub_lt_sub_right j.val 95 66 h j.isLt
  let k : Fin 29 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 66, j) hk

/-- The flag-action routes for row index 067. -/
def RouteRow067 : Array (Route 2) := doubleRoutes% "990:0;1005:0;1006:0;1004:0;1008:0;1007:0;1010:\
    0;1011:0;1009:0;1012:0;1014:0;1013:0;1027:0;1028:0;1026:0;1030:0;1031:0;1029:0;1033:0;1034:0;1\
    032:0;1035:0;1037:0;1038:0;1036:0;1040:0;1041:0;1039:0"

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 28) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 28, RouteRow067Check j :=
  Scan000325.checkRow (w := 28) RouteRow067 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow067Valid (j : Fin 95) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluing (present := flagsPresent) (blockIndex 67, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 28 := @Nat.sub_lt_sub_right j.val 95 67 h j.isLt
  let k : Fin 28 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 67, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 2) := doubleRoutes% "772:00;1042:0;1042:10;773:00;773:01;775:00\
    \x3b774:00;774:01;776:00;777:00;777:01;799:00;798:00;798:01;801:00;800:00;800:01;803:00;80\
    2:00;802:01;804:00;806:00;805:00;805:01;808:00;807:00;807:01"

/-- The route validity condition for a column of row 068. -/
abbrev RouteRow068Check (j : Fin 27) : Prop :=
  let route := (RouteRow068[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j.val) = true

theorem RouteRow068OK : ∀ j : Fin 27, RouteRow068Check j :=
  Scan000325.checkRow (w := 27) RouteRow068 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow068Valid (j : Fin 95) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluing (present := flagsPresent) (blockIndex 68, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 27 := @Nat.sub_lt_sub_right j.val 95 68 h j.isLt
  let k : Fin 27 := ⟨j.val - 68, hj⟩
  have he : 68 + (j.val - 68) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow068OK k
  unfold RouteRow068Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 68, j) hk

/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "711:00;712:00;714:00;715:00;718:00;716:00;717:\
    00;719:00;720:00;721:00;758:00;756:00;757:00;761:00;759:00;760:00;764:00;762:00;763:00;765:00;\
    768:00;766:00;767:00;771:00;769:00;770:00"

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 26) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 26, RouteRow069Check j :=
  Scan000325.checkRow (w := 26) RouteRow069 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow069Valid (j : Fin 95) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluing (present := flagsPresent) (blockIndex 69, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 26 := @Nat.sub_lt_sub_right j.val 95 69 h j.isLt
  let k : Fin 26 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 69, j) hk

/-- The flag-action routes for row index 070. -/
def RouteRow070 : Array (Route 2) := doubleRoutes% "711:01;715:01;714:01;718:01;717:01;716:01;719:\
    01;721:01;720:01;758:01;757:01;756:01;761:01;760:01;759:01;764:01;763:01;762:01;765:01;768:01;\
    767:01;766:01;771:01;770:01;769:01"

/-- The route validity condition for a column of row 070. -/
abbrev RouteRow070Check (j : Fin 25) : Prop :=
  let route := (RouteRow070[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j.val) = true

theorem RouteRow070OK : ∀ j : Fin 25, RouteRow070Check j :=
  Scan000325.checkRow (w := 25) RouteRow070 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow070Valid (j : Fin 95) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluing (present := flagsPresent) (blockIndex 70, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 25 := @Nat.sub_lt_sub_right j.val 95 70 h j.isLt
  let k : Fin 25 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 70, j) hk

/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 2) := doubleRoutes% "809:00;810:00;813:00;811:00;812:00;814:00;815:\
    00;816:00;853:00;851:00;852:00;856:00;854:00;855:00;859:00;857:00;858:00;860:00;863:00;861:00;\
    862:00;866:00;864:00;865:00"

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 24) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 24, RouteRow071Check j :=
  Scan000325.checkRow (w := 24) RouteRow071 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow071Valid (j : Fin 95) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluing (present := flagsPresent) (blockIndex 71, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 24 := @Nat.sub_lt_sub_right j.val 95 71 h j.isLt
  let k : Fin 24 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 71, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 2) := doubleRoutes% "809:01;813:01;812:01;811:01;814:01;816:01;815:\
    01;853:01;852:01;851:01;856:01;855:01;854:01;859:01;858:01;857:01;860:01;863:01;862:01;861:01;\
    866:01;865:01;864:01"

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 23) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 23, RouteRow072Check j :=
  Scan000325.checkRow (w := 23) RouteRow072 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow072Valid (j : Fin 95) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluing (present := flagsPresent) (blockIndex 72, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 23 := @Nat.sub_lt_sub_right j.val 95 72 h j.isLt
  let k : Fin 23 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 72, j) hk

/-- The flag-action routes for row index 073. -/
def RouteRow073 : Array (Route 2) := doubleRoutes% "923:00;1043:0;1043:10;924:00;925:00;925:01\
    \x3b947:00;946:00;946:01;949:00;948:00;948:01;951:00;950:00;950:01;952:00;954:00;953:00;95\
    3:01;956:00;955:00;955:01"

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 22) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 22, RouteRow073Check j :=
  Scan000325.checkRow (w := 22) RouteRow073 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow073Valid (j : Fin 95) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluing (present := flagsPresent) (blockIndex 73, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 22 := @Nat.sub_lt_sub_right j.val 95 73 h j.isLt
  let k : Fin 22 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 73, j) hk

/-- The flag-action routes for row index 074. -/
def RouteRow074 : Array (Route 2) := doubleRoutes% "867:00;868:00;870:00;871:00;872:00;909:00;907:\
    00;908:00;912:00;910:00;911:00;915:00;913:00;914:00;916:00;919:00;917:00;918:00;922:00;920:00;\
    921:00"

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 21) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 21, RouteRow074Check j :=
  Scan000325.checkRow (w := 21) RouteRow074 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow074Valid (j : Fin 95) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluing (present := flagsPresent) (blockIndex 74, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 21 := @Nat.sub_lt_sub_right j.val 95 74 h j.isLt
  let k : Fin 21 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 74, j) hk

/-- The flag-action routes for row index 075. -/
def RouteRow075 : Array (Route 2) := doubleRoutes% "867:01;870:01;872:01;871:01;909:01;908:01;907:\
    01;912:01;911:01;910:01;915:01;914:01;913:01;916:01;919:01;918:01;917:01;922:01;921:01;920:01"

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 20) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 20, RouteRow075Check j :=
  Scan000325.checkRow (w := 20) RouteRow075 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow075Valid (j : Fin 95) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluing (present := flagsPresent) (blockIndex 75, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 20 := @Nat.sub_lt_sub_right j.val 95 75 h j.isLt
  let k : Fin 20 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 75, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 076. -/
def RouteRow076 : Array (Route 2) := doubleRoutes% "957:00;958:00;958:01;980:00;979:00;979:01;982:\
    00;981:00;981:01;984:00;983:00;983:01;985:00;987:00;986:00;986:01;989:00;988:00;988:01"

/-- The route validity condition for a column of row 076. -/
abbrev RouteRow076Check (j : Fin 19) : Prop :=
  let route := (RouteRow076[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j.val) = true

theorem RouteRow076OK : ∀ j : Fin 19, RouteRow076Check j :=
  Scan000325.checkRow (w := 19) RouteRow076 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow076Valid (j : Fin 95) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluing (present := flagsPresent) (blockIndex 76, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 19 := @Nat.sub_lt_sub_right j.val 95 76 h j.isLt
  let k : Fin 19 := ⟨j.val - 76, hj⟩
  have he : 76 + (j.val - 76) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow076OK k
  unfold RouteRow076Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 76, j) hk

/-- The flag-action routes for row index 077. -/
def RouteRow077 : Array (Route 2) := doubleRoutes% "990:00;991:00;1028:00;1026:00;1027:00;1031:00;\
    1029:00;1030:00;1034:00;1032:00;1033:00;1035:00;1038:00;1036:00;1037:00;1041:00;1039:00;1040:0\
    0"

/-- The route validity condition for a column of row 077. -/
abbrev RouteRow077Check (j : Fin 18) : Prop :=
  let route := (RouteRow077[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j.val) = true

theorem RouteRow077OK : ∀ j : Fin 18, RouteRow077Check j :=
  Scan000325.checkRow (w := 18) RouteRow077 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow077Valid (j : Fin 95) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluing (present := flagsPresent) (blockIndex 77, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 18 := @Nat.sub_lt_sub_right j.val 95 77 h j.isLt
  let k : Fin 18 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 77, j) hk

/-- The flag-action routes for row index 078. -/
def RouteRow078 : Array (Route 2) := doubleRoutes% "990:01;1028:01;1027:01;1026:01;1031:01;103\
    0:01;1029:01;1034:01;1033:01;1032:01;1035:01;1038:01;1037:01;1036:01;1041:01;1040:01;1039:\
    01"

/-- The route validity condition for a column of row 078. -/
abbrev RouteRow078Check (j : Fin 17) : Prop :=
  let route := (RouteRow078[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j.val) = true

theorem RouteRow078OK : ∀ j : Fin 17, RouteRow078Check j :=
  Scan000325.checkRow (w := 17) RouteRow078 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow078Valid (j : Fin 95) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluing (present := flagsPresent) (blockIndex 78, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 17 := @Nat.sub_lt_sub_right j.val 95 78 h j.isLt
  let k : Fin 17 := ⟨j.val - 78, hj⟩
  have he : 78 + (j.val - 78) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow078OK k
  unfold RouteRow078Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 78, j) hk

/-- The flag-action routes for row index 079. -/
def RouteRow079 : Array (Route 2) := doubleRoutes% "1044:;1045:;1045:1;1046:;1047:;1047:1;1048:;10\
    49:;1049:1;1050:;1051:;1052:;1052:1;1053:;1054:;1054:1"

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 16) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 16, RouteRow079Check j :=
  Scan000325.checkRow (w := 16) RouteRow079 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow079Valid (j : Fin 95) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluing (present := flagsPresent) (blockIndex 79, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 16 := @Nat.sub_lt_sub_right j.val 95 79 h j.isLt
  let k : Fin 16 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 79, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 2) := doubleRoutes% "1044:00;1045:00;1047:10;1046:00;1047:00;1049:1\
    0;1048:00;1049:00;1050:00;1052:10;1051:00;1052:00;1054:10;1053:00;1054:00"

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 15) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 15, RouteRow080Check j :=
  Scan000325.checkRow (w := 15) RouteRow080 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow080Valid (j : Fin 95) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluing (present := flagsPresent) (blockIndex 80, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 15 := @Nat.sub_lt_sub_right j.val 95 80 h j.isLt
  let k : Fin 15 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 80, j) hk

/-- The flag-action routes for row index 081. -/
def RouteRow081 : Array (Route 2) := doubleRoutes% "1044:0;1047:0;1047:01;1046:0;1049:0;1049:01;10\
    48:0;1050:0;1052:0;1052:01;1051:0;1054:0;1054:01;1053:0"

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 14) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 14, RouteRow081Check j :=
  Scan000325.checkRow (w := 14) RouteRow081 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow081Valid (j : Fin 95) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluing (present := flagsPresent) (blockIndex 81, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 14 := @Nat.sub_lt_sub_right j.val 95 81 h j.isLt
  let k : Fin 14 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 81, j) hk

/-- The flag-action routes for row index 082. -/
def RouteRow082 : Array (Route 2) := doubleRoutes% "1055:;1056:;1056:1;1057:;1058:;1058:1;1059:;10\
    60:;1061:;1061:1;1062:;1063:;1063:1"

/-- The route validity condition for a column of row 082. -/
abbrev RouteRow082Check (j : Fin 13) : Prop :=
  let route := (RouteRow082[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j.val) = true

theorem RouteRow082OK : ∀ j : Fin 13, RouteRow082Check j :=
  Scan000325.checkRow (w := 13) RouteRow082 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow082Valid (j : Fin 95) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluing (present := flagsPresent) (blockIndex 82, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 13 := @Nat.sub_lt_sub_right j.val 95 82 h j.isLt
  let k : Fin 13 := ⟨j.val - 82, hj⟩
  have he : 82 + (j.val - 82) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow082OK k
  unfold RouteRow082Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 82, j) hk

/-- The flag-action routes for row index 083. -/
def RouteRow083 : Array (Route 2) := doubleRoutes% "1055:00;1056:00;1058:10;1057:00;1058:00;1059:0\
    0;1061:10;1060:00;1061:00;1063:10;1062:00;1063:00"

/-- The route validity condition for a column of row 083. -/
abbrev RouteRow083Check (j : Fin 12) : Prop :=
  let route := (RouteRow083[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j.val) = true

theorem RouteRow083OK : ∀ j : Fin 12, RouteRow083Check j :=
  Scan000325.checkRow (w := 12) RouteRow083 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow083Valid (j : Fin 95) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluing (present := flagsPresent) (blockIndex 83, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 12 := @Nat.sub_lt_sub_right j.val 95 83 h j.isLt
  let k : Fin 12 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 83, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 084. -/
def RouteRow084 : Array (Route 2) := doubleRoutes% "1055:0;1058:0;1058:01;1057:0;1059:0;1061:0;106\
    1:01;1060:0;1063:0;1063:01;1062:0"

/-- The route validity condition for a column of row 084. -/
abbrev RouteRow084Check (j : Fin 11) : Prop :=
  let route := (RouteRow084[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j.val) = true

theorem RouteRow084OK : ∀ j : Fin 11, RouteRow084Check j :=
  Scan000325.checkRow (w := 11) RouteRow084 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow084Valid (j : Fin 95) (h : 84 ≤ j.val) :
    let route := (RouteRow084[j.val - 84]?).getD default
    gluing (present := flagsPresent) (blockIndex 84, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 84 < 11 := @Nat.sub_lt_sub_right j.val 95 84 h j.isLt
  let k : Fin 11 := ⟨j.val - 84, hj⟩
  have he : 84 + (j.val - 84) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow084OK k
  unfold RouteRow084Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 84, j) hk

/-- The flag-action routes for row index 085. -/
def RouteRow085 : Array (Route 2) := doubleRoutes% "1064:;1065:;1065:1;1066:;1067:;1068:;1068:1;10\
    69:;1070:;1070:1"

/-- The route validity condition for a column of row 085. -/
abbrev RouteRow085Check (j : Fin 10) : Prop :=
  let route := (RouteRow085[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j.val) = true

theorem RouteRow085OK : ∀ j : Fin 10, RouteRow085Check j :=
  Scan000325.checkRow (w := 10) RouteRow085 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow085Valid (j : Fin 95) (h : 85 ≤ j.val) :
    let route := (RouteRow085[j.val - 85]?).getD default
    gluing (present := flagsPresent) (blockIndex 85, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 85 < 10 := @Nat.sub_lt_sub_right j.val 95 85 h j.isLt
  let k : Fin 10 := ⟨j.val - 85, hj⟩
  have he : 85 + (j.val - 85) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow085OK k
  unfold RouteRow085Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 85, j) hk

/-- The flag-action routes for row index 086. -/
def RouteRow086 : Array (Route 2) := doubleRoutes% "1064:00;1065:00;1066:00;1068:10;1067:00;1068:0\
    0;1070:10;1069:00;1070:00"

/-- The route validity condition for a column of row 086. -/
abbrev RouteRow086Check (j : Fin 9) : Prop :=
  let route := (RouteRow086[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j.val) = true

theorem RouteRow086OK : ∀ j : Fin 9, RouteRow086Check j :=
  Scan000325.checkRow (w := 9) RouteRow086 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow086Valid (j : Fin 95) (h : 86 ≤ j.val) :
    let route := (RouteRow086[j.val - 86]?).getD default
    gluing (present := flagsPresent) (blockIndex 86, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 86 < 9 := @Nat.sub_lt_sub_right j.val 95 86 h j.isLt
  let k : Fin 9 := ⟨j.val - 86, hj⟩
  have he : 86 + (j.val - 86) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow086OK k
  unfold RouteRow086Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 86, j) hk

/-- The flag-action routes for row index 087. -/
def RouteRow087 : Array (Route 2) := doubleRoutes% "1064:0;1066:0;1068:0;1068:01;1067:0;1070:0;107\
    0:01;1069:0"

/-- The route validity condition for a column of row 087. -/
abbrev RouteRow087Check (j : Fin 8) : Prop :=
  let route := (RouteRow087[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j.val) = true

theorem RouteRow087OK : ∀ j : Fin 8, RouteRow087Check j :=
  Scan000325.checkRow (w := 8) RouteRow087 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow087Valid (j : Fin 95) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluing (present := flagsPresent) (blockIndex 87, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 8 := @Nat.sub_lt_sub_right j.val 95 87 h j.isLt
  let k : Fin 8 := ⟨j.val - 87, hj⟩
  have he : 87 + (j.val - 87) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow087OK k
  unfold RouteRow087Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 87, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 2) := doubleRoutes% "1071:;1072:;1072:00;1072:0;1073:;1073:00;1073:\
    0"

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 7) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 7, RouteRow088Check j :=
  Scan000325.checkRow (w := 7) RouteRow088 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow088Valid (j : Fin 95) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluing (present := flagsPresent) (blockIndex 88, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 7 := @Nat.sub_lt_sub_right j.val 95 88 h j.isLt
  let k : Fin 7 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 88, j) hk

/-- The flag-action routes for row index 089. -/
def RouteRow089 : Array (Route 2) := doubleRoutes% "1074:;1075:;1075:1;1076:;1077:;1077:1"

/-- The route validity condition for a column of row 089. -/
abbrev RouteRow089Check (j : Fin 6) : Prop :=
  let route := (RouteRow089[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j.val) = true

theorem RouteRow089OK : ∀ j : Fin 6, RouteRow089Check j :=
  Scan000325.checkRow (w := 6) RouteRow089 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow089Valid (j : Fin 95) (h : 89 ≤ j.val) :
    let route := (RouteRow089[j.val - 89]?).getD default
    gluing (present := flagsPresent) (blockIndex 89, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 89 < 6 := @Nat.sub_lt_sub_right j.val 95 89 h j.isLt
  let k : Fin 6 := ⟨j.val - 89, hj⟩
  have he : 89 + (j.val - 89) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow089OK k
  unfold RouteRow089Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 89, j) hk

/-- The flag-action routes for row index 090. -/
def RouteRow090 : Array (Route 2) := doubleRoutes% "1074:00;1075:00;1077:10;1076:00;1077:00"

/-- The route validity condition for a column of row 090. -/
abbrev RouteRow090Check (j : Fin 5) : Prop :=
  let route := (RouteRow090[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j.val) = true

theorem RouteRow090OK : ∀ j : Fin 5, RouteRow090Check j :=
  Scan000325.checkRow (w := 5) RouteRow090 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow090Valid (j : Fin 95) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluing (present := flagsPresent) (blockIndex 90, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 5 := @Nat.sub_lt_sub_right j.val 95 90 h j.isLt
  let k : Fin 5 := ⟨j.val - 90, hj⟩
  have he : 90 + (j.val - 90) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow090OK k
  unfold RouteRow090Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 90, j) hk

/-- The flag-action routes for row index 091. -/
def RouteRow091 : Array (Route 2) := doubleRoutes% "1074:0;1077:0;1077:01;1076:0"

/-- The route validity condition for a column of row 091. -/
abbrev RouteRow091Check (j : Fin 4) : Prop :=
  let route := (RouteRow091[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j.val) = true

theorem RouteRow091OK : ∀ j : Fin 4, RouteRow091Check j :=
  Scan000325.checkRow (w := 4) RouteRow091 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow091Valid (j : Fin 95) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluing (present := flagsPresent) (blockIndex 91, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 4 := @Nat.sub_lt_sub_right j.val 95 91 h j.isLt
  let k : Fin 4 := ⟨j.val - 91, hj⟩
  have he : 91 + (j.val - 91) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow091OK k
  unfold RouteRow091Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 91, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299


open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction

/-- The flag-action routes for row index 092. -/
def RouteRow092 : Array (Route 2) := doubleRoutes% "1078:;1079:;1079:1"

/-- The route validity condition for a column of row 092. -/
abbrev RouteRow092Check (j : Fin 3) : Prop :=
  let route := (RouteRow092[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (92, 92 + j.val) = true

theorem RouteRow092OK : ∀ j : Fin 3, RouteRow092Check j :=
  Scan000325.checkRow (w := 3) RouteRow092 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (92, 92 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow092Valid (j : Fin 95) (h : 92 ≤ j.val) :
    let route := (RouteRow092[j.val - 92]?).getD default
    gluing (present := flagsPresent) (blockIndex 92, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 92 < 3 := @Nat.sub_lt_sub_right j.val 95 92 h j.isLt
  let k : Fin 3 := ⟨j.val - 92, hj⟩
  have he : 92 + (j.val - 92) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow092OK k
  unfold RouteRow092Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 92, j) hk

/-- The flag-action routes for row index 093. -/
def RouteRow093 : Array (Route 2) := doubleRoutes% "1078:00;1079:00"

/-- The route validity condition for a column of row 093. -/
abbrev RouteRow093Check (j : Fin 2) : Prop :=
  let route := (RouteRow093[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (93, 93 + j.val) = true

theorem RouteRow093OK : ∀ j : Fin 2, RouteRow093Check j :=
  Scan000325.checkRow (w := 2) RouteRow093 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (93, 93 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow093Valid (j : Fin 95) (h : 93 ≤ j.val) :
    let route := (RouteRow093[j.val - 93]?).getD default
    gluing (present := flagsPresent) (blockIndex 93, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 93 < 2 := @Nat.sub_lt_sub_right j.val 95 93 h j.isLt
  let k : Fin 2 := ⟨j.val - 93, hj⟩
  have he : 93 + (j.val - 93) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow093OK k
  unfold RouteRow093Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 93, j) hk

/-- The flag-action routes for row index 094. -/
def RouteRow094 : Array (Route 2) := doubleRoutes% "1078:0"

/-- The route validity condition for a column of row 094. -/
abbrev RouteRow094Check (j : Fin 1) : Prop :=
  let route := (RouteRow094[j.val]?).getD default
  packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (94, 94 + j.val) = true

theorem RouteRow094OK : ∀ j : Fin 1, RouteRow094Check j :=
  Scan000325.checkRow (w := 1) RouteRow094 (fun j route =>
    packedRouteOK 95 7 32 packedImages representativePages fallbackCoordinates route
    (94, 94 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow094Valid (j : Fin 95) (h : 94 ≤ j.val) :
    let route := (RouteRow094[j.val - 94]?).getD default
    gluing (present := flagsPresent) (blockIndex 94, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 94 < 1 := @Nat.sub_lt_sub_right j.val 95 94 h j.isLt
  let k : Fin 1 := ⟨j.val - 94, hj⟩
  have he : 94 + (j.val - 94) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow094OK k
  unfold RouteRow094Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 94, j) hk

end EN.Certificate.ReplayFlagActions.Block299
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block299 -/
section
/- EN.Certificate.ReplayFlagActions.Block299.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block299



open EN.Certificate.ReplayGluingRows.Block299 VerifiedFlagAction



/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 2)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow014, RouteRow015, RouteRow016,
    RouteRow017, RouteRow018, RouteRow019, RouteRow020, RouteRow021, RouteRow022, RouteRow023,
    RouteRow024, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow034, RouteRow035, RouteRow036, RouteRow037,
    RouteRow038, RouteRow039, RouteRow040, RouteRow041, RouteRow042, RouteRow043, RouteRow044,
    RouteRow045, RouteRow046, RouteRow047, RouteRow048, RouteRow049, RouteRow050, RouteRow051,
    RouteRow052, RouteRow053, RouteRow054, RouteRow055, RouteRow056, RouteRow057, RouteRow058,
    RouteRow059, RouteRow060, RouteRow061, RouteRow062, RouteRow063, RouteRow064, RouteRow065,
    RouteRow066, RouteRow067, RouteRow068, RouteRow069, RouteRow070, RouteRow071, RouteRow072,
    RouteRow073, RouteRow074, RouteRow075, RouteRow076, RouteRow077, RouteRow078, RouteRow079,
    RouteRow080, RouteRow081, RouteRow082, RouteRow083, RouteRow084, RouteRow085, RouteRow086,
    RouteRow087, RouteRow088, RouteRow089, RouteRow090, RouteRow091, RouteRow092, RouteRow093,
    RouteRow094]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 95) : Route 2 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 95) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 95) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 95 (0 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (0 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow000Valid j h
  · exact RouteRow001Valid j h
  · exact RouteRow002Valid j h
  · exact RouteRow003Valid j h
  · exact RouteRow004Valid j h
  · exact RouteRow005Valid j h
  · exact RouteRow006Valid j h
  · exact RouteRow007Valid j h
  · exact RouteRow008Valid j h
  · exact RouteRow009Valid j h
  · exact RouteRow010Valid j h
  · exact RouteRow011Valid j h
  · exact RouteRow012Valid j h
  · exact RouteRow013Valid j h
  · exact RouteRow014Valid j h
  · exact RouteRow015Valid j h
theorem rowsPart1 (i : Fin (indexSliceWidth 95 (1 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (1 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow016Valid j h
  · exact RouteRow017Valid j h
  · exact RouteRow018Valid j h
  · exact RouteRow019Valid j h
  · exact RouteRow020Valid j h
  · exact RouteRow021Valid j h
  · exact RouteRow022Valid j h
  · exact RouteRow023Valid j h
  · exact RouteRow024Valid j h
  · exact RouteRow025Valid j h
  · exact RouteRow026Valid j h
  · exact RouteRow027Valid j h
  · exact RouteRow028Valid j h
  · exact RouteRow029Valid j h
  · exact RouteRow030Valid j h
  · exact RouteRow031Valid j h
theorem rowsPart2 (i : Fin (indexSliceWidth 95 (2 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (2 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow032Valid j h
  · exact RouteRow033Valid j h
  · exact RouteRow034Valid j h
  · exact RouteRow035Valid j h
  · exact RouteRow036Valid j h
  · exact RouteRow037Valid j h
  · exact RouteRow038Valid j h
  · exact RouteRow039Valid j h
  · exact RouteRow040Valid j h
  · exact RouteRow041Valid j h
  · exact RouteRow042Valid j h
  · exact RouteRow043Valid j h
  · exact RouteRow044Valid j h
  · exact RouteRow045Valid j h
  · exact RouteRow046Valid j h
  · exact RouteRow047Valid j h
theorem rowsPart3 (i : Fin (indexSliceWidth 95 (3 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (3 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow048Valid j h
  · exact RouteRow049Valid j h
  · exact RouteRow050Valid j h
  · exact RouteRow051Valid j h
  · exact RouteRow052Valid j h
  · exact RouteRow053Valid j h
  · exact RouteRow054Valid j h
  · exact RouteRow055Valid j h
  · exact RouteRow056Valid j h
  · exact RouteRow057Valid j h
  · exact RouteRow058Valid j h
  · exact RouteRow059Valid j h
  · exact RouteRow060Valid j h
  · exact RouteRow061Valid j h
  · exact RouteRow062Valid j h
  · exact RouteRow063Valid j h
theorem rowsPart4 (i : Fin (indexSliceWidth 95 (4 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (4 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (4 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow064Valid j h
  · exact RouteRow065Valid j h
  · exact RouteRow066Valid j h
  · exact RouteRow067Valid j h
  · exact RouteRow068Valid j h
  · exact RouteRow069Valid j h
  · exact RouteRow070Valid j h
  · exact RouteRow071Valid j h
  · exact RouteRow072Valid j h
  · exact RouteRow073Valid j h
  · exact RouteRow074Valid j h
  · exact RouteRow075Valid j h
  · exact RouteRow076Valid j h
  · exact RouteRow077Valid j h
  · exact RouteRow078Valid j h
  · exact RouteRow079Valid j h
theorem rowsPart5 (i : Fin (indexSliceWidth 95 (5 : Fin ((95 + 15) / 16))))
    (j : Fin 95) (h : (indexFromSlice (5 : Fin ((95 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (5 : Fin ((95 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow080Valid j h
  · exact RouteRow081Valid j h
  · exact RouteRow082Valid j h
  · exact RouteRow083Valid j h
  · exact RouteRow084Valid j h
  · exact RouteRow085Valid j h
  · exact RouteRow086Valid j h
  · exact RouteRow087Valid j h
  · exact RouteRow088Valid j h
  · exact RouteRow089Valid j h
  · exact RouteRow090Valid j h
  · exact RouteRow091Valid j h
  · exact RouteRow092Valid j h
  · exact RouteRow093Valid j h
  · exact RouteRow094Valid j h

theorem routesOK : ∀ i j : Fin 95, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h
  · exact fun i j h => rowsPart3 i j h
  · exact fun i j h => rowsPart4 i j h
  · exact fun i j h => rowsPart5 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 95) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 95) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block299
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block299 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block299



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block299.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block299.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block299.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block299.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block299.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block299.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block299.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block299.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block299.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block299
end
end
end
