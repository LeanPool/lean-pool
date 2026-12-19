/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock100.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block100Matrix

/-! Check gluing witnesses and assemble the verified table for block 100. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block100.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block100.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block100.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100



open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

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
    Representatives0960.representativesPart, Representatives0992.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block100
end
end

/- EN.Certificate.ReplayFlagActions.Block100.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 2, 0, 5, 6, 7, 8, 3, 4, 9, 24, 25, 26, 27, 22, 23, 28, 30,
    31, 29, 32, 33, 47, 48, 49, 50, 45, 46, 51, 53, 54, 52, 55, 56, 69, 70, 68, 71, 72, 74, 75,
    73, 76, 77, 78, 12, 13, 14, 15, 10, 11, 16, 18, 19, 17, 20, 21, 35, 36, 34, 38, 37, 40, 41,
    39, 42, 44, 43, 58, 59, 57, 61, 60, 63, 64, 62, 65, 67, 66, 80, 81, 79, 83, 84, 82, 86, 87,
    85, 88, 90, 91, 89]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 92 (0 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (0 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 92 (1 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (1 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 92 (2 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (2 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 92 (3 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (3 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (3 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (3 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 92 (4 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (4 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (4 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (4 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 92 (5 : Fin ((92 + 15) / 16)))) :
    action0Check (indexFromSlice (5 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (5 : Fin ((92 + 15) / 16))),
      action0Check (indexFromSlice (5 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 92, action0Check i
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
  ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11, 14, 15, 12, 13, 16, 17,
    19, 18, 20, 21, 45, 46, 49, 50, 47, 48, 51, 52, 54, 53, 55, 56, 57, 59, 58, 60, 61, 62, 64,
    63, 65, 66, 67, 22, 23, 26, 27, 24, 25, 28, 29, 31, 30, 32, 33, 34, 36, 35, 37, 38, 39, 41,
    40, 42, 43, 44, 68, 70, 69, 72, 71, 73, 75, 74, 76, 78, 77, 79, 81, 80, 82, 84, 83, 85, 87,
    86, 88, 89, 91, 90]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 92 (0 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (0 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 92 (1 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (1 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 92 (2 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (2 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 92 (3 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (3 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (3 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (3 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part4 (i : Fin (indexSliceWidth 92 (4 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (4 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (4 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (4 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part5 (i : Fin (indexSliceWidth 92 (5 : Fin ((92 + 15) / 16)))) :
    action1Check (indexFromSlice (5 : Fin ((92 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 92 (5 : Fin ((92 + 15) / 16))),
      action1Check (indexFromSlice (5 : Fin ((92 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 92, action1Check i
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

end EN.Certificate.ReplayFlagActions.Block100
end

/- EN.Certificate.ReplayFlagActions.Block100.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100



open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction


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
    85), (0, 86), (0, 88), (0, 89), (0, 90), (3, 3), (3, 4), (3, 5), (3, 6), (3, 9), (3, 10),
    (3, 11), (3, 12), (3, 13)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(3, 16), (3, 17), (3, 18), (3, 20), (3, 21), (3, 22), (3, 23), (3, 24), (3,
    25), (3, 26), (3, 27), (3, 28), (3, 29), (3, 30), (3, 31), (3, 32), (3, 33), (3, 34), (3,
    35), (3, 36), (3, 37), (3, 38), (3, 39), (3, 40), (3, 41), (3, 42), (3, 43), (3, 44), (3,
    68), (3, 69), (3, 71), (3, 73)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(3, 74), (3, 76), (3, 77), (3, 79), (3, 80), (3, 82), (3, 83), (3, 85), (3,
    86), (3, 88), (3, 89), (3, 90), (4, 4), (4, 5), (4, 6), (4, 9), (4, 10), (4, 11), (4, 12),
    (4, 13), (4, 16), (4, 17), (4, 18), (4, 20), (4, 21), (4, 22), (4, 23), (4, 24), (4, 25),
    (4, 26), (4, 27), (4, 28)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(4, 29), (4, 30), (4, 31), (4, 32), (4, 33), (4, 34), (4, 35), (4, 36), (4,
    37), (4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4, 43), (4, 44), (4, 68), (4, 69), (4,
    71), (4, 73), (4, 74), (4, 76), (4, 77), (4, 79), (4, 80), (4, 82), (4, 83), (4, 85), (4,
    86), (4, 88), (4, 89), (4, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 16), (9, 17), (9, 18), (9,
    20), (9, 21), (9, 34), (9, 36), (9, 37), (9, 39), (9, 41), (9, 42), (9, 43), (9, 79), (9,
    82), (9, 85), (9, 88), (9, 89), (10, 10), (10, 11), (10, 12), (10, 13), (10, 16), (10, 17),
    (10, 18), (10, 20), (10, 21), (10, 22)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(10, 23), (10, 24), (10, 25), (10, 26), (10, 27), (10, 28), (10, 29), (10,
    30), (10, 31), (10, 32), (10, 33), (10, 34), (10, 35), (10, 36), (10, 37), (10, 38), (10,
    39), (10, 40), (10, 41), (10, 42), (10, 43), (10, 44), (10, 68), (10, 69), (10, 71), (10,
    73), (10, 74), (10, 76), (10, 77), (10, 79), (10, 80), (10, 82)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(10, 83), (10, 85), (10, 86), (10, 88), (10, 89), (10, 90), (11, 11), (11,
    12), (11, 13), (11, 16), (11, 17), (11, 18), (11, 20), (11, 21), (11, 22), (11, 23), (11,
    24), (11, 25), (11, 26), (11, 27), (11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11,
    33), (11, 34), (11, 35), (11, 36), (11, 37), (11, 38), (11, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(11, 40), (11, 41), (11, 42), (11, 43), (11, 44), (11, 68), (11, 69), (11,
    71), (11, 73), (11, 74), (11, 76), (11, 77), (11, 79), (11, 80), (11, 82), (11, 83), (11,
    85), (11, 86), (11, 88), (11, 89), (11, 90), (12, 12), (12, 13), (12, 14), (12, 15), (12,
    16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12, 28), (12, 29), (12,
    30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (12, 38), (12,
    39), (12, 40), (12, 41), (12, 42), (12, 43), (12, 44), (12, 45), (12, 46), (12, 47), (12,
    48), (12, 49), (12, 50), (12, 51), (12, 52), (12, 53), (12, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(12, 55), (12, 56), (12, 57), (12, 58), (12, 59), (12, 60), (12, 61), (12,
    62), (12, 63), (12, 64), (12, 65), (12, 66), (12, 67), (12, 68), (12, 69), (12, 70), (12,
    71), (12, 72), (12, 73), (12, 74), (12, 75), (12, 76), (12, 77), (12, 78), (12, 79), (12,
    80), (12, 81), (12, 82), (12, 83), (12, 84), (12, 85), (12, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(12, 87), (12, 88), (12, 89), (12, 90), (12, 91), (13, 13), (13, 14), (13,
    15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (13, 21), (13, 22), (13, 23), (13,
    24), (13, 25), (13, 26), (13, 27), (13, 28), (13, 29), (13, 30), (13, 31), (13, 32), (13,
    33), (13, 34), (13, 35), (13, 36), (13, 37), (13, 38), (13, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(13, 40), (13, 41), (13, 42), (13, 43), (13, 44), (13, 45), (13, 46), (13,
    47), (13, 48), (13, 49), (13, 50), (13, 51), (13, 52), (13, 53), (13, 54), (13, 55), (13,
    56), (13, 57), (13, 58), (13, 59), (13, 60), (13, 61), (13, 62), (13, 63), (13, 64), (13,
    65), (13, 66), (13, 67), (13, 68), (13, 69), (13, 70), (13, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(13, 72), (13, 73), (13, 74), (13, 75), (13, 76), (13, 77), (13, 78), (13,
    79), (13, 80), (13, 81), (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87), (13,
    88), (13, 89), (13, 90), (13, 91), (16, 16), (16, 17), (16, 18), (16, 20), (16, 21), (16,
    22), (16, 23), (16, 24), (16, 25), (16, 26), (16, 27), (16, 28)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(16, 29), (16, 30), (16, 31), (16, 32), (16, 33), (16, 34), (16, 35), (16,
    36), (16, 37), (16, 38), (16, 39), (16, 40), (16, 41), (16, 42), (16, 43), (16, 44), (16,
    68), (16, 69), (16, 71), (16, 73), (16, 74), (16, 76), (16, 77), (16, 79), (16, 80), (16,
    82), (16, 83), (16, 85), (16, 86), (16, 88), (16, 89), (16, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(17, 17), (17, 18), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (17,
    25), (17, 26), (17, 27), (17, 28), (17, 29), (17, 30), (17, 31), (17, 32), (17, 33), (17,
    34), (17, 35), (17, 36), (17, 37), (17, 38), (17, 39), (17, 40), (17, 41), (17, 42), (17,
    43), (17, 44), (17, 68), (17, 69), (17, 71), (17, 73), (17, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(17, 76), (17, 77), (17, 79), (17, 80), (17, 82), (17, 83), (17, 85), (17,
    86), (17, 88), (17, 89), (17, 90), (18, 18), (18, 19), (18, 20), (18, 21), (18, 22), (18,
    23), (18, 24), (18, 25), (18, 26), (18, 27), (18, 28), (18, 29), (18, 30), (18, 31), (18,
    32), (18, 33), (18, 34), (18, 35), (18, 36), (18, 37), (18, 38)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(18, 39), (18, 40), (18, 41), (18, 42), (18, 43), (18, 44), (18, 45), (18,
    46), (18, 47), (18, 48), (18, 49), (18, 50), (18, 51), (18, 52), (18, 53), (18, 54), (18,
    55), (18, 56), (18, 57), (18, 58), (18, 59), (18, 60), (18, 61), (18, 62), (18, 63), (18,
    64), (18, 65), (18, 66), (18, 67), (18, 68), (18, 69), (18, 70)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(18, 71), (18, 72), (18, 73), (18, 74), (18, 75), (18, 76), (18, 77), (18,
    78), (18, 79), (18, 80), (18, 81), (18, 82), (18, 83), (18, 84), (18, 85), (18, 86), (18,
    87), (18, 88), (18, 89), (18, 90), (18, 91), (20, 20), (20, 21), (20, 22), (20, 23), (20,
    24), (20, 25), (20, 26), (20, 27), (20, 28), (20, 29), (20, 30)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(20, 31), (20, 32), (20, 33), (20, 34), (20, 35), (20, 36), (20, 37), (20,
    38), (20, 39), (20, 40), (20, 41), (20, 42), (20, 43), (20, 44), (20, 68), (20, 69), (20,
    71), (20, 73), (20, 74), (20, 76), (20, 77), (20, 79), (20, 80), (20, 82), (20, 83), (20,
    85), (20, 86), (20, 88), (20, 89), (20, 90), (21, 21), (21, 22)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(21, 23), (21, 24), (21, 25), (21, 26), (21, 27), (21, 28), (21, 29), (21,
    30), (21, 31), (21, 32), (21, 33), (21, 34), (21, 35), (21, 36), (21, 37), (21, 38), (21,
    39), (21, 40), (21, 41), (21, 42), (21, 43), (21, 44), (21, 68), (21, 69), (21, 71), (21,
    73), (21, 74), (21, 76), (21, 77), (21, 79), (21, 80), (21, 82)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(21, 83), (21, 85), (21, 86), (21, 88), (21, 89), (21, 90), (22, 24), (22,
    25), (23, 24), (23, 25), (29, 30), (34, 34), (34, 35), (34, 36), (34, 37), (34, 38), (34,
    39), (34, 40), (34, 41), (34, 42), (34, 43), (34, 44), (34, 45), (34, 46), (34, 47), (34,
    48), (34, 49), (34, 50), (34, 51), (34, 52), (34, 53), (34, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(34, 55), (34, 56), (34, 57), (34, 58), (34, 59), (34, 60), (34, 61), (34,
    62), (34, 63), (34, 64), (34, 65), (34, 66), (34, 67), (34, 68), (34, 69), (34, 70), (34,
    71), (34, 72), (34, 73), (34, 74), (34, 75), (34, 76), (34, 77), (34, 78), (34, 79), (34,
    80), (34, 81), (34, 82), (34, 83), (34, 84), (34, 85), (34, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(34, 87), (34, 88), (34, 89), (34, 90), (34, 91), (36, 36), (36, 37), (36,
    39), (36, 41), (36, 42), (36, 43), (36, 45), (36, 46), (36, 49), (36, 50), (36, 51), (36,
    52), (36, 54), (36, 55), (36, 56), (36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36,
    62), (36, 63), (36, 64), (36, 65), (36, 66), (36, 67), (36, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(36, 81), (36, 82), (36, 84), (36, 85), (36, 87), (36, 88), (36, 89), (36,
    91), (37, 37), (37, 38), (37, 39), (37, 40), (37, 41), (37, 42), (37, 43), (37, 44), (37,
    45), (37, 46), (37, 47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37, 53), (37,
    54), (37, 55), (37, 56), (37, 57), (37, 58), (37, 59), (37, 60)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(37, 61), (37, 62), (37, 63), (37, 64), (37, 65), (37, 66), (37, 67), (37,
    68), (37, 69), (37, 70), (37, 71), (37, 72), (37, 73), (37, 74), (37, 75), (37, 76), (37,
    77), (37, 78), (37, 79), (37, 80), (37, 81), (37, 82), (37, 83), (37, 84), (37, 85), (37,
    86), (37, 87), (37, 88), (37, 89), (37, 90), (37, 91), (39, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(39, 40), (39, 41), (39, 42), (39, 43), (39, 44), (39, 45), (39, 46), (39,
    47), (39, 48), (39, 49), (39, 50), (39, 51), (39, 52), (39, 53), (39, 54), (39, 55), (39,
    56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 61), (39, 62), (39, 63), (39, 64), (39,
    65), (39, 66), (39, 67), (39, 68), (39, 69), (39, 70), (39, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(39, 72), (39, 73), (39, 74), (39, 75), (39, 76), (39, 77), (39, 78), (39,
    79), (39, 80), (39, 81), (39, 82), (39, 83), (39, 84), (39, 85), (39, 86), (39, 87), (39,
    88), (39, 89), (39, 90), (39, 91), (41, 41), (41, 42), (41, 43), (41, 45), (41, 46), (41,
    49), (41, 50), (41, 51), (41, 52), (41, 54), (41, 55), (41, 56)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(41, 57), (41, 58), (41, 59), (41, 60), (41, 61), (41, 62), (41, 63), (41,
    64), (41, 65), (41, 66), (41, 67), (41, 79), (41, 81), (41, 82), (41, 84), (41, 85), (41,
    87), (41, 88), (41, 89), (41, 91), (42, 42), (42, 43), (42, 45), (42, 46), (42, 49), (42,
    50), (42, 51), (42, 52), (42, 54), (42, 55), (42, 56), (42, 57)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(42, 58), (42, 59), (42, 60), (42, 61), (42, 62), (42, 63), (42, 64), (42,
    65), (42, 66), (42, 67), (42, 79), (42, 81), (42, 82), (42, 84), (42, 85), (42, 87), (42,
    88), (42, 89), (42, 91), (43, 43), (43, 44), (43, 45), (43, 46), (43, 47), (43, 48), (43,
    49), (43, 50), (43, 51), (43, 52), (43, 53), (43, 54), (43, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(43, 56), (43, 57), (43, 58), (43, 59), (43, 60), (43, 61), (43, 62), (43,
    63), (43, 64), (43, 65), (43, 66), (43, 67), (43, 68), (43, 69), (43, 70), (43, 71), (43,
    72), (43, 73), (43, 74), (43, 75), (43, 76), (43, 77), (43, 78), (43, 79), (43, 80), (43,
    81), (43, 82), (43, 83), (43, 84), (43, 85), (43, 86), (43, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(43, 88), (43, 89), (43, 90), (43, 91), (58, 59), (63, 64), (79, 79), (79,
    80), (79, 82), (79, 83), (79, 85), (79, 86), (79, 88), (79, 89), (79, 90), (82, 82), (82,
    83), (82, 85), (82, 86), (82, 88), (82, 89), (82, 90), (85, 85), (85, 86), (85, 88), (85,
    89), (85, 90), (88, 88), (88, 89), (89, 89), (89, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672, page0704, page0736, page0768, page0800, page0832,
    page0864, page0896, page0928, page0960, page0992]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "511657600292211096947842617510320587497890421130686399592538624098698\
    9694733311529885495105906146695295744423640351069711053000728950536429279240524346187064\
    5151247624410496996213189389106282753")
    ,
    (certificateNumeral% "517360302998888101693753442183482203954511376485728254760609710955459\
    2960251296718052496338477702900241921275437040495183835420972425539536152446399643848455\
    8211005507494092178940886547494355200")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 92),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block100
end
end
end

/- EN.Certificate.ReplayFlagActions.Block100.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;1:1;2:;3:;4:;5:;4:1;5:1;6:;7:;8:;9:;10:;\
    9:1;10:1;11:;12:;13:;13:1;14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;\
    31:;32:;33:;34:;35:;36:;37:;38:;16:1;17:1;20:1;21:1;18:1;19:1;22:1;23:1;25:1;24:1;26:1;27:1;28\
    :1;30:1;29:1;31:1;32:1;33:1;35:1;34:1;36:1;37:1;38:1;39:;40:;40:1;41:;41:1;42:;43:;43:1;44:;45\
    :;45:1;46:;47:;47:1;48:;49:;49:1;50:;51:;51:1;52:;53:;54:;54:1"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 92) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 92, RouteRow000Check j :=
  Scan000325.checkRow (w := 92) RouteRow000 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 92) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 92 := @Nat.sub_lt_sub_right j.val 92 0 h j.isLt
  let k : Fin 92 := ⟨j.val - 0, hj⟩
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
    0;51:10;50:00;51:00;52:00;54:10;53:00;54:00"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 91) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 91, RouteRow001Check j :=
  Scan000325.checkRow (w := 91) RouteRow001 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 92) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 91 := @Nat.sub_lt_sub_right j.val 92 1 h j.isLt
  let k : Fin 91 := ⟨j.val - 1, hj⟩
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
    01;47:0;47:01;46:0;49:0;49:01;48:0;51:0;51:01;50:0;52:0;54:0;54:01;53:0"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 90) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 90, RouteRow002Check j :=
  Scan000325.checkRow (w := 90) RouteRow002 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 92) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 90 := @Nat.sub_lt_sub_right j.val 92 2 h j.isLt
  let k : Fin 90 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "55:;56:;57:;58:;57:1;58:1;59:;60:;61:;62:;\
    63:;62:1;63:1;64:;65:;66:;66:1;67:;68:;69:;70:;71:;72:;73:;74:;75:;76:;77:;78:;79:;80:;81:\
    \x3b82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;69:1;70:1;73:1;74:1;71:1;72:1;75:1;76:1;78:1;7\
    7:1;79:1;80:1;81:1;83:1;82:1;84:1;85:1;86:1;88:1;87:1;89:1;90:1;91:1;92:;93:;93:1;94:;94:1\
    \x3b95:;96:;96:1;97:;98:;98:1;99:;100:;100:1;101:;102:;102:1;103:;104:;104:1;105:;106:;107\
    :;107:1"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 89) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 89, RouteRow003Check j :=
  Scan000325.checkRow (w := 89) RouteRow003 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 92) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 89 := @Nat.sub_lt_sub_right j.val 92 3 h j.isLt
  let k : Fin 89 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "108:;109:;110:;109:1;110:1;111:;112:;113:;\
    114:;115:;114:1;115:1;116:;117:;118:;118:1;119:;120:;121:;122:;123:;124:;125:;126:;127:;12\
    8:;129:;130:;131:;132:;133:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;121:1;122:1;\
    125:1;126:1;123:1;124:1;127:1;128:1;130:1;129:1;131:1;132:1;133:1;135:1;134:1;136:1;137:1;\
    138:1;140:1;139:1;141:1;142:1;143:1;144:;145:;145:1;146:;146:1;147:;148:;148:1;149:;150:;1\
    50:1;151:;152:;152:1;153:;154:;154:1;155:;156:;156:1;157:;158:;159:;159:1"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 88) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 88, RouteRow004Check j :=
  Scan000325.checkRow (w := 88) RouteRow004 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 92) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 88 := @Nat.sub_lt_sub_right j.val 92 4 h j.isLt
  let k : Fin 88 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "55:00;56:00;57:00;58:00;59:00;71:10;72:10;69:1\
    0;70:10;73:10;74:10;75:10;77:10;76:10;78:10;79:10;80:10;62:10;63:10;60:00;61:00;62:00;63:00;64\
    :00;66:10;65:00;66:00;67:00;68:00;82:10;81:10;83:10;85:10;84:10;87:10;86:10;88:10;89:10;91:10;\
    90:10;73:00;74:00;69:00;70:00;71:00;72:00;75:00;78:00;76:00;77:00;79:00;80:00;93:10;92:00;93:0\
    0;94:10;94:00;96:10;95:00;96:00;97:00;98:10;98:00;83:00;81:00;82:00;84:00;85:00;88:00;86:00;87\
    :00;89:00;90:00;91:00;100:10;99:00;100:00;102:10;101:00;102:00;104:10;103:00;104:00;105:00;107\
    :10;106:00;107:00"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 87) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 87, RouteRow005Check j :=
  Scan000325.checkRow (w := 87) RouteRow005 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 92) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 87 := @Nat.sub_lt_sub_right j.val 92 5 h j.isLt
  let k : Fin 87 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "108:00;109:00;110:00;111:00;123:10;124:10;\
    121:10;122:10;125:10;126:10;127:10;129:10;128:10;130:10;131:10;132:10;114:10;115:10;112:00\
    \x3b113:00;114:00;115:00;116:00;118:10;117:00;118:00;119:00;120:00;134:10;133:10;135:10;13\
    7:10;136:10;139:10;138:10;140:10;141:10;143:10;142:10;125:00;126:00;121:00;122:00;123:00;1\
    24:00;127:00;130:00;128:00;129:00;131:00;132:00;145:10;144:00;145:00;146:10;146:00;148:10;\
    147:00;148:00;149:00;150:10;150:00;135:00;133:00;134:00;136:00;137:00;140:00;138:00;139:00\
    \x3b141:00;142:00;143:00;152:10;151:00;152:00;154:10;153:00;154:00;156:10;155:00;156:00;15\
    7:00;159:10;158:00;159:00"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 86) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 86, RouteRow006Check j :=
  Scan000325.checkRow (w := 86) RouteRow006 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 92) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 86 := @Nat.sub_lt_sub_right j.val 92 6 h j.isLt
  let k : Fin 86 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "55:0;56:0;59:0;71:0;72:0;73:0;74:0;69:0;70\
    :0;75:0;77:0;78:0;76:0;79:0;80:0;73:01;74:01;71:01;72:01;69:01;70:01;75:01;78:01;77:01;76:\
    01;79:01;80:01;93:0;93:01;92:0;94:0;94:01;96:0;96:01;95:0;97:0;98:0;98:01;62:0;63:0;62:01;\
    63:01;60:0;61:0;64:0;66:0;66:01;65:0;67:0;68:0;82:0;83:0;81:0;85:0;84:0;87:0;88:0;86:0;89:\
    0;91:0;90:0;83:01;82:01;81:01;85:01;84:01;88:01;87:01;86:01;89:01;91:01;90:01;100:0;100:01\
    \x3b99:0;102:0;102:01;101:0;104:0;104:01;103:0;105:0;107:0;107:01;106:0"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 85) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 85, RouteRow007Check j :=
  Scan000325.checkRow (w := 85) RouteRow007 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 92) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 85 := @Nat.sub_lt_sub_right j.val 92 7 h j.isLt
  let k : Fin 85 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "108:0;111:0;123:0;124:0;125:0;126:0;121:0;122:\
    0;127:0;129:0;130:0;128:0;131:0;132:0;125:01;126:01;123:01;124:01;121:01;122:01;127:01;130:01;\
    129:01;128:01;131:01;132:01;145:0;145:01;144:0;146:0;146:01;148:0;148:01;147:0;149:0;150:0;150\
    :01;114:0;115:0;114:01;115:01;112:0;113:0;116:0;118:0;118:01;117:0;119:0;120:0;134:0;135:0;133\
    :0;137:0;136:0;139:0;140:0;138:0;141:0;143:0;142:0;135:01;134:01;133:01;137:01;136:01;140:01;1\
    39:01;138:01;141:01;143:01;142:01;152:0;152:01;151:0;154:0;154:01;153:0;156:0;156:01;155:0;157\
    :0;159:0;159:01;158:0"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 84) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 84, RouteRow008Check j :=
  Scan000325.checkRow (w := 84) RouteRow008 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 92) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 84 := @Nat.sub_lt_sub_right j.val 92 8 h j.isLt
  let k : Fin 84 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "160:;161:;162:;163:;164:;163:1;164:1;165:;\
    166:;167:;167:1;168:;169:;163:10;164:10;161:00;162:00;163:00;164:00;165:00;167:10;166:00;1\
    67:00;168:00;169:00;170:;170:10;171:;172:;172:10;173:;173:10;174:;175:;176:;176:10;163:0;1\
    64:0;163:01;164:01;161:0;162:0;165:0;167:0;167:01;166:0;168:0;169:0;170:1;171:0;170:0;172:\
    1;172:0;173:1;174:0;173:0;175:0;176:1;176:0;171:00;170:00;170:01;172:00;172:01;174:00;173:\
    00;173:01;175:00;176:00;176:01;177:;177:00;177:0;178:;178:00;178:0;179:;179:00;179:0;180:;\
    181:;181:00;181:0"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 83) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 83, RouteRow009Check j :=
  Scan000325.checkRow (w := 83) RouteRow009 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 92) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 83 := @Nat.sub_lt_sub_right j.val 92 9 h j.isLt
  let k : Fin 83 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "182:;183:;184:;185:;184:1;185:1;186:;187:;\
    188:;188:1;189:;190:;191:;192:;193:;194:;195:;196:;197:;198:;199:;200:;201:;202:;203:;204:\
    \x3b205:;206:;207:;208:;209:;210:;211:;212:;213:;191:1;192:1;195:1;196:1;193:1;194:1;197:1\
    \x3b198:1;200:1;199:1;201:1;202:1;203:1;205:1;204:1;206:1;207:1;208:1;210:1;209:1;211:1;21\
    2:1;213:1;214:;215:;215:1;216:;216:1;217:;218:;218:1;219:;220:;220:1;221:;222:;222:1;223:;\
    224:;224:1;225:;226:;226:1;227:;228:;229:;229:1"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 82) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 82, RouteRow010Check j :=
  Scan000325.checkRow (w := 82) RouteRow010 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 92) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 82 := @Nat.sub_lt_sub_right j.val 92 10 h j.isLt
  let k : Fin 82 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "230:;231:;232:;231:1;232:1;233:;234:;235:;\
    235:1;236:;237:;238:;239:;240:;241:;242:;243:;244:;245:;246:;247:;248:;249:;250:;251:;252:\
    \x3b253:;254:;255:;256:;257:;258:;259:;260:;238:1;239:1;242:1;243:1;240:1;241:1;244:1;245:\
    1;247:1;246:1;248:1;249:1;250:1;252:1;251:1;253:1;254:1;255:1;257:1;256:1;258:1;259:1;260:\
    1;261:;262:;262:1;263:;263:1;264:;265:;265:1;266:;267:;267:1;268:;269:;269:1;270:;271:;271\
    :1;272:;273:;273:1;274:;275:;276:;276:1"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 81) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 81, RouteRow011Check j :=
  Scan000325.checkRow (w := 81) RouteRow011 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 92) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 81 := @Nat.sub_lt_sub_right j.val 92 11 h j.isLt
  let k : Fin 81 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "277:;278:;279:;280:;281:;282:;283:;284:;28\
    5:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301:;302:;30\
    3:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;318:;319:;320:;32\
    1:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;336:;337:;338:;33\
    9:;340:;341:;342:;343:;344:;345:;346:;347:;348:;349:;350:;351:;352:;353:;354:;355:;356:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 80) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 80, RouteRow012Check j :=
  Scan000325.checkRow (w := 80) RouteRow012 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 92) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 80 := @Nat.sub_lt_sub_right j.val 92 12 h j.isLt
  let k : Fin 80 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "357:;358:;359:;360:;361:;362:;363:;364:;36\
    5:;366:;367:;368:;369:;370:;371:;372:;373:;374:;375:;376:;377:;378:;379:;380:;381:;382:;38\
    3:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;394:;395:;396:;397:;398:;399:;400:;40\
    1:;402:;403:;404:;405:;406:;407:;408:;409:;410:;411:;412:;413:;414:;415:;416:;417:;418:;41\
    9:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;433:;434:;435:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 79) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 79, RouteRow013Check j :=
  Scan000325.checkRow (w := 79) RouteRow013 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 92) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 79 := @Nat.sub_lt_sub_right j.val 92 13 h j.isLt
  let k : Fin 79 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "277:1;278:1;281:1;282:1;284:1;283:1;285:1;286:\
    1;310:1;311:1;314:1;315:1;312:1;313:1;316:1;317:1;319:1;318:1;320:1;321:1;322:1;324:1;323:1;32\
    5:1;326:1;327:1;329:1;328:1;330:1;331:1;332:1;287:1;288:1;291:1;292:1;289:1;290:1;293:1;294:1;\
    296:1;295:1;297:1;298:1;299:1;301:1;300:1;302:1;303:1;304:1;306:1;305:1;307:1;308:1;309:1;333:\
    1;335:1;334:1;337:1;336:1;338:1;340:1;339:1;341:1;343:1;342:1;344:1;346:1;345:1;347:1;349:1;34\
    8:1;350:1;352:1;351:1;353:1;354:1;356:1;355:1"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 78) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 78, RouteRow014Check j :=
  Scan000325.checkRow (w := 78) RouteRow014 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 92) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 78 := @Nat.sub_lt_sub_right j.val 92 14 h j.isLt
  let k : Fin 78 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "357:1;360:1;361:1;363:1;362:1;364:1;365:1;389:\
    1;390:1;393:1;394:1;391:1;392:1;395:1;396:1;398:1;397:1;399:1;400:1;401:1;403:1;402:1;404:1;40\
    5:1;406:1;408:1;407:1;409:1;410:1;411:1;366:1;367:1;370:1;371:1;368:1;369:1;372:1;373:1;375:1;\
    374:1;376:1;377:1;378:1;380:1;379:1;381:1;382:1;383:1;385:1;384:1;386:1;387:1;388:1;412:1;414:\
    1;413:1;416:1;415:1;417:1;419:1;418:1;420:1;422:1;421:1;423:1;425:1;424:1;426:1;428:1;427:1;42\
    9:1;431:1;430:1;432:1;433:1;435:1;434:1"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 77) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 77, RouteRow015Check j :=
  Scan000325.checkRow (w := 77) RouteRow015 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 92) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 77 := @Nat.sub_lt_sub_right j.val 92 15 h j.isLt
  let k : Fin 77 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "436:;437:;438:;438:1;439:;440:;441:;442:;4\
    43:;444:;445:;446:;447:;448:;449:;450:;451:;452:;453:;454:;455:;456:;457:;458:;459:;460:;4\
    61:;462:;463:;441:1;442:1;445:1;446:1;443:1;444:1;447:1;448:1;450:1;449:1;451:1;452:1;453:\
    1;455:1;454:1;456:1;457:1;458:1;460:1;459:1;461:1;462:1;463:1;464:;465:;465:1;466:;466:1;4\
    67:;468:;468:1;469:;470:;470:1;471:;472:;472:1;473:;474:;474:1;475:;476:;476:1;477:;478:;4\
    79:;479:1"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 76) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 76, RouteRow016Check j :=
  Scan000325.checkRow (w := 76) RouteRow016 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 92) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 76 := @Nat.sub_lt_sub_right j.val 92 16 h j.isLt
  let k : Fin 76 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "480:;481:;481:1;482:;483:;484:;485:;486:;4\
    87:;488:;489:;490:;491:;492:;493:;494:;495:;496:;497:;498:;499:;500:;501:;502:;503:;504:;5\
    05:;506:;484:1;485:1;488:1;489:1;486:1;487:1;490:1;491:1;493:1;492:1;494:1;495:1;496:1;498\
    :1;497:1;499:1;500:1;501:1;503:1;502:1;504:1;505:1;506:1;507:;508:;508:1;509:;509:1;510:;5\
    11:;511:1;512:;513:;513:1;514:;515:;515:1;516:;517:;517:1;518:;519:;519:1;520:;521:;522:;5\
    22:1"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 75) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 75, RouteRow017Check j :=
  Scan000325.checkRow (w := 75) RouteRow017 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 92) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 75 := @Nat.sub_lt_sub_right j.val 92 17 h j.isLt
  let k : Fin 75 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "523:;524:;525:;526:;527:;528:;529:;530:;53\
    1:;532:;533:;534:;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545:;546:;547:;548:;54\
    9:;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;56\
    7:;568:;569:;570:;571:;572:;573:;574:;575:;576:;577:;578:;579:;580:;581:;582:;583:;584:;58\
    5:;586:;587:;588:;589:;590:;591:;592:;593:;594:;595:;596:"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 74) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 74, RouteRow018Check j :=
  Scan000325.checkRow (w := 74) RouteRow018 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 92) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 74 := @Nat.sub_lt_sub_right j.val 92 18 h j.isLt
  let k : Fin 74 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "523:1;525:1;526:1;550:1;551:1;554:1;555:1;552:\
    1;553:1;556:1;557:1;559:1;558:1;560:1;561:1;562:1;564:1;563:1;565:1;566:1;567:1;569:1;568:1;57\
    0:1;571:1;572:1;527:1;528:1;531:1;532:1;529:1;530:1;533:1;534:1;536:1;535:1;537:1;538:1;539:1;\
    541:1;540:1;542:1;543:1;544:1;546:1;545:1;547:1;548:1;549:1;573:1;575:1;574:1;577:1;576:1;578:\
    1;580:1;579:1;581:1;583:1;582:1;584:1;586:1;585:1;587:1;589:1;588:1;590:1;592:1;591:1;593:1;59\
    4:1;596:1;595:1"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 73) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 73, RouteRow019Check j :=
  Scan000325.checkRow (w := 73) RouteRow019 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 92) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 73 := @Nat.sub_lt_sub_right j.val 92 19 h j.isLt
  let k : Fin 73 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "597:;598:;599:;600:;601:;602:;603:;604:;605:;6\
    06:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;619:;620:;621:;599:1;600:1;603\
    :1;604:1;601:1;602:1;605:1;606:1;608:1;607:1;609:1;610:1;611:1;613:1;612:1;614:1;615:1;616:1;6\
    18:1;617:1;619:1;620:1;621:1;622:;623:;623:1;624:;624:1;625:;626:;626:1;627:;628:;628:1;629:;6\
    30:;630:1;631:;632:;632:1;633:;634:;634:1;635:;636:;637:;637:1"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 72) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 72, RouteRow020Check j :=
  Scan000325.checkRow (w := 72) RouteRow020 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 92) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 72 := @Nat.sub_lt_sub_right j.val 92 20 h j.isLt
  let k : Fin 72 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "638:;639:;640:;641:;642:;643:;644:;645:;646:;6\
    47:;648:;649:;650:;651:;652:;653:;654:;655:;656:;657:;658:;659:;660:;661:;639:1;640:1;643:1;64\
    4:1;641:1;642:1;645:1;646:1;648:1;647:1;649:1;650:1;651:1;653:1;652:1;654:1;655:1;656:1;658:1;\
    657:1;659:1;660:1;661:1;662:;663:;663:1;664:;664:1;665:;666:;666:1;667:;668:;668:1;669:;670:;6\
    70:1;671:;672:;672:1;673:;674:;674:1;675:;676:;677:;677:1"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 71) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 71, RouteRow021Check j :=
  Scan000325.checkRow (w := 71) RouteRow021 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 92) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 71 := @Nat.sub_lt_sub_right j.val 92 21 h j.isLt
  let k : Fin 71 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "277:10;278:10;678:;679:;279:10;280:10;281:\
    10;283:10;282:10;284:10;285:10;286:10;300:10;299:10;301:10;303:10;302:10;305:10;304:10;306\
    :10;307:10;309:10;308:10;312:10;313:10;310:10;311:10;314:10;315:10;316:10;318:10;317:10;31\
    9:10;320:10;321:10;334:10;333:10;335:10;336:10;337:10;339:10;338:10;340:10;341:10;342:10;3\
    43:10;323:10;322:10;324:10;325:10;326:10;328:10;327:10;329:10;330:10;331:10;332:10;345:10;\
    344:10;346:10;348:10;347:10;349:10;351:10;350:10;352:10;353:10;355:10;354:10;356:10"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 70) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 70, RouteRow022Check j :=
  Scan000325.checkRow (w := 70) RouteRow022 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 92) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 70 := @Nat.sub_lt_sub_right j.val 92 22 h j.isLt
  let k : Fin 70 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "357:10;680:;681:;358:10;359:10;360:10;362:\
    10;361:10;363:10;364:10;365:10;379:10;378:10;380:10;382:10;381:10;384:10;383:10;385:10;386\
    :10;388:10;387:10;391:10;392:10;389:10;390:10;393:10;394:10;395:10;397:10;396:10;398:10;39\
    9:10;400:10;413:10;412:10;414:10;415:10;416:10;418:10;417:10;419:10;420:10;421:10;422:10;4\
    02:10;401:10;403:10;404:10;405:10;407:10;406:10;408:10;409:10;410:10;411:10;424:10;423:10;\
    425:10;427:10;426:10;428:10;430:10;429:10;431:10;432:10;434:10;433:10;435:10"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 69) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 69, RouteRow023Check j :=
  Scan000325.checkRow (w := 69) RouteRow023 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 92) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 69 := @Nat.sub_lt_sub_right j.val 92 23 h j.isLt
  let k : Fin 69 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "182:00;183:00;184:00;185:00;186:00;188:10;\
    187:00;188:00;189:00;190:00;204:10;203:10;205:10;207:10;206:10;209:10;208:10;210:10;211:10\
    \x3b213:10;212:10;195:00;196:00;191:00;192:00;193:00;194:00;197:00;200:00;198:00;199:00;20\
    1:00;202:00;215:10;214:00;215:00;216:10;216:00;218:10;217:00;218:00;219:00;220:10;220:00;2\
    05:00;203:00;204:00;206:00;207:00;210:00;208:00;209:00;211:00;212:00;213:00;222:10;221:00;\
    222:00;224:10;223:00;224:00;226:10;225:00;226:00;227:00;229:10;228:00;229:00"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 68) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 68, RouteRow024Check j :=
  Scan000325.checkRow (w := 68) RouteRow024 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 92) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 68 := @Nat.sub_lt_sub_right j.val 92 24 h j.isLt
  let k : Fin 68 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "230:00;231:00;232:00;233:00;235:10;234:00;\
    235:00;236:00;237:00;251:10;250:10;252:10;254:10;253:10;256:10;255:10;257:10;258:10;260:10\
    \x3b259:10;242:00;243:00;238:00;239:00;240:00;241:00;244:00;247:00;245:00;246:00;248:00;24\
    9:00;262:10;261:00;262:00;263:10;263:00;265:10;264:00;265:00;266:00;267:10;267:00;252:00;2\
    50:00;251:00;253:00;254:00;257:00;255:00;256:00;258:00;259:00;260:00;269:10;268:00;269:00;\
    271:10;270:00;271:00;273:10;272:00;273:00;274:00;276:10;275:00;276:00"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 67) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 67, RouteRow025Check j :=
  Scan000325.checkRow (w := 67) RouteRow025 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 92) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 67 := @Nat.sub_lt_sub_right j.val 92 25 h j.isLt
  let k : Fin 67 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "277:00;278:00;281:00;284:00;282:00;283:00;\
    285:00;286:00;324:00;322:00;323:00;326:00;325:00;329:00;327:00;328:00;330:00;332:00;331:00\
    \x3b291:00;292:00;287:00;288:00;289:00;290:00;293:00;296:00;294:00;295:00;297:00;298:00;33\
    5:00;333:00;334:00;337:00;336:00;340:00;338:00;339:00;341:00;343:00;342:00;301:00;299:00;3\
    00:00;302:00;303:00;306:00;304:00;305:00;307:00;308:00;309:00;346:00;344:00;345:00;349:00;\
    347:00;348:00;352:00;350:00;351:00;353:00;356:00;354:00;355:00"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 66) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 66, RouteRow026Check j :=
  Scan000325.checkRow (w := 66) RouteRow026 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 92) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 66 := @Nat.sub_lt_sub_right j.val 92 26 h j.isLt
  let k : Fin 66 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "357:00;360:00;363:00;361:00;362:00;364:00;\
    365:00;403:00;401:00;402:00;405:00;404:00;408:00;406:00;407:00;409:00;411:00;410:00;370:00\
    \x3b371:00;366:00;367:00;368:00;369:00;372:00;375:00;373:00;374:00;376:00;377:00;414:00;41\
    2:00;413:00;416:00;415:00;419:00;417:00;418:00;420:00;422:00;421:00;380:00;378:00;379:00;3\
    81:00;382:00;385:00;383:00;384:00;386:00;387:00;388:00;425:00;423:00;424:00;428:00;426:00;\
    427:00;431:00;429:00;430:00;432:00;435:00;433:00;434:00"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 65) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 65, RouteRow027Check j :=
  Scan000325.checkRow (w := 65) RouteRow027 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 92) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 65 := @Nat.sub_lt_sub_right j.val 92 27 h j.isLt
  let k : Fin 65 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "436:00;438:10;437:00;438:00;439:00;440:00;\
    454:10;453:10;455:10;457:10;456:10;459:10;458:10;460:10;461:10;463:10;462:10;445:00;446:00\
    \x3b441:00;442:00;443:00;444:00;447:00;450:00;448:00;449:00;451:00;452:00;465:10;464:00;46\
    5:00;466:10;466:00;468:10;467:00;468:00;469:00;470:10;470:00;455:00;453:00;454:00;456:00;4\
    57:00;460:00;458:00;459:00;461:00;462:00;463:00;472:10;471:00;472:00;474:10;473:00;474:00;\
    476:10;475:00;476:00;477:00;479:10;478:00;479:00"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 64) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 64, RouteRow028Check j :=
  Scan000325.checkRow (w := 64) RouteRow028 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 92) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 64 := @Nat.sub_lt_sub_right j.val 92 28 h j.isLt
  let k : Fin 64 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "523:10;682:;524:10;525:10;526:10;540:10;53\
    9:10;541:10;543:10;542:10;545:10;544:10;546:10;547:10;549:10;548:10;552:10;553:10;550:10;5\
    51:10;554:10;555:10;556:10;558:10;557:10;559:10;560:10;561:10;574:10;573:10;575:10;576:10;\
    577:10;579:10;578:10;580:10;581:10;582:10;583:10;563:10;562:10;564:10;565:10;566:10;568:10\
    \x3b567:10;569:10;570:10;571:10;572:10;585:10;584:10;586:10;588:10;587:10;589:10;591:10;59\
    0:10;592:10;593:10;595:10;594:10;596:10"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 63) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 63, RouteRow029Check j :=
  Scan000325.checkRow (w := 63) RouteRow029 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 92) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 63 := @Nat.sub_lt_sub_right j.val 92 29 h j.isLt
  let k : Fin 63 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "480:00;481:00;482:00;483:00;497:10;496:10;\
    498:10;500:10;499:10;502:10;501:10;503:10;504:10;506:10;505:10;488:00;489:00;484:00;485:00\
    \x3b486:00;487:00;490:00;493:00;491:00;492:00;494:00;495:00;508:10;507:00;508:00;509:10;50\
    9:00;511:10;510:00;511:00;512:00;513:10;513:00;498:00;496:00;497:00;499:00;500:00;503:00;5\
    01:00;502:00;504:00;505:00;506:00;515:10;514:00;515:00;517:10;516:00;517:00;519:10;518:00;\
    519:00;520:00;522:10;521:00;522:00"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 62) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 62, RouteRow030Check j :=
  Scan000325.checkRow (w := 62) RouteRow030 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 92) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 62 := @Nat.sub_lt_sub_right j.val 92 30 h j.isLt
  let k : Fin 62 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "523:00;525:00;526:00;564:00;562:00;563:00;\
    566:00;565:00;569:00;567:00;568:00;570:00;572:00;571:00;531:00;532:00;527:00;528:00;529:00\
    \x3b530:00;533:00;536:00;534:00;535:00;537:00;538:00;575:00;573:00;574:00;577:00;576:00;58\
    0:00;578:00;579:00;581:00;583:00;582:00;541:00;539:00;540:00;542:00;543:00;546:00;544:00;5\
    45:00;547:00;548:00;549:00;586:00;584:00;585:00;589:00;587:00;588:00;592:00;590:00;591:00;\
    593:00;596:00;594:00;595:00"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 61) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 61, RouteRow031Check j :=
  Scan000325.checkRow (w := 61) RouteRow031 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 92) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 61 := @Nat.sub_lt_sub_right j.val 92 31 h j.isLt
  let k : Fin 61 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "597:00;598:00;612:10;611:10;613:10;615:10;\
    614:10;617:10;616:10;618:10;619:10;621:10;620:10;603:00;604:00;599:00;600:00;601:00;602:00\
    \x3b605:00;608:00;606:00;607:00;609:00;610:00;623:10;622:00;623:00;624:10;624:00;626:10;62\
    5:00;626:00;627:00;628:10;628:00;613:00;611:00;612:00;614:00;615:00;618:00;616:00;617:00;6\
    19:00;620:00;621:00;630:10;629:00;630:00;632:10;631:00;632:00;634:10;633:00;634:00;635:00;\
    637:10;636:00;637:00"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 60) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 60, RouteRow032Check j :=
  Scan000325.checkRow (w := 60) RouteRow032 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 92) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 60 := @Nat.sub_lt_sub_right j.val 92 32 h j.isLt
  let k : Fin 60 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "638:00;652:10;651:10;653:10;655:10;654:10;\
    657:10;656:10;658:10;659:10;661:10;660:10;643:00;644:00;639:00;640:00;641:00;642:00;645:00\
    \x3b648:00;646:00;647:00;649:00;650:00;663:10;662:00;663:00;664:10;664:00;666:10;665:00;66\
    6:00;667:00;668:10;668:00;653:00;651:00;652:00;654:00;655:00;658:00;656:00;657:00;659:00;6\
    60:00;661:00;670:10;669:00;670:00;672:10;671:00;672:00;674:10;673:00;674:00;675:00;677:10;\
    676:00;677:00"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 59) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 59, RouteRow033Check j :=
  Scan000325.checkRow (w := 59) RouteRow033 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 92) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 59 := @Nat.sub_lt_sub_right j.val 92 33 h j.isLt
  let k : Fin 59 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "683:;684:;685:;686:;687:;688:;689:;690:;69\
    1:;692:;693:;694:;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;707:;708:;70\
    9:;710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;724:;725:;726:;72\
    7:;728:;729:;730:;731:;732:;733:;734:;735:;736:;737:;738:;739:;740:"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 58) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 58, RouteRow034Check j :=
  Scan000325.checkRow (w := 58) RouteRow034 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 92) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 58 := @Nat.sub_lt_sub_right j.val 92 34 h j.isLt
  let k : Fin 58 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "683:10;685:10;687:10;686:10;689:10;688:10;\
    690:10;691:10;693:10;692:10;696:10;697:10;694:10;695:10;698:10;699:10;700:10;702:10;701:10\
    \x3b703:10;704:10;705:10;718:10;717:10;719:10;720:10;721:10;723:10;722:10;724:10;725:10;72\
    6:10;727:10;707:10;706:10;708:10;709:10;710:10;712:10;711:10;713:10;714:10;715:10;716:10;7\
    29:10;728:10;730:10;732:10;731:10;733:10;735:10;734:10;736:10;737:10;739:10;738:10;740:10"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 57) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 57, RouteRow035Check j :=
  Scan000325.checkRow (w := 57) RouteRow035 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 92) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 57 := @Nat.sub_lt_sub_right j.val 92 35 h j.isLt
  let k : Fin 57 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "741:;742:;742:10;743:;743:10;744:;745:;746\
    :;746:10;747:;748:;747:10;748:10;749:;750:;751:;752:;752:10;753:;754:;755:;756:;757:;758:;\
    759:;760:;761:;762:;763:;764:;765:;766:;757:10;756:10;758:10;759:10;760:10;762:10;761:10;7\
    63:10;764:10;765:10;766:10;767:;767:10;768:;769:;769:10;770:;771:;771:10;772:;773:;774:;77\
    4:10;775:"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 56) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 56, RouteRow036Check j :=
  Scan000325.checkRow (w := 56) RouteRow036 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 92) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 56 := @Nat.sub_lt_sub_right j.val 92 36 h j.isLt
  let k : Fin 56 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "776:;777:;778:;779:;780:;781:;782:;783:;78\
    4:;785:;786:;787:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;798:;799:;800:;801:;80\
    2:;803:;804:;805:;806:;807:;808:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;82\
    0:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 55) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 55, RouteRow037Check j :=
  Scan000325.checkRow (w := 55) RouteRow037 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 92) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 55 := @Nat.sub_lt_sub_right j.val 92 37 h j.isLt
  let k : Fin 55 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "776:10;779:10;778:10;780:10;781:10;783:10;\
    782:10;786:10;787:10;784:10;785:10;788:10;789:10;790:10;792:10;791:10;793:10;794:10;795:10\
    \x3b808:10;807:10;809:10;810:10;811:10;813:10;812:10;814:10;815:10;816:10;817:10;797:10;79\
    6:10;798:10;799:10;800:10;802:10;801:10;803:10;804:10;805:10;806:10;819:10;818:10;820:10;8\
    22:10;821:10;823:10;825:10;824:10;826:10;827:10;829:10;828:10;830:10"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 54) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 54, RouteRow038Check j :=
  Scan000325.checkRow (w := 54) RouteRow038 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 92) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 54 := @Nat.sub_lt_sub_right j.val 92 38 h j.isLt
  let k : Fin 54 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "831:;832:;833:;834:;835:;836:;837:;838:;83\
    9:;840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;852:;853:;854:;855:;856:;85\
    7:;858:;859:;860:;861:;862:;863:;864:;865:;866:;867:;868:;869:;870:;871:;872:;873:;874:;87\
    5:;876:;877:;878:;879:;880:;881:;882:;883:"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 53) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 53, RouteRow039Check j :=
  Scan000325.checkRow (w := 53) RouteRow039 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 92) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 53 := @Nat.sub_lt_sub_right j.val 92 39 h j.isLt
  let k : Fin 53 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "831:10;833:10;834:10;836:10;835:10;839:10;\
    840:10;837:10;838:10;841:10;842:10;843:10;845:10;844:10;846:10;847:10;848:10;861:10;860:10\
    \x3b862:10;863:10;864:10;866:10;865:10;867:10;868:10;869:10;870:10;850:10;849:10;851:10;85\
    2:10;853:10;855:10;854:10;856:10;857:10;858:10;859:10;872:10;871:10;873:10;875:10;874:10;8\
    76:10;878:10;877:10;879:10;880:10;882:10;881:10;883:10"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 52) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 52, RouteRow040Check j :=
  Scan000325.checkRow (w := 52) RouteRow040 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow040Valid (j : Fin 92) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 52 := @Nat.sub_lt_sub_right j.val 92 40 h j.isLt
  let k : Fin 52 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 40, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "884:;885:;886:;886:10;887:;888:;887:10;888:10;\
    889:;890:;891:;892:;892:10;893:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;904:;905:;90\
    6:;897:10;896:10;898:10;899:10;900:10;902:10;901:10;903:10;904:10;905:10;906:10;907:;907:10;90\
    8:;909:;909:10;910:;911:;911:10;912:;913:;914:;914:10;915:"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 51) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 51, RouteRow041Check j :=
  Scan000325.checkRow (w := 51) RouteRow041 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 92) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 51 := @Nat.sub_lt_sub_right j.val 92 41 h j.isLt
  let k : Fin 51 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

/-- The flag-action routes for row index 042. -/
def RouteRow042 : Array (Route 2) := doubleRoutes% "916:;917:;917:10;918:;919:;918:10;919:10;920:;\
    921:;922:;923:;923:10;924:;925:;926:;927:;928:;929:;930:;931:;932:;933:;934:;935:;936:;937:;92\
    8:10;927:10;929:10;930:10;931:10;933:10;932:10;934:10;935:10;936:10;937:10;938:;938:10;939:;94\
    0:;940:10;941:;942:;942:10;943:;944:;945:;945:10;946:"

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 50) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 50, RouteRow042Check j :=
  Scan000325.checkRow (w := 50) RouteRow042 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow042Valid (j : Fin 92) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluing (present := flagsPresent) (blockIndex 42, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 50 := @Nat.sub_lt_sub_right j.val 92 42 h j.isLt
  let k : Fin 50 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 42, j) hk

/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 2) := doubleRoutes% "947:;948:;949:;950:;951:;952:;953:;954:;95\
    5:;956:;957:;958:;959:;960:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;971:;972:;97\
    3:;974:;975:;976:;977:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;99\
    1:;992:;993:;994:;995:"

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 49) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 49, RouteRow043Check j :=
  Scan000325.checkRow (w := 49) RouteRow043 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow043Valid (j : Fin 92) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluing (present := flagsPresent) (blockIndex 43, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 49 := @Nat.sub_lt_sub_right j.val 92 43 h j.isLt
  let k : Fin 49 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 43, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 2) := doubleRoutes% "947:10;951:10;952:10;949:10;950:10;953:10;\
    954:10;955:10;957:10;956:10;958:10;959:10;960:10;973:10;972:10;974:10;975:10;976:10;978:10\
    \x3b977:10;979:10;980:10;981:10;982:10;962:10;961:10;963:10;964:10;965:10;967:10;966:10;96\
    8:10;969:10;970:10;971:10;984:10;983:10;985:10;987:10;986:10;988:10;990:10;989:10;991:10;9\
    92:10;994:10;993:10;995:10"

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 48) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 48, RouteRow044Check j :=
  Scan000325.checkRow (w := 48) RouteRow044 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow044Valid (j : Fin 92) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluing (present := flagsPresent) (blockIndex 44, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 48 := @Nat.sub_lt_sub_right j.val 92 44 h j.isLt
  let k : Fin 48 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 44, j) hk

/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "277:0;278:0;279:0;280:0;678:1;679:1;281:0;283:\
    0;284:0;282:0;285:0;286:0;300:0;301:0;299:0;303:0;302:0;305:0;306:0;304:0;307:0;309:0;308:0;32\
    3:0;324:0;322:0;326:0;325:0;328:0;329:0;327:0;330:0;332:0;331:0;345:0;346:0;344:0;348:0;349:0;\
    347:0;351:0;352:0;350:0;353:0;355:0;356:0;354:0"

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 47) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 47, RouteRow045Check j :=
  Scan000325.checkRow (w := 47) RouteRow045 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow045Valid (j : Fin 92) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluing (present := flagsPresent) (blockIndex 45, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 47 := @Nat.sub_lt_sub_right j.val 92 45 h j.isLt
  let k : Fin 47 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 45, j) hk

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "357:0;358:0;359:0;680:1;681:1;360:0;362:0;363:\
    0;361:0;364:0;365:0;379:0;380:0;378:0;382:0;381:0;384:0;385:0;383:0;386:0;388:0;387:0;402:0;40\
    3:0;401:0;405:0;404:0;407:0;408:0;406:0;409:0;411:0;410:0;424:0;425:0;423:0;427:0;428:0;426:0;\
    430:0;431:0;429:0;432:0;434:0;435:0;433:0"

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 46) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 46, RouteRow046Check j :=
  Scan000325.checkRow (w := 46) RouteRow046 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow046Valid (j : Fin 92) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluing (present := flagsPresent) (blockIndex 46, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 46 := @Nat.sub_lt_sub_right j.val 92 46 h j.isLt
  let k : Fin 46 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 46, j) hk

/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "277:01;278:01;678:00;679:00;281:01;284:01;283:\
    01;282:01;285:01;286:01;324:01;323:01;322:01;326:01;325:01;329:01;328:01;327:01;330:01;332:01;\
    331:01;301:01;300:01;299:01;303:01;302:01;306:01;305:01;304:01;307:01;309:01;308:01;346:01;345\
    :01;344:01;349:01;348:01;347:01;352:01;351:01;350:01;353:01;356:01;355:01;354:01"

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 45) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 45, RouteRow047Check j :=
  Scan000325.checkRow (w := 45) RouteRow047 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow047Valid (j : Fin 92) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluing (present := flagsPresent) (blockIndex 47, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 45 := @Nat.sub_lt_sub_right j.val 92 47 h j.isLt
  let k : Fin 45 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 47, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "357:01;680:00;681:00;360:01;363:01;362:01;361:\
    01;364:01;365:01;403:01;402:01;401:01;405:01;404:01;408:01;407:01;406:01;409:01;411:01;410:01;\
    380:01;379:01;378:01;382:01;381:01;385:01;384:01;383:01;386:01;388:01;387:01;425:01;424:01;423\
    :01;428:01;427:01;426:01;431:01;430:01;429:01;432:01;435:01;434:01;433:01"

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 44) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 44, RouteRow048Check j :=
  Scan000325.checkRow (w := 44) RouteRow048 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow048Valid (j : Fin 92) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluing (present := flagsPresent) (blockIndex 48, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 44 := @Nat.sub_lt_sub_right j.val 92 48 h j.isLt
  let k : Fin 44 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 48, j) hk

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "182:0;183:0;186:0;188:0;188:01;187:0;189:0;190\
    :0;204:0;205:0;203:0;207:0;206:0;209:0;210:0;208:0;211:0;213:0;212:0;205:01;204:01;203:01;207:\
    01;206:01;210:01;209:01;208:01;211:01;213:01;212:01;222:0;222:01;221:0;224:0;224:01;223:0;226:\
    0;226:01;225:0;227:0;229:0;229:01;228:0"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 43) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 43, RouteRow049Check j :=
  Scan000325.checkRow (w := 43) RouteRow049 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow049Valid (j : Fin 92) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 43 := @Nat.sub_lt_sub_right j.val 92 49 h j.isLt
  let k : Fin 43 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 49, j) hk

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "230:0;233:0;235:0;235:01;234:0;236:0;237:0;251\
    :0;252:0;250:0;254:0;253:0;256:0;257:0;255:0;258:0;260:0;259:0;252:01;251:01;250:01;254:01;253\
    :01;257:01;256:01;255:01;258:01;260:01;259:01;269:0;269:01;268:0;271:0;271:01;270:0;273:0;273:\
    01;272:0;274:0;276:0;276:01;275:0"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 42) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 42, RouteRow050Check j :=
  Scan000325.checkRow (w := 42) RouteRow050 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow050Valid (j : Fin 92) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 42 := @Nat.sub_lt_sub_right j.val 92 50 h j.isLt
  let k : Fin 42 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 50, j) hk

/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "436:0;438:0;438:01;437:0;439:0;440:0;454:0;455\
    :0;453:0;457:0;456:0;459:0;460:0;458:0;461:0;463:0;462:0;455:01;454:01;453:01;457:01;456:01;46\
    0:01;459:01;458:01;461:01;463:01;462:01;472:0;472:01;471:0;474:0;474:01;473:0;476:0;476:01;475\
    :0;477:0;479:0;479:01;478:0"

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 41) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 41, RouteRow051Check j :=
  Scan000325.checkRow (w := 41) RouteRow051 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow051Valid (j : Fin 92) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluing (present := flagsPresent) (blockIndex 51, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 41 := @Nat.sub_lt_sub_right j.val 92 51 h j.isLt
  let k : Fin 41 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 51, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 2) := doubleRoutes% "523:0;524:0;682:1;525:0;526:0;540:0;541:0;539:\
    0;543:0;542:0;545:0;546:0;544:0;547:0;549:0;548:0;563:0;564:0;562:0;566:0;565:0;568:0;569:0;56\
    7:0;570:0;572:0;571:0;585:0;586:0;584:0;588:0;589:0;587:0;591:0;592:0;590:0;593:0;595:0;596:0;\
    594:0"

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 40) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 40, RouteRow052Check j :=
  Scan000325.checkRow (w := 40) RouteRow052 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow052Valid (j : Fin 92) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluing (present := flagsPresent) (blockIndex 52, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 40 := @Nat.sub_lt_sub_right j.val 92 52 h j.isLt
  let k : Fin 40 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 52, j) hk

/-- The flag-action routes for row index 053. -/
def RouteRow053 : Array (Route 2) := doubleRoutes% "523:01;682:00;525:01;526:01;564:01;563:01;562:\
    01;566:01;565:01;569:01;568:01;567:01;570:01;572:01;571:01;541:01;540:01;539:01;543:01;542:01;\
    546:01;545:01;544:01;547:01;549:01;548:01;586:01;585:01;584:01;589:01;588:01;587:01;592:01;591\
    :01;590:01;593:01;596:01;595:01;594:01"

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 39) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 39, RouteRow053Check j :=
  Scan000325.checkRow (w := 39) RouteRow053 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow053Valid (j : Fin 92) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluing (present := flagsPresent) (blockIndex 53, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 39 := @Nat.sub_lt_sub_right j.val 92 53 h j.isLt
  let k : Fin 39 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 53, j) hk

/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 2) := doubleRoutes% "480:0;482:0;483:0;497:0;498:0;496:0;500:0;499:\
    0;502:0;503:0;501:0;504:0;506:0;505:0;498:01;497:01;496:01;500:01;499:01;503:01;502:01;501:01;\
    504:01;506:01;505:01;515:0;515:01;514:0;517:0;517:01;516:0;519:0;519:01;518:0;520:0;522:0;522:\
    01;521:0"

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 38) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 38, RouteRow054Check j :=
  Scan000325.checkRow (w := 38) RouteRow054 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow054Valid (j : Fin 92) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluing (present := flagsPresent) (blockIndex 54, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 38 := @Nat.sub_lt_sub_right j.val 92 54 h j.isLt
  let k : Fin 38 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 54, j) hk

/-- The flag-action routes for row index 055. -/
def RouteRow055 : Array (Route 2) := doubleRoutes% "597:0;598:0;612:0;613:0;611:0;615:0;614:0;\
    617:0;618:0;616:0;619:0;621:0;620:0;613:01;612:01;611:01;615:01;614:01;618:01;617:01;616:0\
    1;619:01;621:01;620:01;630:0;630:01;629:0;632:0;632:01;631:0;634:0;634:01;633:0;635:0;637:\
    0;637:01;636:0"

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 37) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 37, RouteRow055Check j :=
  Scan000325.checkRow (w := 37) RouteRow055 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow055Valid (j : Fin 92) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluing (present := flagsPresent) (blockIndex 55, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 37 := @Nat.sub_lt_sub_right j.val 92 55 h j.isLt
  let k : Fin 37 := ⟨j.val - 55, hj⟩
  have he : 55 + (j.val - 55) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow055OK k
  unfold RouteRow055Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 55, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 2) := doubleRoutes% "638:0;652:0;653:0;651:0;655:0;654:0;657:0;658:\
    0;656:0;659:0;661:0;660:0;653:01;652:01;651:01;655:01;654:01;658:01;657:01;656:01;659:01;661:0\
    1;660:01;670:0;670:01;669:0;672:0;672:01;671:0;674:0;674:01;673:0;675:0;677:0;677:01;676:0"

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 36) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 36, RouteRow056Check j :=
  Scan000325.checkRow (w := 36) RouteRow056 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow056Valid (j : Fin 92) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluing (present := flagsPresent) (blockIndex 56, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 36 := @Nat.sub_lt_sub_right j.val 92 56 h j.isLt
  let k : Fin 36 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 56, j) hk

/-- The flag-action routes for row index 057. -/
def RouteRow057 : Array (Route 2) := doubleRoutes% "683:1;685:1;684:1;686:1;687:1;688:1;690:1;689:\
    1;691:1;692:1;693:1;717:1;719:1;718:1;721:1;720:1;722:1;724:1;723:1;725:1;727:1;726:1;728:1;73\
    0:1;729:1;731:1;733:1;732:1;734:1;736:1;735:1;737:1;738:1;740:1;739:1"

/-- The route validity condition for a column of row 057. -/
abbrev RouteRow057Check (j : Fin 35) : Prop :=
  let route := (RouteRow057[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j.val) = true

theorem RouteRow057OK : ∀ j : Fin 35, RouteRow057Check j :=
  Scan000325.checkRow (w := 35) RouteRow057 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow057Valid (j : Fin 92) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluing (present := flagsPresent) (blockIndex 57, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 35 := @Nat.sub_lt_sub_right j.val 92 57 h j.isLt
  let k : Fin 35 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 57, j) hk

/-- The flag-action routes for row index 058. -/
def RouteRow058 : Array (Route 2) := doubleRoutes% "741:0;996:;742:1;742:0;743:1;744:0;743:0;7\
    45:0;746:1;746:0;757:0;758:0;756:0;760:0;759:0;762:0;763:0;761:0;764:0;766:0;765:0;767:1;7\
    68:0;767:0;769:1;770:0;769:0;771:1;772:0;771:0;773:0;774:1;775:0;774:0"

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 34) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 34, RouteRow058Check j :=
  Scan000325.checkRow (w := 34) RouteRow058 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow058Valid (j : Fin 92) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluing (present := flagsPresent) (blockIndex 58, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 34 := @Nat.sub_lt_sub_right j.val 92 58 h j.isLt
  let k : Fin 34 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 58, j) hk

/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 2) := doubleRoutes% "683:0;687:0;686:0;689:0;690:0;688:0;691:0;693:\
    0;692:0;707:0;708:0;706:0;710:0;709:0;712:0;713:0;711:0;714:0;716:0;715:0;729:0;730:0;728:0;73\
    2:0;733:0;731:0;735:0;736:0;734:0;737:0;739:0;740:0;738:0"

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 33) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 33, RouteRow059Check j :=
  Scan000325.checkRow (w := 33) RouteRow059 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow059Valid (j : Fin 92) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluing (present := flagsPresent) (blockIndex 59, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 33 := @Nat.sub_lt_sub_right j.val 92 59 h j.isLt
  let k : Fin 33 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 59, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "776:1;777:1;778:1;780:1;779:1;781:1;782:1;783:\
    1;807:1;809:1;808:1;811:1;810:1;812:1;814:1;813:1;815:1;817:1;816:1;818:1;820:1;819:1;821:1;82\
    3:1;822:1;824:1;826:1;825:1;827:1;828:1;830:1;829:1"

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 32) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 32, RouteRow060Check j :=
  Scan000325.checkRow (w := 32) RouteRow060 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow060Valid (j : Fin 92) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluing (present := flagsPresent) (blockIndex 60, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 32 := @Nat.sub_lt_sub_right j.val 92 60 h j.isLt
  let k : Fin 32 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 60, j) hk

/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "776:0;779:0;780:0;778:0;781:0;783:0;782:0;797:\
    0;798:0;796:0;800:0;799:0;802:0;803:0;801:0;804:0;806:0;805:0;819:0;820:0;818:0;822:0;823:0;82\
    1:0;825:0;826:0;824:0;827:0;829:0;830:0;828:0"

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 31) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 31, RouteRow061Check j :=
  Scan000325.checkRow (w := 31) RouteRow061 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow061Valid (j : Fin 92) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluing (present := flagsPresent) (blockIndex 61, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 31 := @Nat.sub_lt_sub_right j.val 92 61 h j.isLt
  let k : Fin 31 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 61, j) hk

/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "831:1;833:1;832:1;834:1;835:1;836:1;860:1;862:\
    1;861:1;864:1;863:1;865:1;867:1;866:1;868:1;870:1;869:1;871:1;873:1;872:1;874:1;876:1;875:1;87\
    7:1;879:1;878:1;880:1;881:1;883:1;882:1"

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 30) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 30, RouteRow062Check j :=
  Scan000325.checkRow (w := 30) RouteRow062 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow062Valid (j : Fin 92) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluing (present := flagsPresent) (blockIndex 62, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 30 := @Nat.sub_lt_sub_right j.val 92 62 h j.isLt
  let k : Fin 30 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 62, j) hk

/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "884:0;997:;885:0;886:1;886:0;897:0;898:0;8\
    96:0;900:0;899:0;902:0;903:0;901:0;904:0;906:0;905:0;907:1;908:0;907:0;909:1;910:0;909:0;9\
    11:1;912:0;911:0;913:0;914:1;915:0;914:0"

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 29) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 29, RouteRow063Check j :=
  Scan000325.checkRow (w := 29) RouteRow063 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow063Valid (j : Fin 92) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluing (present := flagsPresent) (blockIndex 63, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 29 := @Nat.sub_lt_sub_right j.val 92 63 h j.isLt
  let k : Fin 29 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 63, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 2) := doubleRoutes% "831:0;834:0;836:0;835:0;850:0;851:0;849:0;853:\
    0;852:0;855:0;856:0;854:0;857:0;859:0;858:0;872:0;873:0;871:0;875:0;876:0;874:0;878:0;879:0;87\
    7:0;880:0;882:0;883:0;881:0"

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 28) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 28, RouteRow064Check j :=
  Scan000325.checkRow (w := 28) RouteRow064 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow064Valid (j : Fin 92) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluing (present := flagsPresent) (blockIndex 64, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 28 := @Nat.sub_lt_sub_right j.val 92 64 h j.isLt
  let k : Fin 28 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 64, j) hk

/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "916:0;917:1;917:0;928:0;929:0;927:0;931:0;930:\
    0;933:0;934:0;932:0;935:0;937:0;936:0;938:1;939:0;938:0;940:1;941:0;940:0;942:1;943:0;942:0;94\
    4:0;945:1;946:0;945:0"

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 27) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 27, RouteRow065Check j :=
  Scan000325.checkRow (w := 27) RouteRow065 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow065Valid (j : Fin 92) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluing (present := flagsPresent) (blockIndex 65, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 27 := @Nat.sub_lt_sub_right j.val 92 65 h j.isLt
  let k : Fin 27 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 65, j) hk

/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "947:1;948:1;972:1;974:1;973:1;976:1;975:1;977:\
    1;979:1;978:1;980:1;982:1;981:1;983:1;985:1;984:1;986:1;988:1;987:1;989:1;991:1;990:1;992:1;99\
    3:1;995:1;994:1"

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 26) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 26, RouteRow066Check j :=
  Scan000325.checkRow (w := 26) RouteRow066 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow066Valid (j : Fin 92) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluing (present := flagsPresent) (blockIndex 66, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 26 := @Nat.sub_lt_sub_right j.val 92 66 h j.isLt
  let k : Fin 26 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 66, j) hk

/-- The flag-action routes for row index 067. -/
def RouteRow067 : Array (Route 2) := doubleRoutes% "947:0;962:0;963:0;961:0;965:0;964:0;967:0;968:\
    0;966:0;969:0;971:0;970:0;984:0;985:0;983:0;987:0;988:0;986:0;990:0;991:0;989:0;992:0;994:0;99\
    5:0;993:0"

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 25) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 25, RouteRow067Check j :=
  Scan000325.checkRow (w := 25) RouteRow067 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow067Valid (j : Fin 92) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluing (present := flagsPresent) (blockIndex 67, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 25 := @Nat.sub_lt_sub_right j.val 92 67 h j.isLt
  let k : Fin 25 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 67, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 2) := doubleRoutes% "741:00;996:0;996:10;742:00;742:01;744:00;743:0\
    0;743:01;745:00;746:00;746:01;768:00;767:00;767:01;770:00;769:00;769:01;772:00;771:00;771:01;7\
    73:00;775:00;774:00;774:01"

/-- The route validity condition for a column of row 068. -/
abbrev RouteRow068Check (j : Fin 24) : Prop :=
  let route := (RouteRow068[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j.val) = true

theorem RouteRow068OK : ∀ j : Fin 24, RouteRow068Check j :=
  Scan000325.checkRow (w := 24) RouteRow068 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow068Valid (j : Fin 92) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluing (present := flagsPresent) (blockIndex 68, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 24 := @Nat.sub_lt_sub_right j.val 92 68 h j.isLt
  let k : Fin 24 := ⟨j.val - 68, hj⟩
  have he : 68 + (j.val - 68) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow068OK k
  unfold RouteRow068Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 68, j) hk

/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "683:00;684:00;686:00;687:00;690:00;688:00;689:\
    00;691:00;692:00;693:00;730:00;728:00;729:00;733:00;731:00;732:00;736:00;734:00;735:00;737:00;\
    740:00;738:00;739:00"

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 23) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 23, RouteRow069Check j :=
  Scan000325.checkRow (w := 23) RouteRow069 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow069Valid (j : Fin 92) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluing (present := flagsPresent) (blockIndex 69, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 23 := @Nat.sub_lt_sub_right j.val 92 69 h j.isLt
  let k : Fin 23 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 69, j) hk

/-- The flag-action routes for row index 070. -/
def RouteRow070 : Array (Route 2) := doubleRoutes% "683:01;687:01;686:01;690:01;689:01;688:01;691:\
    01;693:01;692:01;730:01;729:01;728:01;733:01;732:01;731:01;736:01;735:01;734:01;737:01;740:01;\
    739:01;738:01"

/-- The route validity condition for a column of row 070. -/
abbrev RouteRow070Check (j : Fin 22) : Prop :=
  let route := (RouteRow070[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j.val) = true

theorem RouteRow070OK : ∀ j : Fin 22, RouteRow070Check j :=
  Scan000325.checkRow (w := 22) RouteRow070 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow070Valid (j : Fin 92) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluing (present := flagsPresent) (blockIndex 70, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 22 := @Nat.sub_lt_sub_right j.val 92 70 h j.isLt
  let k : Fin 22 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 70, j) hk

/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 2) := doubleRoutes% "776:00;777:00;780:00;778:00;779:00;781:00;782:\
    00;783:00;820:00;818:00;819:00;823:00;821:00;822:00;826:00;824:00;825:00;827:00;830:00;828:00;\
    829:00"

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 21) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 21, RouteRow071Check j :=
  Scan000325.checkRow (w := 21) RouteRow071 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow071Valid (j : Fin 92) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluing (present := flagsPresent) (blockIndex 71, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 21 := @Nat.sub_lt_sub_right j.val 92 71 h j.isLt
  let k : Fin 21 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 71, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 2) := doubleRoutes% "776:01;780:01;779:01;778:01;781:01;783:01;782:\
    01;820:01;819:01;818:01;823:01;822:01;821:01;826:01;825:01;824:01;827:01;830:01;829:01;828:01"

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 20) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 20, RouteRow072Check j :=
  Scan000325.checkRow (w := 20) RouteRow072 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow072Valid (j : Fin 92) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluing (present := flagsPresent) (blockIndex 72, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 20 := @Nat.sub_lt_sub_right j.val 92 72 h j.isLt
  let k : Fin 20 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 72, j) hk

/-- The flag-action routes for row index 073. -/
def RouteRow073 : Array (Route 2) := doubleRoutes% "884:00;997:0;997:10;885:00;886:00;886:01;908:0\
    0;907:00;907:01;910:00;909:00;909:01;912:00;911:00;911:01;913:00;915:00;914:00;914:01"

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 19) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 19, RouteRow073Check j :=
  Scan000325.checkRow (w := 19) RouteRow073 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow073Valid (j : Fin 92) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluing (present := flagsPresent) (blockIndex 73, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 19 := @Nat.sub_lt_sub_right j.val 92 73 h j.isLt
  let k : Fin 19 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 73, j) hk

/-- The flag-action routes for row index 074. -/
def RouteRow074 : Array (Route 2) := doubleRoutes% "831:00;832:00;834:00;835:00;836:00;873:00;871:\
    00;872:00;876:00;874:00;875:00;879:00;877:00;878:00;880:00;883:00;881:00;882:00"

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 18) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 18, RouteRow074Check j :=
  Scan000325.checkRow (w := 18) RouteRow074 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow074Valid (j : Fin 92) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluing (present := flagsPresent) (blockIndex 74, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 18 := @Nat.sub_lt_sub_right j.val 92 74 h j.isLt
  let k : Fin 18 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 74, j) hk

/-- The flag-action routes for row index 075. -/
def RouteRow075 : Array (Route 2) := doubleRoutes% "831:01;834:01;836:01;835:01;873:01;872:01;871:\
    01;876:01;875:01;874:01;879:01;878:01;877:01;880:01;883:01;882:01;881:01"

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 17) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 17, RouteRow075Check j :=
  Scan000325.checkRow (w := 17) RouteRow075 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow075Valid (j : Fin 92) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluing (present := flagsPresent) (blockIndex 75, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 17 := @Nat.sub_lt_sub_right j.val 92 75 h j.isLt
  let k : Fin 17 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 75, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 076. -/
def RouteRow076 : Array (Route 2) := doubleRoutes% "916:00;917:00;917:01;939:00;938:00;938:01;941:\
    00;940:00;940:01;943:00;942:00;942:01;944:00;946:00;945:00;945:01"

/-- The route validity condition for a column of row 076. -/
abbrev RouteRow076Check (j : Fin 16) : Prop :=
  let route := (RouteRow076[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j.val) = true

theorem RouteRow076OK : ∀ j : Fin 16, RouteRow076Check j :=
  Scan000325.checkRow (w := 16) RouteRow076 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow076Valid (j : Fin 92) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluing (present := flagsPresent) (blockIndex 76, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 16 := @Nat.sub_lt_sub_right j.val 92 76 h j.isLt
  let k : Fin 16 := ⟨j.val - 76, hj⟩
  have he : 76 + (j.val - 76) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow076OK k
  unfold RouteRow076Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 76, j) hk

/-- The flag-action routes for row index 077. -/
def RouteRow077 : Array (Route 2) := doubleRoutes% "947:00;948:00;985:00;983:00;984:00;988:00;986:\
    00;987:00;991:00;989:00;990:00;992:00;995:00;993:00;994:00"

/-- The route validity condition for a column of row 077. -/
abbrev RouteRow077Check (j : Fin 15) : Prop :=
  let route := (RouteRow077[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j.val) = true

theorem RouteRow077OK : ∀ j : Fin 15, RouteRow077Check j :=
  Scan000325.checkRow (w := 15) RouteRow077 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow077Valid (j : Fin 92) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluing (present := flagsPresent) (blockIndex 77, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 15 := @Nat.sub_lt_sub_right j.val 92 77 h j.isLt
  let k : Fin 15 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 77, j) hk

/-- The flag-action routes for row index 078. -/
def RouteRow078 : Array (Route 2) := doubleRoutes% "947:01;985:01;984:01;983:01;988:01;987:01;986:\
    01;991:01;990:01;989:01;992:01;995:01;994:01;993:01"

/-- The route validity condition for a column of row 078. -/
abbrev RouteRow078Check (j : Fin 14) : Prop :=
  let route := (RouteRow078[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j.val) = true

theorem RouteRow078OK : ∀ j : Fin 14, RouteRow078Check j :=
  Scan000325.checkRow (w := 14) RouteRow078 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow078Valid (j : Fin 92) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluing (present := flagsPresent) (blockIndex 78, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 14 := @Nat.sub_lt_sub_right j.val 92 78 h j.isLt
  let k : Fin 14 := ⟨j.val - 78, hj⟩
  have he : 78 + (j.val - 78) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow078OK k
  unfold RouteRow078Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 78, j) hk

/-- The flag-action routes for row index 079. -/
def RouteRow079 : Array (Route 2) := doubleRoutes% "998:;999:;999:1;1000:;1001:;1001:1;1002:;1\
    003:;1003:1;1004:;1005:;1006:;1006:1"

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 13) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 13, RouteRow079Check j :=
  Scan000325.checkRow (w := 13) RouteRow079 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow079Valid (j : Fin 92) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluing (present := flagsPresent) (blockIndex 79, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 13 := @Nat.sub_lt_sub_right j.val 92 79 h j.isLt
  let k : Fin 13 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 79, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 2) := doubleRoutes% "998:00;999:00;1001:10;1000:00;1001:00;1003:10;\
    1002:00;1003:00;1004:00;1006:10;1005:00;1006:00"

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 12) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 12, RouteRow080Check j :=
  Scan000325.checkRow (w := 12) RouteRow080 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow080Valid (j : Fin 92) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluing (present := flagsPresent) (blockIndex 80, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 12 := @Nat.sub_lt_sub_right j.val 92 80 h j.isLt
  let k : Fin 12 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 80, j) hk

/-- The flag-action routes for row index 081. -/
def RouteRow081 : Array (Route 2) := doubleRoutes% "998:0;1001:0;1001:01;1000:0;1003:0;1003:01;100\
    2:0;1004:0;1006:0;1006:01;1005:0"

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 11) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 11, RouteRow081Check j :=
  Scan000325.checkRow (w := 11) RouteRow081 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow081Valid (j : Fin 92) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluing (present := flagsPresent) (blockIndex 81, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 11 := @Nat.sub_lt_sub_right j.val 92 81 h j.isLt
  let k : Fin 11 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 81, j) hk

/-- The flag-action routes for row index 082. -/
def RouteRow082 : Array (Route 2) := doubleRoutes% "1007:;1008:;1008:1;1009:;1010:;1010:1;1011:;10\
    12:;1013:;1013:1"

/-- The route validity condition for a column of row 082. -/
abbrev RouteRow082Check (j : Fin 10) : Prop :=
  let route := (RouteRow082[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j.val) = true

theorem RouteRow082OK : ∀ j : Fin 10, RouteRow082Check j :=
  Scan000325.checkRow (w := 10) RouteRow082 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow082Valid (j : Fin 92) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluing (present := flagsPresent) (blockIndex 82, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 10 := @Nat.sub_lt_sub_right j.val 92 82 h j.isLt
  let k : Fin 10 := ⟨j.val - 82, hj⟩
  have he : 82 + (j.val - 82) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow082OK k
  unfold RouteRow082Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 82, j) hk

/-- The flag-action routes for row index 083. -/
def RouteRow083 : Array (Route 2) := doubleRoutes% "1007:00;1008:00;1010:10;1009:00;1010:00;1011:0\
    0;1013:10;1012:00;1013:00"

/-- The route validity condition for a column of row 083. -/
abbrev RouteRow083Check (j : Fin 9) : Prop :=
  let route := (RouteRow083[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j.val) = true

theorem RouteRow083OK : ∀ j : Fin 9, RouteRow083Check j :=
  Scan000325.checkRow (w := 9) RouteRow083 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow083Valid (j : Fin 92) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluing (present := flagsPresent) (blockIndex 83, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 9 := @Nat.sub_lt_sub_right j.val 92 83 h j.isLt
  let k : Fin 9 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 83, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 084. -/
def RouteRow084 : Array (Route 2) := doubleRoutes% "1007:0;1010:0;1010:01;1009:0;1011:0;1013:0;101\
    3:01;1012:0"

/-- The route validity condition for a column of row 084. -/
abbrev RouteRow084Check (j : Fin 8) : Prop :=
  let route := (RouteRow084[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j.val) = true

theorem RouteRow084OK : ∀ j : Fin 8, RouteRow084Check j :=
  Scan000325.checkRow (w := 8) RouteRow084 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow084Valid (j : Fin 92) (h : 84 ≤ j.val) :
    let route := (RouteRow084[j.val - 84]?).getD default
    gluing (present := flagsPresent) (blockIndex 84, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 84 < 8 := @Nat.sub_lt_sub_right j.val 92 84 h j.isLt
  let k : Fin 8 := ⟨j.val - 84, hj⟩
  have he : 84 + (j.val - 84) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow084OK k
  unfold RouteRow084Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 84, j) hk

/-- The flag-action routes for row index 085. -/
def RouteRow085 : Array (Route 2) := doubleRoutes% "1014:;1015:;1015:1;1016:;1017:;1018:;1018:1"

/-- The route validity condition for a column of row 085. -/
abbrev RouteRow085Check (j : Fin 7) : Prop :=
  let route := (RouteRow085[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j.val) = true

theorem RouteRow085OK : ∀ j : Fin 7, RouteRow085Check j :=
  Scan000325.checkRow (w := 7) RouteRow085 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow085Valid (j : Fin 92) (h : 85 ≤ j.val) :
    let route := (RouteRow085[j.val - 85]?).getD default
    gluing (present := flagsPresent) (blockIndex 85, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 85 < 7 := @Nat.sub_lt_sub_right j.val 92 85 h j.isLt
  let k : Fin 7 := ⟨j.val - 85, hj⟩
  have he : 85 + (j.val - 85) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow085OK k
  unfold RouteRow085Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 85, j) hk

/-- The flag-action routes for row index 086. -/
def RouteRow086 : Array (Route 2) := doubleRoutes% "1014:00;1015:00;1016:00;1018:10;1017:00;1018:0\
    0"

/-- The route validity condition for a column of row 086. -/
abbrev RouteRow086Check (j : Fin 6) : Prop :=
  let route := (RouteRow086[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j.val) = true

theorem RouteRow086OK : ∀ j : Fin 6, RouteRow086Check j :=
  Scan000325.checkRow (w := 6) RouteRow086 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow086Valid (j : Fin 92) (h : 86 ≤ j.val) :
    let route := (RouteRow086[j.val - 86]?).getD default
    gluing (present := flagsPresent) (blockIndex 86, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 86 < 6 := @Nat.sub_lt_sub_right j.val 92 86 h j.isLt
  let k : Fin 6 := ⟨j.val - 86, hj⟩
  have he : 86 + (j.val - 86) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow086OK k
  unfold RouteRow086Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 86, j) hk

/-- The flag-action routes for row index 087. -/
def RouteRow087 : Array (Route 2) := doubleRoutes% "1014:0;1016:0;1018:0;1018:01;1017:0"

/-- The route validity condition for a column of row 087. -/
abbrev RouteRow087Check (j : Fin 5) : Prop :=
  let route := (RouteRow087[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j.val) = true

theorem RouteRow087OK : ∀ j : Fin 5, RouteRow087Check j :=
  Scan000325.checkRow (w := 5) RouteRow087 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow087Valid (j : Fin 92) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluing (present := flagsPresent) (blockIndex 87, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 5 := @Nat.sub_lt_sub_right j.val 92 87 h j.isLt
  let k : Fin 5 := ⟨j.val - 87, hj⟩
  have he : 87 + (j.val - 87) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow087OK k
  unfold RouteRow087Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 87, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100


open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction

/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 2) := doubleRoutes% "1019:;1020:;1020:00;1020:0"

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 4) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 4, RouteRow088Check j :=
  Scan000325.checkRow (w := 4) RouteRow088 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow088Valid (j : Fin 92) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluing (present := flagsPresent) (blockIndex 88, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 4 := @Nat.sub_lt_sub_right j.val 92 88 h j.isLt
  let k : Fin 4 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 88, j) hk

/-- The flag-action routes for row index 089. -/
def RouteRow089 : Array (Route 2) := doubleRoutes% "1021:;1022:;1022:1"

/-- The route validity condition for a column of row 089. -/
abbrev RouteRow089Check (j : Fin 3) : Prop :=
  let route := (RouteRow089[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j.val) = true

theorem RouteRow089OK : ∀ j : Fin 3, RouteRow089Check j :=
  Scan000325.checkRow (w := 3) RouteRow089 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow089Valid (j : Fin 92) (h : 89 ≤ j.val) :
    let route := (RouteRow089[j.val - 89]?).getD default
    gluing (present := flagsPresent) (blockIndex 89, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 89 < 3 := @Nat.sub_lt_sub_right j.val 92 89 h j.isLt
  let k : Fin 3 := ⟨j.val - 89, hj⟩
  have he : 89 + (j.val - 89) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow089OK k
  unfold RouteRow089Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 89, j) hk

/-- The flag-action routes for row index 090. -/
def RouteRow090 : Array (Route 2) := doubleRoutes% "1021:00;1022:00"

/-- The route validity condition for a column of row 090. -/
abbrev RouteRow090Check (j : Fin 2) : Prop :=
  let route := (RouteRow090[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j.val) = true

theorem RouteRow090OK : ∀ j : Fin 2, RouteRow090Check j :=
  Scan000325.checkRow (w := 2) RouteRow090 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow090Valid (j : Fin 92) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluing (present := flagsPresent) (blockIndex 90, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 2 := @Nat.sub_lt_sub_right j.val 92 90 h j.isLt
  let k : Fin 2 := ⟨j.val - 90, hj⟩
  have he : 90 + (j.val - 90) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow090OK k
  unfold RouteRow090Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 90, j) hk

/-- The flag-action routes for row index 091. -/
def RouteRow091 : Array (Route 2) := doubleRoutes% "1021:0"

/-- The route validity condition for a column of row 091. -/
abbrev RouteRow091Check (j : Fin 1) : Prop :=
  let route := (RouteRow091[j.val]?).getD default
  packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j.val) = true

theorem RouteRow091OK : ∀ j : Fin 1, RouteRow091Check j :=
  Scan000325.checkRow (w := 1) RouteRow091 (fun j route =>
    packedRouteOK 92 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow091Valid (j : Fin 92) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluing (present := flagsPresent) (blockIndex 91, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 1 := @Nat.sub_lt_sub_right j.val 92 91 h j.isLt
  let k : Fin 1 := ⟨j.val - 91, hj⟩
  have he : 91 + (j.val - 91) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow091OK k
  unfold RouteRow091Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 91, j) hk

end EN.Certificate.ReplayFlagActions.Block100
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block100 -/
section
/- EN.Certificate.ReplayFlagActions.Block100.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block100



open EN.Certificate.ReplayGluingRows.Block100 VerifiedFlagAction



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
    RouteRow087, RouteRow088, RouteRow089, RouteRow090, RouteRow091]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 92) : Route 2 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 92) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 92) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 92 (0 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (0 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((92 + 15) / 16)) i) j := by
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
theorem rowsPart1 (i : Fin (indexSliceWidth 92 (1 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (1 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((92 + 15) / 16)) i) j := by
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
theorem rowsPart2 (i : Fin (indexSliceWidth 92 (2 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (2 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((92 + 15) / 16)) i) j := by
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
theorem rowsPart3 (i : Fin (indexSliceWidth 92 (3 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (3 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((92 + 15) / 16)) i) j := by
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
theorem rowsPart4 (i : Fin (indexSliceWidth 92 (4 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (4 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (4 : Fin ((92 + 15) / 16)) i) j := by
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
theorem rowsPart5 (i : Fin (indexSliceWidth 92 (5 : Fin ((92 + 15) / 16))))
    (j : Fin 92) (h : (indexFromSlice (5 : Fin ((92 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (5 : Fin ((92 + 15) / 16)) i) j := by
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

theorem routesOK : ∀ i j : Fin 92, i ≤ j → upperRouteOK i j := by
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
def keys (i j : Fin 92) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 92) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block100
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block100 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block100



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block100.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block100.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block100.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block100.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block100.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block100.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block100.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block100.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block100.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block100
end
end
end
