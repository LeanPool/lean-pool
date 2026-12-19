/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock314.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block274Matrix

/-! Check gluing witnesses and assemble the verified table for block 314. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block314.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block314.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block314.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314



open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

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
    Representatives0640.representativesPart, Representatives0672.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block314
end
end

/- EN.Certificate.ReplayFlagActions.Block314.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
    41, 42, 43, 44, 48, 49, 50, 45, 46, 47]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16)))) :
    action0Check (indexFromSlice (3 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16))),
      action0Check (indexFromSlice (3 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 51, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2
    · exact action0Part3

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 24, 25, 22, 23, 26, 27, 28, 30,
    29, 31, 32, 33, 12, 13, 10, 11, 14, 15, 16, 18, 17, 19, 20, 21, 35, 34, 36, 38, 37, 40, 39,
    41, 42, 44, 43, 46, 45, 47, 49, 48, 50]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part3 (i : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16)))) :
    action1Check (indexFromSlice (3 : Fin ((51 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16))),
      action1Check (indexFromSlice (3 : Fin ((51 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 51, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2
    · exact action1Part3

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block314
end

/- EN.Certificate.ReplayFlagActions.Block314.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314



open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction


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
  coordinates := #[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0,
    9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0,
    19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0,
    29), (0, 30), (0, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := #[(0, 32), (0, 33), (0, 34), (0, 35), (0, 36), (0, 37), (0, 38), (0, 39), (0,
    40), (0, 41), (0, 42), (0, 43), (0, 44), (0, 45), (0, 46), (0, 47), (2, 2), (2, 3), (2, 4),
    (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (2,
    17), (2, 18), (2, 19)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(2, 20), (2, 21), (2, 34), (2, 36), (2, 37), (2, 39), (2, 41), (2, 42), (2,
    43), (2, 45), (2, 47), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3,
    11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3, 17), (3, 18), (3, 19), (3, 20), (3,
    21), (3, 22), (3, 23)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(3, 24), (3, 25), (3, 26), (3, 27), (3, 28), (3, 29), (3, 30), (3, 31), (3,
    32), (3, 33), (3, 34), (3, 35), (3, 36), (3, 37), (3, 38), (3, 39), (3, 40), (3, 41), (3,
    42), (3, 43), (3, 44), (3, 45), (3, 46), (3, 47), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8),
    (4, 9), (4, 10), (4, 11)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19), (4,
    20), (4, 21), (4, 22), (4, 23), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29), (4,
    30), (4, 31), (4, 32), (4, 33), (4, 34), (4, 35), (4, 36), (4, 37), (4, 38), (4, 39), (4,
    40), (4, 41), (4, 42), (4, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(4, 44), (4, 45), (4, 46), (4, 47), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11),
    (7, 12), (7, 13), (7, 14), (7, 15), (7, 16), (7, 17), (7, 18), (7, 19), (7, 20), (7, 21),
    (7, 34), (7, 36), (7, 37), (7, 39), (7, 41), (7, 42), (7, 43), (7, 45), (7, 47), (8, 8), (8,
    9), (8, 10), (8, 11)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8, 17), (8, 18), (8, 19), (8,
    20), (8, 21), (8, 34), (8, 36), (8, 37), (8, 39), (8, 41), (8, 42), (8, 43), (8, 45), (8,
    47), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9,
    18), (9, 19), (9, 20), (9, 21)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(9, 34), (9, 36), (9, 37), (9, 39), (9, 41), (9, 42), (9, 43), (9, 45), (9,
    47), (10, 10), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10,
    18), (10, 19), (10, 20), (10, 21), (10, 22), (10, 23), (10, 24), (10, 25), (10, 26), (10,
    27), (10, 28), (10, 29), (10, 30), (10, 31), (10, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(10, 33), (10, 34), (10, 35), (10, 36), (10, 37), (10, 38), (10, 39), (10,
    40), (10, 41), (10, 42), (10, 43), (10, 44), (10, 45), (10, 46), (10, 47), (11, 11), (11,
    12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11,
    21), (11, 22), (11, 23), (11, 24), (11, 25), (11, 26), (11, 27)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11, 34), (11,
    35), (11, 36), (11, 37), (11, 38), (11, 39), (11, 40), (11, 41), (11, 42), (11, 43), (11,
    44), (11, 45), (11, 46), (11, 47), (12, 12), (12, 13), (12, 14), (12, 15), (12, 16), (12,
    17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(12, 24), (12, 25), (12, 26), (12, 27), (12, 28), (12, 29), (12, 30), (12,
    31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (12, 38), (12, 39), (12,
    40), (12, 41), (12, 42), (12, 43), (12, 44), (12, 45), (12, 46), (12, 47), (13, 13), (13,
    14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13, 27), (13,
    28), (13, 29), (13, 30), (13, 31), (13, 32), (13, 33), (13, 34), (13, 35), (13, 36), (13,
    37), (13, 38), (13, 39), (13, 40), (13, 41), (13, 42), (13, 43), (13, 44), (13, 45), (13,
    46), (13, 47), (14, 14), (14, 15), (14, 16), (14, 17), (14, 18)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(14, 19), (14, 20), (14, 21), (14, 22), (14, 23), (14, 24), (14, 25), (14,
    26), (14, 27), (14, 28), (14, 29), (14, 30), (14, 31), (14, 32), (14, 33), (14, 34), (14,
    35), (14, 36), (14, 37), (14, 38), (14, 39), (14, 40), (14, 41), (14, 42), (14, 43), (14,
    44), (14, 45), (14, 46), (14, 47), (15, 15), (15, 16), (15, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(15, 18), (15, 19), (15, 20), (15, 21), (15, 22), (15, 23), (15, 24), (15,
    25), (15, 26), (15, 27), (15, 28), (15, 29), (15, 30), (15, 31), (15, 32), (15, 33), (15,
    34), (15, 35), (15, 36), (15, 37), (15, 38), (15, 39), (15, 40), (15, 41), (15, 42), (15,
    43), (15, 44), (15, 45), (15, 46), (15, 47), (16, 16), (16, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (16, 24), (16,
    25), (16, 26), (16, 27), (16, 28), (16, 29), (16, 30), (16, 31), (16, 32), (16, 33), (16,
    34), (16, 35), (16, 36), (16, 37), (16, 38), (16, 39), (16, 40), (16, 41), (16, 42), (16,
    43), (16, 44), (16, 45), (16, 46), (16, 47), (17, 17), (17, 18)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (17, 25), (17,
    26), (17, 27), (17, 28), (17, 29), (17, 30), (17, 31), (17, 32), (17, 33), (17, 34), (17,
    35), (17, 36), (17, 37), (17, 38), (17, 39), (17, 40), (17, 41), (17, 42), (17, 43), (17,
    44), (17, 45), (17, 46), (17, 47), (18, 18), (18, 19), (18, 20)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(18, 21), (18, 22), (18, 23), (18, 24), (18, 25), (18, 26), (18, 27), (18,
    28), (18, 29), (18, 30), (18, 31), (18, 32), (18, 33), (18, 34), (18, 35), (18, 36), (18,
    37), (18, 38), (18, 39), (18, 40), (18, 41), (18, 42), (18, 43), (18, 44), (18, 45), (18,
    46), (18, 47), (19, 19), (19, 20), (19, 21), (19, 22), (19, 23)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(19, 24), (19, 25), (19, 26), (19, 27), (19, 28), (19, 29), (19, 30), (19,
    31), (19, 32), (19, 33), (19, 34), (19, 35), (19, 36), (19, 37), (19, 38), (19, 39), (19,
    40), (19, 41), (19, 42), (19, 43), (19, 44), (19, 45), (19, 46), (19, 47), (20, 20), (20,
    21), (20, 22), (20, 23), (20, 24), (20, 25), (20, 26), (20, 27)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(20, 28), (20, 29), (20, 30), (20, 31), (20, 32), (20, 33), (20, 34), (20,
    35), (20, 36), (20, 37), (20, 38), (20, 39), (20, 40), (20, 41), (20, 42), (20, 43), (20,
    44), (20, 45), (20, 46), (20, 47), (21, 21), (21, 22), (21, 23), (21, 24), (21, 25), (21,
    26), (21, 27), (21, 28), (21, 29), (21, 30), (21, 31), (21, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(21, 33), (21, 34), (21, 35), (21, 36), (21, 37), (21, 38), (21, 39), (21,
    40), (21, 41), (21, 42), (21, 43), (21, 44), (21, 45), (21, 46), (21, 47), (22, 24), (22,
    25), (23, 24), (23, 25), (29, 30), (34, 34), (34, 35), (34, 36), (34, 37), (34, 38), (34,
    39), (34, 40), (34, 41), (34, 42), (34, 43), (34, 44), (34, 45)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(34, 46), (34, 47), (36, 36), (36, 37), (36, 39), (36, 41), (36, 42), (36,
    43), (36, 45), (36, 47), (37, 37), (37, 38), (37, 39), (37, 40), (37, 41), (37, 42), (37,
    43), (37, 44), (37, 45), (37, 46), (37, 47), (39, 39), (39, 40), (39, 41), (39, 42), (39,
    43), (39, 44), (39, 45), (39, 46), (39, 47), (41, 41), (41, 42)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(41, 43), (41, 45), (41, 47), (42, 42), (42, 43), (42, 45), (42, 47), (43,
    43), (43, 44), (43, 45), (43, 46), (43, 47), (45, 45), (45, 46), (45, 47), (45, 48), (45,
    49), (45, 50), (47, 47), (47, 48), (47, 50)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224, page0256,
    page0288, page0320, page0352, page0384, page0416, page0448, page0480, page0512, page0544,
    page0576, page0608, page0640, page0672]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "972275846169387372329359925199300727088418915851729194663420631458418\
    27068228644179811246144")
    ,
    (certificateNumeral% "103404315411630902774968875805442994447672111510876264685643761331663\
    194693675157897103024129")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 51),
    packedImage 6 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block314
end
end
end

/- EN.Certificate.ReplayFlagActions.Block314.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:;12:;13:;\
    14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37\
    :;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;45:0;46:0;47:0"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 51) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 51, RouteRow000Check j :=
  Scan000325.checkRow (w := 51) RouteRow000 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 51) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 51 := @Nat.sub_lt_sub_right j.val 51 0 h j.isLt
  let k : Fin 51 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "0:1;2:1;5:1;6:1;3:1;4:1;7:1;8:1;9:1;24:1;2\
    5:1;22:1;23:1;26:1;27:1;28:1;30:1;29:1;31:1;32:1;33:1;12:1;13:1;10:1;11:1;14:1;15:1;16:1;1\
    8:1;17:1;19:1;20:1;21:1;35:1;34:1;36:1;38:1;37:1;40:1;39:1;41:1;42:1;44:1;43:1;46:1;45:1;4\
    7:1;46:10;45:10;47:10"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 50) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 50, RouteRow001Check j :=
  Scan000325.checkRow (w := 50) RouteRow001 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 51) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 50 := @Nat.sub_lt_sub_right j.val 51 1 h j.isLt
  let k : Fin 50 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 2) := doubleRoutes% "48:;49:;50:;49:1;50:1;51:;52:;53:;54:;55:;56:;\
    57:;58:;59:;60:;61:;62:;63:;64:;65:;56:1;57:1;54:1;55:1;58:1;59:1;60:1;62:1;61:1;63:1;64:1;65:\
    1;66:;66:1;67:;68:;68:1;69:;69:1;70:;71:;72:;72:1;73:;73:1;74:;73:0;73:10;74:0"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 49) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 49, RouteRow002Check j :=
  Scan000325.checkRow (w := 49) RouteRow002 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 51) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 49 := @Nat.sub_lt_sub_right j.val 51 2 h j.isLt
  let k : Fin 49 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "75:;76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86\
    :;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:;105:;106:;107:;\
    108:;109:;110:;111:;112:;113:;114:;115:;116:;117:;118:;119:;117:0;118:0;119:0"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 48) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 48, RouteRow003Check j :=
  Scan000325.checkRow (w := 48) RouteRow003 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 51) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 48 := @Nat.sub_lt_sub_right j.val 51 3 h j.isLt
  let k : Fin 48 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "120:;121:;122:;123:;124:;125:;126:;127:;128:;1\
    29:;130:;131:;132:;133:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;\
    148:;149:;150:;151:;152:;153:;154:;155:;156:;157:;158:;159:;160:;161:;162:;163:;161:0;162:0;16\
    3:0"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 47) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 47, RouteRow004Check j :=
  Scan000325.checkRow (w := 47) RouteRow004 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 51) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 47 := @Nat.sub_lt_sub_right j.val 51 4 h j.isLt
  let k : Fin 47 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "75:1;76:1;79:1;80:1;81:1;96:1;97:1;94:1;95\
    :1;98:1;99:1;100:1;102:1;101:1;103:1;104:1;105:1;84:1;85:1;82:1;83:1;86:1;87:1;88:1;90:1;8\
    9:1;91:1;92:1;93:1;107:1;106:1;108:1;110:1;109:1;112:1;111:1;113:1;114:1;116:1;115:1;118:1\
    \x3b117:1;119:1;118:10;117:10;119:10"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 46) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 46, RouteRow005Check j :=
  Scan000325.checkRow (w := 46) RouteRow005 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 51) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 46 := @Nat.sub_lt_sub_right j.val 51 5 h j.isLt
  let k : Fin 46 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "120:1;123:1;124:1;125:1;140:1;141:1;138:1;139:\
    1;142:1;143:1;144:1;146:1;145:1;147:1;148:1;149:1;128:1;129:1;126:1;127:1;130:1;131:1;132:1;13\
    4:1;133:1;135:1;136:1;137:1;151:1;150:1;152:1;154:1;153:1;156:1;155:1;157:1;158:1;160:1;159:1;\
    162:1;161:1;163:1;162:10;161:10;163:10"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 45) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 45, RouteRow006Check j :=
  Scan000325.checkRow (w := 45) RouteRow006 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 51) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 45 := @Nat.sub_lt_sub_right j.val 51 6 h j.isLt
  let k : Fin 45 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "164:;165:;166:;167:;168:;169:;170:;171:;17\
    2:;173:;174:;175:;176:;177:;178:;169:1;170:1;167:1;168:1;171:1;172:1;173:1;175:1;174:1;176\
    :1;177:1;178:1;179:;179:1;180:;181:;181:1;182:;182:1;183:;184:;185:;185:1;186:;186:1;187:;\
    186:0;186:10;187:0"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 44) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 44, RouteRow007Check j :=
  Scan000325.checkRow (w := 44) RouteRow007 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 51) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 44 := @Nat.sub_lt_sub_right j.val 51 7 h j.isLt
  let k : Fin 44 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "188:;189:;190:;191:;192:;193:;194:;195:;196:;1\
    97:;198:;199:;200:;201:;192:1;193:1;190:1;191:1;194:1;195:1;196:1;198:1;197:1;199:1;200:1;201:\
    1;202:;202:1;203:;204:;204:1;205:;205:1;206:;207:;208:;208:1;209:;209:1;210:;209:0;209:10;210:\
    0"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 43) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 43, RouteRow008Check j :=
  Scan000325.checkRow (w := 43) RouteRow008 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 51) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 43 := @Nat.sub_lt_sub_right j.val 51 8 h j.isLt
  let k : Fin 43 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "211:;212:;213:;214:;215:;216:;217:;218:;219:;2\
    20:;221:;222:;223:;214:1;215:1;212:1;213:1;216:1;217:1;218:1;220:1;219:1;221:1;222:1;223:1;224\
    :;224:1;225:;226:;226:1;227:;227:1;228:;229:;230:;230:1;231:;231:1;232:;231:0;231:10;232:0"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 42) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 42, RouteRow009Check j :=
  Scan000325.checkRow (w := 42) RouteRow009 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 51) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 42 := @Nat.sub_lt_sub_right j.val 51 9 h j.isLt
  let k : Fin 42 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "233:;234:;235:;236:;237:;238:;239:;240:;241:;2\
    42:;243:;244:;245:;246:;247:;248:;249:;250:;251:;252:;253:;254:;255:;256:;257:;258:;259:;260:;\
    261:;262:;263:;264:;265:;266:;267:;268:;269:;270:;268:0;269:0;270:0"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 41) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 41, RouteRow010Check j :=
  Scan000325.checkRow (w := 41) RouteRow010 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 51) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 41 := @Nat.sub_lt_sub_right j.val 51 10 h j.isLt
  let k : Fin 41 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "271:;272:;273:;274:;275:;276:;277:;278:;279:;2\
    80:;281:;282:;283:;284:;285:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;\
    299:;300:;301:;302:;303:;304:;305:;306:;307:;305:0;306:0;307:0"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 40) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 40, RouteRow011Check j :=
  Scan000325.checkRow (w := 40) RouteRow011 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 51) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 40 := @Nat.sub_lt_sub_right j.val 51 11 h j.isLt
  let k : Fin 40 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "308:;309:;310:;311:;312:;313:;314:;315:;316:;3\
    17:;318:;319:;320:;321:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;\
    336:;337:;338:;339:;340:;341:;342:;343:;341:0;342:0;343:0"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 39) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 39, RouteRow012Check j :=
  Scan000325.checkRow (w := 39) RouteRow012 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 51) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 39 := @Nat.sub_lt_sub_right j.val 51 12 h j.isLt
  let k : Fin 39 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "344:;345:;346:;347:;348:;349:;350:;351:;352:;3\
    53:;354:;355:;356:;357:;358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;370:;371:;\
    372:;373:;374:;375:;376:;377:;378:;376:0;377:0;378:0"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 38) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 38, RouteRow013Check j :=
  Scan000325.checkRow (w := 38) RouteRow013 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 51) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 38 := @Nat.sub_lt_sub_right j.val 51 13 h j.isLt
  let k : Fin 38 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "379:;380:;381:;382:;383:;384:;385:;386:;387:;3\
    88:;389:;390:;391:;392:;393:;394:;395:;396:;397:;398:;399:;400:;401:;402:;403:;404:;405:;406:;\
    407:;408:;409:;410:;411:;412:;410:0;411:0;412:0"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 37) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 37, RouteRow014Check j :=
  Scan000325.checkRow (w := 37) RouteRow014 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 51) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 37 := @Nat.sub_lt_sub_right j.val 51 14 h j.isLt
  let k : Fin 37 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "413:;414:;415:;416:;417:;418:;419:;420:;421:;4\
    22:;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;433:;434:;435:;436:;437:;438:;439:;440:;\
    441:;442:;443:;444:;445:;443:0;444:0;445:0"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 36) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 36, RouteRow015Check j :=
  Scan000325.checkRow (w := 36) RouteRow015 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 51) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 36 := @Nat.sub_lt_sub_right j.val 51 15 h j.isLt
  let k : Fin 36 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "446:;447:;448:;449:;450:;451:;452:;453:;454:;4\
    55:;456:;457:;458:;459:;460:;461:;462:;463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;\
    474:;475:;476:;477:;475:0;476:0;477:0"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 35) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 35, RouteRow016Check j :=
  Scan000325.checkRow (w := 35) RouteRow016 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 51) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 35 := @Nat.sub_lt_sub_right j.val 51 16 h j.isLt
  let k : Fin 35 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "478:;479:;480:;481:;482:;483:;484:;485:;486:;4\
    87:;488:;489:;490:;491:;492:;493:;494:;495:;496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;\
    506:;507:;508:;506:0;507:0;508:0"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 34) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 34, RouteRow017Check j :=
  Scan000325.checkRow (w := 34) RouteRow017 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 51) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 34 := @Nat.sub_lt_sub_right j.val 51 17 h j.isLt
  let k : Fin 34 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "509:;510:;511:;512:;513:;514:;515:;516:;517:;5\
    18:;519:;520:;521:;522:;523:;524:;525:;526:;527:;528:;529:;530:;531:;532:;533:;534:;535:;536:;\
    537:;538:;536:0;537:0;538:0"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 33) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 33, RouteRow018Check j :=
  Scan000325.checkRow (w := 33) RouteRow018 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 51) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 33 := @Nat.sub_lt_sub_right j.val 51 18 h j.isLt
  let k : Fin 33 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "539:;540:;541:;542:;543:;544:;545:;546:;547:;5\
    48:;549:;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563:;564:;565:;566:;\
    567:;565:0;566:0;567:0"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 32) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 32, RouteRow019Check j :=
  Scan000325.checkRow (w := 32) RouteRow019 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 51) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 32 := @Nat.sub_lt_sub_right j.val 51 19 h j.isLt
  let k : Fin 32 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "568:;569:;570:;571:;572:;573:;574:;575:;576:;5\
    77:;578:;579:;580:;581:;582:;583:;584:;585:;586:;587:;588:;589:;590:;591:;592:;593:;594:;595:;\
    593:0;594:0;595:0"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 31) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 31, RouteRow020Check j :=
  Scan000325.checkRow (w := 31) RouteRow020 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 51) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 31 := @Nat.sub_lt_sub_right j.val 51 20 h j.isLt
  let k : Fin 31 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "596:;597:;598:;599:;600:;601:;602:;603:;60\
    4:;605:;606:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;619:;620:;621:;62\
    2:;620:0;621:0;622:0"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 30) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 30, RouteRow021Check j :=
  Scan000325.checkRow (w := 30) RouteRow021 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 51) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 30 := @Nat.sub_lt_sub_right j.val 51 21 h j.isLt
  let k : Fin 30 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "308:1;309:1;623:;624:;310:1;311:1;312:1;314:1;\
    313:1;315:1;316:1;317:1;331:1;330:1;332:1;334:1;333:1;336:1;335:1;337:1;338:1;340:1;339:1;342:\
    1;341:1;343:1;342:10;341:10;343:10"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 29) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 29, RouteRow022Check j :=
  Scan000325.checkRow (w := 29) RouteRow022 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 51) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 29 := @Nat.sub_lt_sub_right j.val 51 22 h j.isLt
  let k : Fin 29 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "344:1;625:;626:;345:1;346:1;347:1;349:1;348:1;\
    350:1;351:1;352:1;366:1;365:1;367:1;369:1;368:1;371:1;370:1;372:1;373:1;375:1;374:1;377:1;376:\
    1;378:1;377:10;376:10;378:10"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 28) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 28, RouteRow023Check j :=
  Scan000325.checkRow (w := 28) RouteRow023 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 51) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 28 := @Nat.sub_lt_sub_right j.val 51 23 h j.isLt
  let k : Fin 28 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "233:1;234:1;237:1;238:1;239:1;241:1;240:1;242:\
    1;243:1;244:1;258:1;257:1;259:1;261:1;260:1;263:1;262:1;264:1;265:1;267:1;266:1;269:1;268:1;27\
    0:1;269:10;268:10;270:10"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 27) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 27, RouteRow024Check j :=
  Scan000325.checkRow (w := 27) RouteRow024 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 51) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 27 := @Nat.sub_lt_sub_right j.val 51 24 h j.isLt
  let k : Fin 27 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "271:1;274:1;275:1;276:1;278:1;277:1;279:1;280:\
    1;281:1;295:1;294:1;296:1;298:1;297:1;300:1;299:1;301:1;302:1;304:1;303:1;306:1;305:1;307:1;30\
    6:10;305:10;307:10"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 26) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 26, RouteRow025Check j :=
  Scan000325.checkRow (w := 26) RouteRow025 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 51) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 26 := @Nat.sub_lt_sub_right j.val 51 25 h j.isLt
  let k : Fin 26 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "379:1;380:1;381:1;383:1;382:1;384:1;385:1;386:\
    1;400:1;399:1;401:1;403:1;402:1;405:1;404:1;406:1;407:1;409:1;408:1;411:1;410:1;412:1;411:10;4\
    10:10;412:10"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 25) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 25, RouteRow026Check j :=
  Scan000325.checkRow (w := 25) RouteRow026 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 51) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 25 := @Nat.sub_lt_sub_right j.val 51 26 h j.isLt
  let k : Fin 25 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "413:1;414:1;416:1;415:1;417:1;418:1;419:1;433:\
    1;432:1;434:1;436:1;435:1;438:1;437:1;439:1;440:1;442:1;441:1;444:1;443:1;445:1;444:10;443:10;\
    445:10"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 24) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 24, RouteRow027Check j :=
  Scan000325.checkRow (w := 24) RouteRow027 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 51) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 24 := @Nat.sub_lt_sub_right j.val 51 27 h j.isLt
  let k : Fin 24 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "446:1;448:1;447:1;449:1;450:1;451:1;465:1;464:\
    1;466:1;468:1;467:1;470:1;469:1;471:1;472:1;474:1;473:1;476:1;475:1;477:1;476:10;475:10;477:10"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 23) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 23, RouteRow028Check j :=
  Scan000325.checkRow (w := 23) RouteRow028 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 51) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 23 := @Nat.sub_lt_sub_right j.val 51 28 h j.isLt
  let k : Fin 23 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "509:1;627:;510:1;511:1;512:1;526:1;525:1;5\
    27:1;529:1;528:1;531:1;530:1;532:1;533:1;535:1;534:1;537:1;536:1;538:1;537:10;536:10;538:1\
    0"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 22) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 22, RouteRow029Check j :=
  Scan000325.checkRow (w := 22) RouteRow029 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 51) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 22 := @Nat.sub_lt_sub_right j.val 51 29 h j.isLt
  let k : Fin 22 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "478:1;480:1;481:1;482:1;496:1;495:1;497:1;499:\
    1;498:1;501:1;500:1;502:1;503:1;505:1;504:1;507:1;506:1;508:1;507:10;506:10;508:10"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 21) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 21, RouteRow030Check j :=
  Scan000325.checkRow (w := 21) RouteRow030 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 51) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 21 := @Nat.sub_lt_sub_right j.val 51 30 h j.isLt
  let k : Fin 21 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "539:1;540:1;541:1;555:1;554:1;556:1;558:1;557:\
    1;560:1;559:1;561:1;562:1;564:1;563:1;566:1;565:1;567:1;566:10;565:10;567:10"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 20) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 20, RouteRow031Check j :=
  Scan000325.checkRow (w := 20) RouteRow031 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 51) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 20 := @Nat.sub_lt_sub_right j.val 51 31 h j.isLt
  let k : Fin 20 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "568:1;569:1;583:1;582:1;584:1;586:1;585:1;588:\
    1;587:1;589:1;590:1;592:1;591:1;594:1;593:1;595:1;594:10;593:10;595:10"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 19) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 19, RouteRow032Check j :=
  Scan000325.checkRow (w := 19) RouteRow032 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 51) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 19 := @Nat.sub_lt_sub_right j.val 51 32 h j.isLt
  let k : Fin 19 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "596:1;610:1;609:1;611:1;613:1;612:1;615:1;614:\
    1;616:1;617:1;619:1;618:1;621:1;620:1;622:1;621:10;620:10;622:10"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 18) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 18, RouteRow033Check j :=
  Scan000325.checkRow (w := 18) RouteRow033 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 51) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 18 := @Nat.sub_lt_sub_right j.val 51 33 h j.isLt
  let k : Fin 18 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "628:;629:;630:;631:;632:;633:;634:;635:;636:;6\
    37:;638:;639:;640:;641:;639:0;640:0;641:0"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 17) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 17, RouteRow034Check j :=
  Scan000325.checkRow (w := 17) RouteRow034 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 51) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 17 := @Nat.sub_lt_sub_right j.val 51 34 h j.isLt
  let k : Fin 17 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "628:1;630:1;632:1;631:1;634:1;633:1;635:1;636:\
    1;638:1;637:1;640:1;639:1;641:1;640:10;639:10;641:10"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 16) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 16, RouteRow035Check j :=
  Scan000325.checkRow (w := 16) RouteRow035 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 51) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 16 := @Nat.sub_lt_sub_right j.val 51 35 h j.isLt
  let k : Fin 16 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "642:;643:;643:1;644:;644:1;645:;646:;647:;647:\
    1;648:;648:1;649:;648:0;648:10;649:0"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 15) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 15, RouteRow036Check j :=
  Scan000325.checkRow (w := 15) RouteRow036 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 51) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 15 := @Nat.sub_lt_sub_right j.val 51 36 h j.isLt
  let k : Fin 15 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "650:;651:;652:;653:;654:;655:;656:;657:;658:;6\
    59:;660:;658:0;659:0;660:0"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 14) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 14, RouteRow037Check j :=
  Scan000325.checkRow (w := 14) RouteRow037 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 51) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 14 := @Nat.sub_lt_sub_right j.val 51 37 h j.isLt
  let k : Fin 14 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "650:1;653:1;652:1;654:1;655:1;657:1;656:1;659:\
    1;658:1;660:1;659:10;658:10;660:10"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 13) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 13, RouteRow038Check j :=
  Scan000325.checkRow (w := 13) RouteRow038 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 51) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 13 := @Nat.sub_lt_sub_right j.val 51 38 h j.isLt
  let k : Fin 13 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "661:;662:;663:;664:;665:;666:;667:;668:;669:;6\
    67:0;668:0;669:0"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 12) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 12, RouteRow039Check j :=
  Scan000325.checkRow (w := 12) RouteRow039 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 51) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 12 := @Nat.sub_lt_sub_right j.val 51 39 h j.isLt
  let k : Fin 12 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "661:1;663:1;664:1;666:1;665:1;668:1;667:1;669:\
    1;668:10;667:10;669:10"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 11) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 11, RouteRow040Check j :=
  Scan000325.checkRow (w := 11) RouteRow040 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow040Valid (j : Fin 51) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 11 := @Nat.sub_lt_sub_right j.val 51 40 h j.isLt
  let k : Fin 11 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 40, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "670:;671:;672:;672:1;673:;673:1;674:;673:0;673\
    :10;674:0"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 10) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 10, RouteRow041Check j :=
  Scan000325.checkRow (w := 10) RouteRow041 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 51) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 10 := @Nat.sub_lt_sub_right j.val 51 41 h j.isLt
  let k : Fin 10 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

/-- The flag-action routes for row index 042. -/
def RouteRow042 : Array (Route 2) := doubleRoutes% "675:;676:;676:1;677:;677:1;678:;677:0;677:10;6\
    78:0"

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 9) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 9, RouteRow042Check j :=
  Scan000325.checkRow (w := 9) RouteRow042 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow042Valid (j : Fin 51) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluing (present := flagsPresent) (blockIndex 42, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 9 := @Nat.sub_lt_sub_right j.val 51 42 h j.isLt
  let k : Fin 9 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 42, j) hk

/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 2) := doubleRoutes% "679:;680:;681:;682:;683:;681:0;682:0;683:0"

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 8) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 8, RouteRow043Check j :=
  Scan000325.checkRow (w := 8) RouteRow043 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow043Valid (j : Fin 51) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluing (present := flagsPresent) (blockIndex 43, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 8 := @Nat.sub_lt_sub_right j.val 51 43 h j.isLt
  let k : Fin 8 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 43, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 2) := doubleRoutes% "679:1;682:1;681:1;683:1;682:10;681:10;683:10"

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 7) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 7, RouteRow044Check j :=
  Scan000325.checkRow (w := 7) RouteRow044 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow044Valid (j : Fin 51) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluing (present := flagsPresent) (blockIndex 44, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 7 := @Nat.sub_lt_sub_right j.val 51 44 h j.isLt
  let k : Fin 7 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 44, j) hk

/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "684:;685:;686:;687:;688:;689:"

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 6) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 6, RouteRow045Check j :=
  Scan000325.checkRow (w := 6) RouteRow045 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow045Valid (j : Fin 51) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluing (present := flagsPresent) (blockIndex 45, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 6 := @Nat.sub_lt_sub_right j.val 51 45 h j.isLt
  let k : Fin 6 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 45, j) hk

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "684:1;686:1;688:1;687:1;689:1"

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 5) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 5, RouteRow046Check j :=
  Scan000325.checkRow (w := 5) RouteRow046 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow046Valid (j : Fin 51) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluing (present := flagsPresent) (blockIndex 46, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 5 := @Nat.sub_lt_sub_right j.val 51 46 h j.isLt
  let k : Fin 5 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 46, j) hk

/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "690:;691:;691:1;692:"

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 4) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 4, RouteRow047Check j :=
  Scan000325.checkRow (w := 4) RouteRow047 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow047Valid (j : Fin 51) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluing (present := flagsPresent) (blockIndex 47, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 4 := @Nat.sub_lt_sub_right j.val 51 47 h j.isLt
  let k : Fin 4 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 47, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314


open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "684:0;685:0;686:0"

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 3) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 3, RouteRow048Check j :=
  Scan000325.checkRow (w := 3) RouteRow048 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow048Valid (j : Fin 51) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluing (present := flagsPresent) (blockIndex 48, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 3 := @Nat.sub_lt_sub_right j.val 51 48 h j.isLt
  let k : Fin 3 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 48, j) hk

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "684:10;686:10"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 2) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 2, RouteRow049Check j :=
  Scan000325.checkRow (w := 2) RouteRow049 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow049Valid (j : Fin 51) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 2 := @Nat.sub_lt_sub_right j.val 51 49 h j.isLt
  let k : Fin 2 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 49, j) hk

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "690:0"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 1) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 1, RouteRow050Check j :=
  Scan000325.checkRow (w := 1) RouteRow050 (fun j route =>
    packedRouteOK 51 6 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow050Valid (j : Fin 51) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 1 := @Nat.sub_lt_sub_right j.val 51 50 h j.isLt
  let k : Fin 1 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 50, j) hk

end EN.Certificate.ReplayFlagActions.Block314
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block314 -/
section
/- EN.Certificate.ReplayFlagActions.Block314.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block314



open EN.Certificate.ReplayGluingRows.Block314 VerifiedFlagAction



/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 2)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow014, RouteRow015, RouteRow016,
    RouteRow017, RouteRow018, RouteRow019, RouteRow020, RouteRow021, RouteRow022, RouteRow023,
    RouteRow024, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow034, RouteRow035, RouteRow036, RouteRow037,
    RouteRow038, RouteRow039, RouteRow040, RouteRow041, RouteRow042, RouteRow043, RouteRow044,
    RouteRow045, RouteRow046, RouteRow047, RouteRow048, RouteRow049, RouteRow050]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 51) : Route 2 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 51) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 51) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16))))
    (j : Fin 51) (h : (indexFromSlice (0 : Fin ((51 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((51 + 15) / 16)) i) j := by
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
theorem rowsPart1 (i : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16))))
    (j : Fin 51) (h : (indexFromSlice (1 : Fin ((51 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((51 + 15) / 16)) i) j := by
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
theorem rowsPart2 (i : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16))))
    (j : Fin 51) (h : (indexFromSlice (2 : Fin ((51 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((51 + 15) / 16)) i) j := by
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
theorem rowsPart3 (i : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16))))
    (j : Fin 51) (h : (indexFromSlice (3 : Fin ((51 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((51 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow048Valid j h
  · exact RouteRow049Valid j h
  · exact RouteRow050Valid j h

theorem routesOK : ∀ i j : Fin 51, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h
  · exact fun i j h => rowsPart3 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 51) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 51) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block314
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block314 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block314



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block314.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block314.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block314.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block314.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block314.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block314.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block314.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block314.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block314.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block314
end
end
end
