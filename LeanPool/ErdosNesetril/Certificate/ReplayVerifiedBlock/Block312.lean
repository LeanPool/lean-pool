/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock312.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block312Matrix

/-! Check gluing witnesses and assemble the verified table for block 312. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block312.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block312.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block312.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312



open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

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
    Representatives1536.representativesPart, Representatives1568.representativesPart,
    Representatives1600.representativesPart, Representatives1632.representativesPart,
    Representatives1664.representativesPart, Representatives1696.representativesPart,
    Representatives1728.representativesPart, Representatives1760.representativesPart,
    Representatives1792.representativesPart, Representatives1824.representativesPart,
    Representatives1856.representativesPart, Representatives1888.representativesPart,
    Representatives1920.representativesPart, Representatives1952.representativesPart,
    Representatives1984.representativesPart, Representatives2016.representativesPart,
    Representatives2048.representativesPart, Representatives2080.representativesPart,
    Representatives2112.representativesPart, Representatives2144.representativesPart,
    Representatives2176.representativesPart, Representatives2208.representativesPart,
    Representatives2240.representativesPart, Representatives2272.representativesPart,
    Representatives2304.representativesPart, Representatives2336.representativesPart,
    Representatives2368.representativesPart, Representatives2400.representativesPart,
    Representatives2432.representativesPart, Representatives2464.representativesPart,
    Representatives2496.representativesPart, Representatives2528.representativesPart,
    Representatives2560.representativesPart, Representatives2592.representativesPart,
    Representatives2624.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block312
end
end

/- EN.Certificate.ReplayFlagActions.Block312.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11, 14, 15, 12, 13, 16, 17,
    19, 18, 20, 21, 22, 24, 23, 48, 49, 52, 53, 50, 51, 54, 55, 57, 56, 58, 59, 60, 62, 61, 63,
    64, 65, 67, 66, 68, 69, 70, 25, 26, 29, 30, 27, 28, 31, 32, 34, 33, 35, 36, 37, 39, 38, 40,
    41, 42, 44, 43, 45, 46, 47, 71, 73, 72, 75, 74, 76, 78, 77, 79, 81, 80, 82, 84, 83, 85, 87,
    86, 88, 90, 89, 91, 92, 94, 93]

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

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 1 → VerifiedFlagAction block root flagsPresent := ![action0]

end EN.Certificate.ReplayFlagActions.Block312
end

/- EN.Certificate.ReplayFlagActions.Block312.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312



open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction


/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 1 → Array ℕ := ![action0Images]

theorem imageTable_eq (g : Fin 1) : imageTable g = (actions g).images := by
  fin_cases g
  rfl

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
    12), (0, 13), (0, 16), (0, 17), (0, 18), (0, 20), (0, 21), (0, 22), (0, 23), (0, 25), (0,
    26), (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 34), (0, 35), (0,
    36), (0, 37), (0, 38)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := #[(0, 39), (0, 40), (0, 41), (0, 42), (0, 43), (0, 44), (0, 45), (0, 46), (0,
    47), (0, 71), (0, 72), (0, 74), (0, 76), (0, 77), (0, 79), (0, 80), (0, 82), (0, 83), (0,
    85), (0, 86), (0, 88), (0, 89), (0, 91), (0, 92), (0, 93), (1, 1), (1, 2), (1, 3), (1, 4),
    (1, 5), (1, 6), (1, 7)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1,
    16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1,
    26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1,
    36), (1, 37), (1, 38), (1, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(1, 40), (1, 41), (1, 42), (1, 43), (1, 44), (1, 45), (1, 46), (1, 47), (1,
    48), (1, 49), (1, 50), (1, 51), (1, 52), (1, 53), (1, 54), (1, 55), (1, 56), (1, 57), (1,
    58), (1, 59), (1, 60), (1, 61), (1, 62), (1, 63), (1, 64), (1, 65), (1, 66), (1, 67), (1,
    68), (1, 69), (1, 70), (1, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(1, 72), (1, 73), (1, 74), (1, 75), (1, 76), (1, 77), (1, 78), (1, 79), (1,
    80), (1, 81), (1, 82), (1, 83), (1, 84), (1, 85), (1, 86), (1, 87), (1, 88), (1, 89), (1,
    90), (1, 91), (1, 92), (1, 93), (1, 94), (3, 3), (3, 4), (3, 5), (3, 6), (3, 9), (3, 10),
    (3, 11), (3, 12), (3, 13)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(3, 16), (3, 17), (3, 18), (3, 20), (3, 21), (3, 22), (3, 23), (3, 25), (3,
    26), (3, 27), (3, 28), (3, 29), (3, 30), (3, 31), (3, 32), (3, 33), (3, 34), (3, 35), (3,
    36), (3, 37), (3, 38), (3, 39), (3, 40), (3, 41), (3, 42), (3, 43), (3, 44), (3, 45), (3,
    46), (3, 47), (3, 71), (3, 72)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(3, 74), (3, 76), (3, 77), (3, 79), (3, 80), (3, 82), (3, 83), (3, 85), (3,
    86), (3, 88), (3, 89), (3, 91), (3, 92), (3, 93), (4, 4), (4, 5), (4, 6), (4, 9), (4, 10),
    (4, 11), (4, 12), (4, 13), (4, 16), (4, 17), (4, 18), (4, 20), (4, 21), (4, 22), (4, 23),
    (4, 25), (4, 26), (4, 27)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(4, 28), (4, 29), (4, 30), (4, 31), (4, 32), (4, 33), (4, 34), (4, 35), (4,
    36), (4, 37), (4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4, 43), (4, 44), (4, 45), (4,
    46), (4, 47), (4, 71), (4, 72), (4, 74), (4, 76), (4, 77), (4, 79), (4, 80), (4, 82), (4,
    83), (4, 85), (4, 86), (4, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(4, 89), (4, 91), (4, 92), (4, 93), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9),
    (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 19),
    (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25), (5, 26), (5, 27), (5, 28), (5, 29),
    (5, 30), (5, 31), (5, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(5, 33), (5, 34), (5, 35), (5, 36), (5, 37), (5, 38), (5, 39), (5, 40), (5,
    41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 46), (5, 47), (5, 48), (5, 49), (5, 50), (5,
    51), (5, 52), (5, 53), (5, 54), (5, 55), (5, 56), (5, 57), (5, 58), (5, 59), (5, 60), (5,
    61), (5, 62), (5, 63), (5, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(5, 65), (5, 66), (5, 67), (5, 68), (5, 69), (5, 70), (5, 71), (5, 72), (5,
    73), (5, 74), (5, 75), (5, 76), (5, 77), (5, 78), (5, 79), (5, 80), (5, 81), (5, 82), (5,
    83), (5, 84), (5, 85), (5, 86), (5, 87), (5, 88), (5, 89), (5, 90), (5, 91), (5, 92), (5,
    93), (5, 94), (6, 6), (6, 7)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15), (6,
    16), (6, 17), (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (6, 23), (6, 24), (6, 25), (6,
    26), (6, 27), (6, 28), (6, 29), (6, 30), (6, 31), (6, 32), (6, 33), (6, 34), (6, 35), (6,
    36), (6, 37), (6, 38), (6, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(6, 40), (6, 41), (6, 42), (6, 43), (6, 44), (6, 45), (6, 46), (6, 47), (6,
    48), (6, 49), (6, 50), (6, 51), (6, 52), (6, 53), (6, 54), (6, 55), (6, 56), (6, 57), (6,
    58), (6, 59), (6, 60), (6, 61), (6, 62), (6, 63), (6, 64), (6, 65), (6, 66), (6, 67), (6,
    68), (6, 69), (6, 70), (6, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(6, 72), (6, 73), (6, 74), (6, 75), (6, 76), (6, 77), (6, 78), (6, 79), (6,
    80), (6, 81), (6, 82), (6, 83), (6, 84), (6, 85), (6, 86), (6, 87), (6, 88), (6, 89), (6,
    90), (6, 91), (6, 92), (6, 93), (6, 94), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9,
    16), (9, 17), (9, 18), (9, 20)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(9, 21), (9, 22), (9, 23), (9, 25), (9, 26), (9, 27), (9, 28), (9, 29), (9,
    30), (9, 31), (9, 32), (9, 33), (9, 34), (9, 35), (9, 36), (9, 37), (9, 38), (9, 39), (9,
    40), (9, 41), (9, 42), (9, 43), (9, 44), (9, 45), (9, 46), (9, 47), (9, 71), (9, 72), (9,
    74), (9, 76), (9, 77), (9, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(9, 80), (9, 82), (9, 83), (9, 85), (9, 86), (9, 88), (9, 89), (9, 91), (9,
    92), (9, 93), (10, 10), (10, 11), (10, 12), (10, 13), (10, 16), (10, 17), (10, 18), (10,
    20), (10, 21), (10, 22), (10, 23), (10, 25), (10, 26), (10, 27), (10, 28), (10, 29), (10,
    30), (10, 31), (10, 32), (10, 33), (10, 34), (10, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(10, 36), (10, 37), (10, 38), (10, 39), (10, 40), (10, 41), (10, 42), (10,
    43), (10, 44), (10, 45), (10, 46), (10, 47), (10, 71), (10, 72), (10, 74), (10, 76), (10,
    77), (10, 79), (10, 80), (10, 82), (10, 83), (10, 85), (10, 86), (10, 88), (10, 89), (10,
    91), (10, 92), (10, 93), (11, 11), (11, 12), (11, 13), (11, 16)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(11, 17), (11, 18), (11, 20), (11, 21), (11, 22), (11, 23), (11, 25), (11,
    26), (11, 27), (11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11, 34), (11,
    35), (11, 36), (11, 37), (11, 38), (11, 39), (11, 40), (11, 41), (11, 42), (11, 43), (11,
    44), (11, 45), (11, 46), (11, 47), (11, 71), (11, 72), (11, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(11, 76), (11, 77), (11, 79), (11, 80), (11, 82), (11, 83), (11, 85), (11,
    86), (11, 88), (11, 89), (11, 91), (11, 92), (11, 93), (12, 12), (12, 13), (12, 14), (12,
    15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (12,
    24), (12, 25), (12, 26), (12, 27), (12, 28), (12, 29), (12, 30)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (12,
    38), (12, 39), (12, 40), (12, 41), (12, 42), (12, 43), (12, 44), (12, 45), (12, 46), (12,
    47), (12, 48), (12, 49), (12, 50), (12, 51), (12, 52), (12, 53), (12, 54), (12, 55), (12,
    56), (12, 57), (12, 58), (12, 59), (12, 60), (12, 61), (12, 62)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(12, 63), (12, 64), (12, 65), (12, 66), (12, 67), (12, 68), (12, 69), (12,
    70), (12, 71), (12, 72), (12, 73), (12, 74), (12, 75), (12, 76), (12, 77), (12, 78), (12,
    79), (12, 80), (12, 81), (12, 82), (12, 83), (12, 84), (12, 85), (12, 86), (12, 87), (12,
    88), (12, 89), (12, 90), (12, 91), (12, 92), (12, 93), (12, 94)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(13, 13), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13,
    20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13, 26), (13, 27), (13, 28), (13,
    29), (13, 30), (13, 31), (13, 32), (13, 33), (13, 34), (13, 35), (13, 36), (13, 37), (13,
    38), (13, 39), (13, 40), (13, 41), (13, 42), (13, 43), (13, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(13, 45), (13, 46), (13, 47), (13, 48), (13, 49), (13, 50), (13, 51), (13,
    52), (13, 53), (13, 54), (13, 55), (13, 56), (13, 57), (13, 58), (13, 59), (13, 60), (13,
    61), (13, 62), (13, 63), (13, 64), (13, 65), (13, 66), (13, 67), (13, 68), (13, 69), (13,
    70), (13, 71), (13, 72), (13, 73), (13, 74), (13, 75), (13, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(13, 77), (13, 78), (13, 79), (13, 80), (13, 81), (13, 82), (13, 83), (13,
    84), (13, 85), (13, 86), (13, 87), (13, 88), (13, 89), (13, 90), (13, 91), (13, 92), (13,
    93), (13, 94), (16, 16), (16, 17), (16, 18), (16, 20), (16, 21), (16, 22), (16, 23), (16,
    25), (16, 26), (16, 27), (16, 28), (16, 29), (16, 30), (16, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(16, 32), (16, 33), (16, 34), (16, 35), (16, 36), (16, 37), (16, 38), (16,
    39), (16, 40), (16, 41), (16, 42), (16, 43), (16, 44), (16, 45), (16, 46), (16, 47), (16,
    71), (16, 72), (16, 74), (16, 76), (16, 77), (16, 79), (16, 80), (16, 82), (16, 83), (16,
    85), (16, 86), (16, 88), (16, 89), (16, 91), (16, 92), (16, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(17, 17), (17, 18), (17, 20), (17, 21), (17, 22), (17, 23), (17, 25), (17,
    26), (17, 27), (17, 28), (17, 29), (17, 30), (17, 31), (17, 32), (17, 33), (17, 34), (17,
    35), (17, 36), (17, 37), (17, 38), (17, 39), (17, 40), (17, 41), (17, 42), (17, 43), (17,
    44), (17, 45), (17, 46), (17, 47), (17, 71), (17, 72), (17, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(17, 76), (17, 77), (17, 79), (17, 80), (17, 82), (17, 83), (17, 85), (17,
    86), (17, 88), (17, 89), (17, 91), (17, 92), (17, 93), (18, 18), (18, 19), (18, 20), (18,
    21), (18, 22), (18, 23), (18, 24), (18, 25), (18, 26), (18, 27), (18, 28), (18, 29), (18,
    30), (18, 31), (18, 32), (18, 33), (18, 34), (18, 35), (18, 36)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(18, 37), (18, 38), (18, 39), (18, 40), (18, 41), (18, 42), (18, 43), (18,
    44), (18, 45), (18, 46), (18, 47), (18, 48), (18, 49), (18, 50), (18, 51), (18, 52), (18,
    53), (18, 54), (18, 55), (18, 56), (18, 57), (18, 58), (18, 59), (18, 60), (18, 61), (18,
    62), (18, 63), (18, 64), (18, 65), (18, 66), (18, 67), (18, 68)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(18, 69), (18, 70), (18, 71), (18, 72), (18, 73), (18, 74), (18, 75), (18,
    76), (18, 77), (18, 78), (18, 79), (18, 80), (18, 81), (18, 82), (18, 83), (18, 84), (18,
    85), (18, 86), (18, 87), (18, 88), (18, 89), (18, 90), (18, 91), (18, 92), (18, 93), (18,
    94), (20, 20), (20, 21), (20, 22), (20, 23), (20, 25), (20, 26)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(20, 27), (20, 28), (20, 29), (20, 30), (20, 31), (20, 32), (20, 33), (20,
    34), (20, 35), (20, 36), (20, 37), (20, 38), (20, 39), (20, 40), (20, 41), (20, 42), (20,
    43), (20, 44), (20, 45), (20, 46), (20, 47), (20, 71), (20, 72), (20, 74), (20, 76), (20,
    77), (20, 79), (20, 80), (20, 82), (20, 83), (20, 85), (20, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(20, 88), (20, 89), (20, 91), (20, 92), (20, 93), (21, 21), (21, 22), (21,
    23), (21, 25), (21, 26), (21, 27), (21, 28), (21, 29), (21, 30), (21, 31), (21, 32), (21,
    33), (21, 34), (21, 35), (21, 36), (21, 37), (21, 38), (21, 39), (21, 40), (21, 41), (21,
    42), (21, 43), (21, 44), (21, 45), (21, 46), (21, 47), (21, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(21, 72), (21, 74), (21, 76), (21, 77), (21, 79), (21, 80), (21, 82), (21,
    83), (21, 85), (21, 86), (21, 88), (21, 89), (21, 91), (21, 92), (21, 93), (22, 22), (22,
    23), (22, 25), (22, 26), (22, 27), (22, 28), (22, 29), (22, 30), (22, 31), (22, 32), (22,
    33), (22, 34), (22, 35), (22, 36), (22, 37), (22, 38), (22, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := #[(22, 40), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 46), (22,
    47), (22, 71), (22, 72), (22, 74), (22, 76), (22, 77), (22, 79), (22, 80), (22, 82), (22,
    83), (22, 85), (22, 86), (22, 88), (22, 89), (22, 91), (22, 92), (22, 93), (23, 23), (23,
    24), (23, 25), (23, 26), (23, 27), (23, 28), (23, 29), (23, 30)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := #[(23, 31), (23, 32), (23, 33), (23, 34), (23, 35), (23, 36), (23, 37), (23,
    38), (23, 39), (23, 40), (23, 41), (23, 42), (23, 43), (23, 44), (23, 45), (23, 46), (23,
    47), (23, 48), (23, 49), (23, 50), (23, 51), (23, 52), (23, 53), (23, 54), (23, 55), (23,
    56), (23, 57), (23, 58), (23, 59), (23, 60), (23, 61), (23, 62)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := #[(23, 63), (23, 64), (23, 65), (23, 66), (23, 67), (23, 68), (23, 69), (23,
    70), (23, 71), (23, 72), (23, 73), (23, 74), (23, 75), (23, 76), (23, 77), (23, 78), (23,
    79), (23, 80), (23, 81), (23, 82), (23, 83), (23, 84), (23, 85), (23, 86), (23, 87), (23,
    88), (23, 89), (23, 90), (23, 91), (23, 92), (23, 93), (23, 94)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := #[(25, 25), (25, 26), (25, 27), (25, 28), (25, 29), (25, 30), (25, 31), (25,
    32), (25, 33), (25, 34), (25, 35), (25, 36), (25, 37), (25, 38), (25, 39), (25, 40), (25,
    41), (25, 42), (25, 43), (25, 44), (25, 45), (25, 46), (25, 47), (25, 48), (25, 49), (25,
    50), (25, 51), (25, 52), (25, 53), (25, 54), (25, 55), (25, 56)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := #[(25, 57), (25, 58), (25, 59), (25, 60), (25, 61), (25, 62), (25, 63), (25,
    64), (25, 65), (25, 66), (25, 67), (25, 68), (25, 69), (25, 70), (25, 71), (25, 72), (25,
    73), (25, 74), (25, 75), (25, 76), (25, 77), (25, 78), (25, 79), (25, 80), (25, 81), (25,
    82), (25, 83), (25, 84), (25, 85), (25, 86), (25, 87), (25, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := #[(25, 89), (25, 90), (25, 91), (25, 92), (25, 93), (25, 94), (26, 26), (26,
    27), (26, 28), (26, 29), (26, 30), (26, 31), (26, 32), (26, 33), (26, 34), (26, 35), (26,
    36), (26, 37), (26, 38), (26, 39), (26, 40), (26, 41), (26, 42), (26, 43), (26, 44), (26,
    45), (26, 46), (26, 47), (26, 48), (26, 49), (26, 50), (26, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := #[(26, 52), (26, 53), (26, 54), (26, 55), (26, 56), (26, 57), (26, 58), (26,
    59), (26, 60), (26, 61), (26, 62), (26, 63), (26, 64), (26, 65), (26, 66), (26, 67), (26,
    68), (26, 69), (26, 70), (26, 71), (26, 72), (26, 73), (26, 74), (26, 75), (26, 76), (26,
    77), (26, 78), (26, 79), (26, 80), (26, 81), (26, 82), (26, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := #[(26, 84), (26, 85), (26, 86), (26, 87), (26, 88), (26, 89), (26, 90), (26,
    91), (26, 92), (26, 93), (26, 94), (27, 27), (27, 28), (27, 29), (27, 30), (27, 31), (27,
    32), (27, 33), (27, 34), (27, 35), (27, 36), (27, 37), (27, 38), (27, 39), (27, 40), (27,
    41), (27, 42), (27, 43), (27, 44), (27, 45), (27, 46), (27, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := #[(27, 48), (27, 49), (27, 50), (27, 51), (27, 52), (27, 53), (27, 54), (27,
    55), (27, 56), (27, 57), (27, 58), (27, 59), (27, 60), (27, 61), (27, 62), (27, 63), (27,
    64), (27, 65), (27, 66), (27, 67), (27, 68), (27, 69), (27, 70), (27, 71), (27, 72), (27,
    73), (27, 74), (27, 75), (27, 76), (27, 77), (27, 78), (27, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := #[(27, 80), (27, 81), (27, 82), (27, 83), (27, 84), (27, 85), (27, 86), (27,
    87), (27, 88), (27, 89), (27, 90), (27, 91), (27, 92), (27, 93), (27, 94), (28, 28), (28,
    29), (28, 30), (28, 31), (28, 32), (28, 33), (28, 34), (28, 35), (28, 36), (28, 37), (28,
    38), (28, 39), (28, 40), (28, 41), (28, 42), (28, 43), (28, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := #[(28, 45), (28, 46), (28, 47), (28, 48), (28, 49), (28, 50), (28, 51), (28,
    52), (28, 53), (28, 54), (28, 55), (28, 56), (28, 57), (28, 58), (28, 59), (28, 60), (28,
    61), (28, 62), (28, 63), (28, 64), (28, 65), (28, 66), (28, 67), (28, 68), (28, 69), (28,
    70), (28, 71), (28, 72), (28, 73), (28, 74), (28, 75), (28, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := #[(28, 77), (28, 78), (28, 79), (28, 80), (28, 81), (28, 82), (28, 83), (28,
    84), (28, 85), (28, 86), (28, 87), (28, 88), (28, 89), (28, 90), (28, 91), (28, 92), (28,
    93), (28, 94), (29, 29), (29, 30), (29, 31), (29, 32), (29, 33), (29, 34), (29, 35), (29,
    36), (29, 37), (29, 38), (29, 39), (29, 40), (29, 41), (29, 42)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := #[(29, 43), (29, 44), (29, 45), (29, 46), (29, 47), (29, 48), (29, 49), (29,
    50), (29, 51), (29, 52), (29, 53), (29, 54), (29, 55), (29, 56), (29, 57), (29, 58), (29,
    59), (29, 60), (29, 61), (29, 62), (29, 63), (29, 64), (29, 65), (29, 66), (29, 67), (29,
    68), (29, 69), (29, 70), (29, 71), (29, 72), (29, 73), (29, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := #[(29, 75), (29, 76), (29, 77), (29, 78), (29, 79), (29, 80), (29, 81), (29,
    82), (29, 83), (29, 84), (29, 85), (29, 86), (29, 87), (29, 88), (29, 89), (29, 90), (29,
    91), (29, 92), (29, 93), (29, 94), (30, 30), (30, 31), (30, 32), (30, 33), (30, 34), (30,
    35), (30, 36), (30, 37), (30, 38), (30, 39), (30, 40), (30, 41)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := #[(30, 42), (30, 43), (30, 44), (30, 45), (30, 46), (30, 47), (30, 48), (30,
    49), (30, 50), (30, 51), (30, 52), (30, 53), (30, 54), (30, 55), (30, 56), (30, 57), (30,
    58), (30, 59), (30, 60), (30, 61), (30, 62), (30, 63), (30, 64), (30, 65), (30, 66), (30,
    67), (30, 68), (30, 69), (30, 70), (30, 71), (30, 72), (30, 73)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := #[(30, 74), (30, 75), (30, 76), (30, 77), (30, 78), (30, 79), (30, 80), (30,
    81), (30, 82), (30, 83), (30, 84), (30, 85), (30, 86), (30, 87), (30, 88), (30, 89), (30,
    90), (30, 91), (30, 92), (30, 93), (30, 94), (31, 31), (31, 32), (31, 33), (31, 34), (31,
    35), (31, 36), (31, 37), (31, 38), (31, 39), (31, 40), (31, 41)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := #[(31, 42), (31, 43), (31, 44), (31, 45), (31, 46), (31, 47), (31, 48), (31,
    49), (31, 50), (31, 51), (31, 52), (31, 53), (31, 54), (31, 55), (31, 56), (31, 57), (31,
    58), (31, 59), (31, 60), (31, 61), (31, 62), (31, 63), (31, 64), (31, 65), (31, 66), (31,
    67), (31, 68), (31, 69), (31, 70), (31, 71), (31, 72), (31, 73)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := #[(31, 74), (31, 75), (31, 76), (31, 77), (31, 78), (31, 79), (31, 80), (31,
    81), (31, 82), (31, 83), (31, 84), (31, 85), (31, 86), (31, 87), (31, 88), (31, 89), (31,
    90), (31, 91), (31, 92), (31, 93), (31, 94), (32, 32), (32, 33), (32, 34), (32, 35), (32,
    36), (32, 37), (32, 38), (32, 39), (32, 40), (32, 41), (32, 42)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := #[(32, 43), (32, 44), (32, 45), (32, 46), (32, 47), (32, 48), (32, 49), (32,
    50), (32, 51), (32, 52), (32, 53), (32, 54), (32, 55), (32, 56), (32, 57), (32, 58), (32,
    59), (32, 60), (32, 61), (32, 62), (32, 63), (32, 64), (32, 65), (32, 66), (32, 67), (32,
    68), (32, 69), (32, 70), (32, 71), (32, 72), (32, 73), (32, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := #[(32, 75), (32, 76), (32, 77), (32, 78), (32, 79), (32, 80), (32, 81), (32,
    82), (32, 83), (32, 84), (32, 85), (32, 86), (32, 87), (32, 88), (32, 89), (32, 90), (32,
    91), (32, 92), (32, 93), (32, 94), (33, 33), (33, 34), (33, 35), (33, 36), (33, 37), (33,
    38), (33, 39), (33, 40), (33, 41), (33, 42), (33, 43), (33, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := #[(33, 45), (33, 46), (33, 47), (33, 48), (33, 49), (33, 50), (33, 51), (33,
    52), (33, 53), (33, 54), (33, 55), (33, 56), (33, 57), (33, 58), (33, 59), (33, 60), (33,
    61), (33, 62), (33, 63), (33, 64), (33, 65), (33, 66), (33, 67), (33, 68), (33, 69), (33,
    70), (33, 71), (33, 72), (33, 73), (33, 74), (33, 75), (33, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := #[(33, 77), (33, 78), (33, 79), (33, 80), (33, 81), (33, 82), (33, 83), (33,
    84), (33, 85), (33, 86), (33, 87), (33, 88), (33, 89), (33, 90), (33, 91), (33, 92), (33,
    93), (33, 94), (34, 34), (34, 35), (34, 36), (34, 37), (34, 38), (34, 39), (34, 40), (34,
    41), (34, 42), (34, 43), (34, 44), (34, 45), (34, 46), (34, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := #[(34, 48), (34, 49), (34, 50), (34, 51), (34, 52), (34, 53), (34, 54), (34,
    55), (34, 56), (34, 57), (34, 58), (34, 59), (34, 60), (34, 61), (34, 62), (34, 63), (34,
    64), (34, 65), (34, 66), (34, 67), (34, 68), (34, 69), (34, 70), (34, 71), (34, 72), (34,
    73), (34, 74), (34, 75), (34, 76), (34, 77), (34, 78), (34, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := #[(34, 80), (34, 81), (34, 82), (34, 83), (34, 84), (34, 85), (34, 86), (34,
    87), (34, 88), (34, 89), (34, 90), (34, 91), (34, 92), (34, 93), (34, 94), (35, 35), (35,
    36), (35, 37), (35, 38), (35, 39), (35, 40), (35, 41), (35, 42), (35, 43), (35, 44), (35,
    45), (35, 46), (35, 47), (35, 48), (35, 49), (35, 50), (35, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := #[(35, 52), (35, 53), (35, 54), (35, 55), (35, 56), (35, 57), (35, 58), (35,
    59), (35, 60), (35, 61), (35, 62), (35, 63), (35, 64), (35, 65), (35, 66), (35, 67), (35,
    68), (35, 69), (35, 70), (35, 71), (35, 72), (35, 73), (35, 74), (35, 75), (35, 76), (35,
    77), (35, 78), (35, 79), (35, 80), (35, 81), (35, 82), (35, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := #[(35, 84), (35, 85), (35, 86), (35, 87), (35, 88), (35, 89), (35, 90), (35,
    91), (35, 92), (35, 93), (35, 94), (36, 36), (36, 37), (36, 38), (36, 39), (36, 40), (36,
    41), (36, 42), (36, 43), (36, 44), (36, 45), (36, 46), (36, 47), (36, 48), (36, 49), (36,
    50), (36, 51), (36, 52), (36, 53), (36, 54), (36, 55), (36, 56)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := #[(36, 57), (36, 58), (36, 59), (36, 60), (36, 61), (36, 62), (36, 63), (36,
    64), (36, 65), (36, 66), (36, 67), (36, 68), (36, 69), (36, 70), (36, 71), (36, 72), (36,
    73), (36, 74), (36, 75), (36, 76), (36, 77), (36, 78), (36, 79), (36, 80), (36, 81), (36,
    82), (36, 83), (36, 84), (36, 85), (36, 86), (36, 87), (36, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := #[(36, 89), (36, 90), (36, 91), (36, 92), (36, 93), (36, 94), (37, 37), (37,
    38), (37, 39), (37, 40), (37, 41), (37, 42), (37, 43), (37, 44), (37, 45), (37, 46), (37,
    47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37, 53), (37, 54), (37, 55), (37,
    56), (37, 57), (37, 58), (37, 59), (37, 60), (37, 61), (37, 62)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := #[(37, 63), (37, 64), (37, 65), (37, 66), (37, 67), (37, 68), (37, 69), (37,
    70), (37, 71), (37, 72), (37, 73), (37, 74), (37, 75), (37, 76), (37, 77), (37, 78), (37,
    79), (37, 80), (37, 81), (37, 82), (37, 83), (37, 84), (37, 85), (37, 86), (37, 87), (37,
    88), (37, 89), (37, 90), (37, 91), (37, 92), (37, 93), (37, 94)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := #[(38, 38), (38, 39), (38, 40), (38, 41), (38, 42), (38, 43), (38, 44), (38,
    45), (38, 46), (38, 47), (38, 48), (38, 49), (38, 50), (38, 51), (38, 52), (38, 53), (38,
    54), (38, 55), (38, 56), (38, 57), (38, 58), (38, 59), (38, 60), (38, 61), (38, 62), (38,
    63), (38, 64), (38, 65), (38, 66), (38, 67), (38, 68), (38, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := #[(38, 70), (38, 71), (38, 72), (38, 73), (38, 74), (38, 75), (38, 76), (38,
    77), (38, 78), (38, 79), (38, 80), (38, 81), (38, 82), (38, 83), (38, 84), (38, 85), (38,
    86), (38, 87), (38, 88), (38, 89), (38, 90), (38, 91), (38, 92), (38, 93), (38, 94), (39,
    39), (39, 40), (39, 41), (39, 42), (39, 43), (39, 44), (39, 45)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := #[(39, 46), (39, 47), (39, 48), (39, 49), (39, 50), (39, 51), (39, 52), (39,
    53), (39, 54), (39, 55), (39, 56), (39, 57), (39, 58), (39, 59), (39, 60), (39, 61), (39,
    62), (39, 63), (39, 64), (39, 65), (39, 66), (39, 67), (39, 68), (39, 69), (39, 70), (39,
    71), (39, 72), (39, 73), (39, 74), (39, 75), (39, 76), (39, 77)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := #[(39, 78), (39, 79), (39, 80), (39, 81), (39, 82), (39, 83), (39, 84), (39,
    85), (39, 86), (39, 87), (39, 88), (39, 89), (39, 90), (39, 91), (39, 92), (39, 93), (39,
    94), (40, 40), (40, 41), (40, 42), (40, 43), (40, 44), (40, 45), (40, 46), (40, 47), (40,
    48), (40, 49), (40, 50), (40, 51), (40, 52), (40, 53), (40, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := #[(40, 55), (40, 56), (40, 57), (40, 58), (40, 59), (40, 60), (40, 61), (40,
    62), (40, 63), (40, 64), (40, 65), (40, 66), (40, 67), (40, 68), (40, 69), (40, 70), (40,
    71), (40, 72), (40, 73), (40, 74), (40, 75), (40, 76), (40, 77), (40, 78), (40, 79), (40,
    80), (40, 81), (40, 82), (40, 83), (40, 84), (40, 85), (40, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := #[(40, 87), (40, 88), (40, 89), (40, 90), (40, 91), (40, 92), (40, 93), (40,
    94), (41, 41), (41, 42), (41, 43), (41, 44), (41, 45), (41, 46), (41, 47), (41, 48), (41,
    49), (41, 50), (41, 51), (41, 52), (41, 53), (41, 54), (41, 55), (41, 56), (41, 57), (41,
    58), (41, 59), (41, 60), (41, 61), (41, 62), (41, 63), (41, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := #[(41, 65), (41, 66), (41, 67), (41, 68), (41, 69), (41, 70), (41, 71), (41,
    72), (41, 73), (41, 74), (41, 75), (41, 76), (41, 77), (41, 78), (41, 79), (41, 80), (41,
    81), (41, 82), (41, 83), (41, 84), (41, 85), (41, 86), (41, 87), (41, 88), (41, 89), (41,
    90), (41, 91), (41, 92), (41, 93), (41, 94), (42, 42), (42, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := #[(42, 44), (42, 45), (42, 46), (42, 47), (42, 48), (42, 49), (42, 50), (42,
    51), (42, 52), (42, 53), (42, 54), (42, 55), (42, 56), (42, 57), (42, 58), (42, 59), (42,
    60), (42, 61), (42, 62), (42, 63), (42, 64), (42, 65), (42, 66), (42, 67), (42, 68), (42,
    69), (42, 70), (42, 71), (42, 72), (42, 73), (42, 74), (42, 75)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := #[(42, 76), (42, 77), (42, 78), (42, 79), (42, 80), (42, 81), (42, 82), (42,
    83), (42, 84), (42, 85), (42, 86), (42, 87), (42, 88), (42, 89), (42, 90), (42, 91), (42,
    92), (42, 93), (42, 94), (43, 43), (43, 44), (43, 45), (43, 46), (43, 47), (43, 48), (43,
    49), (43, 50), (43, 51), (43, 52), (43, 53), (43, 54), (43, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := #[(43, 56), (43, 57), (43, 58), (43, 59), (43, 60), (43, 61), (43, 62), (43,
    63), (43, 64), (43, 65), (43, 66), (43, 67), (43, 68), (43, 69), (43, 70), (43, 71), (43,
    72), (43, 73), (43, 74), (43, 75), (43, 76), (43, 77), (43, 78), (43, 79), (43, 80), (43,
    81), (43, 82), (43, 83), (43, 84), (43, 85), (43, 86), (43, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := #[(43, 88), (43, 89), (43, 90), (43, 91), (43, 92), (43, 93), (43, 94), (44,
    44), (44, 45), (44, 46), (44, 47), (44, 48), (44, 49), (44, 50), (44, 51), (44, 52), (44,
    53), (44, 54), (44, 55), (44, 56), (44, 57), (44, 58), (44, 59), (44, 60), (44, 61), (44,
    62), (44, 63), (44, 64), (44, 65), (44, 66), (44, 67), (44, 68)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := #[(44, 69), (44, 70), (44, 71), (44, 72), (44, 73), (44, 74), (44, 75), (44,
    76), (44, 77), (44, 78), (44, 79), (44, 80), (44, 81), (44, 82), (44, 83), (44, 84), (44,
    85), (44, 86), (44, 87), (44, 88), (44, 89), (44, 90), (44, 91), (44, 92), (44, 93), (44,
    94), (45, 45), (45, 46), (45, 47), (45, 48), (45, 49), (45, 50)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2336 of the chunked certificate array. -/
def page2336 : RepresentativePage block root flagsPresent where
  representatives := Representatives2336.representativesPart
  coordinates := #[(45, 51), (45, 52), (45, 53), (45, 54), (45, 55), (45, 56), (45, 57), (45,
    58), (45, 59), (45, 60), (45, 61), (45, 62), (45, 63), (45, 64), (45, 65), (45, 66), (45,
    67), (45, 68), (45, 69), (45, 70), (45, 71), (45, 72), (45, 73), (45, 74), (45, 75), (45,
    76), (45, 77), (45, 78), (45, 79), (45, 80), (45, 81), (45, 82)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2368 of the chunked certificate array. -/
def page2368 : RepresentativePage block root flagsPresent where
  representatives := Representatives2368.representativesPart
  coordinates := #[(45, 83), (45, 84), (45, 85), (45, 86), (45, 87), (45, 88), (45, 89), (45,
    90), (45, 91), (45, 92), (45, 93), (45, 94), (46, 46), (46, 47), (46, 48), (46, 49), (46,
    50), (46, 51), (46, 52), (46, 53), (46, 54), (46, 55), (46, 56), (46, 57), (46, 58), (46,
    59), (46, 60), (46, 61), (46, 62), (46, 63), (46, 64), (46, 65)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2400 of the chunked certificate array. -/
def page2400 : RepresentativePage block root flagsPresent where
  representatives := Representatives2400.representativesPart
  coordinates := #[(46, 66), (46, 67), (46, 68), (46, 69), (46, 70), (46, 71), (46, 72), (46,
    73), (46, 74), (46, 75), (46, 76), (46, 77), (46, 78), (46, 79), (46, 80), (46, 81), (46,
    82), (46, 83), (46, 84), (46, 85), (46, 86), (46, 87), (46, 88), (46, 89), (46, 90), (46,
    91), (46, 92), (46, 93), (46, 94), (47, 47), (47, 48), (47, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2432 of the chunked certificate array. -/
def page2432 : RepresentativePage block root flagsPresent where
  representatives := Representatives2432.representativesPart
  coordinates := #[(47, 50), (47, 51), (47, 52), (47, 53), (47, 54), (47, 55), (47, 56), (47,
    57), (47, 58), (47, 59), (47, 60), (47, 61), (47, 62), (47, 63), (47, 64), (47, 65), (47,
    66), (47, 67), (47, 68), (47, 69), (47, 70), (47, 71), (47, 72), (47, 73), (47, 74), (47,
    75), (47, 76), (47, 77), (47, 78), (47, 79), (47, 80), (47, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2464 of the chunked certificate array. -/
def page2464 : RepresentativePage block root flagsPresent where
  representatives := Representatives2464.representativesPart
  coordinates := #[(47, 82), (47, 83), (47, 84), (47, 85), (47, 86), (47, 87), (47, 88), (47,
    89), (47, 90), (47, 91), (47, 92), (47, 93), (47, 94), (50, 52), (50, 53), (51, 52), (51,
    53), (56, 57), (61, 62), (66, 67), (71, 71), (71, 72), (71, 74), (71, 76), (71, 77), (71,
    79), (71, 80), (71, 82), (71, 83), (71, 85), (71, 86), (71, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2496 of the chunked certificate array. -/
def page2496 : RepresentativePage block root flagsPresent where
  representatives := Representatives2496.representativesPart
  coordinates := #[(71, 89), (71, 91), (71, 92), (71, 93), (72, 72), (72, 73), (72, 74), (72,
    75), (72, 76), (72, 77), (72, 78), (72, 79), (72, 80), (72, 81), (72, 82), (72, 83), (72,
    84), (72, 85), (72, 86), (72, 87), (72, 88), (72, 89), (72, 90), (72, 91), (72, 92), (72,
    93), (72, 94), (74, 74), (74, 75), (74, 76), (74, 77), (74, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2528 of the chunked certificate array. -/
def page2528 : RepresentativePage block root flagsPresent where
  representatives := Representatives2528.representativesPart
  coordinates := #[(74, 79), (74, 80), (74, 81), (74, 82), (74, 83), (74, 84), (74, 85), (74,
    86), (74, 87), (74, 88), (74, 89), (74, 90), (74, 91), (74, 92), (74, 93), (74, 94), (76,
    76), (76, 77), (76, 79), (76, 80), (76, 82), (76, 83), (76, 85), (76, 86), (76, 88), (76,
    89), (76, 91), (76, 92), (76, 93), (77, 77), (77, 78), (77, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2560 of the chunked certificate array. -/
def page2560 : RepresentativePage block root flagsPresent where
  representatives := Representatives2560.representativesPart
  coordinates := #[(77, 80), (77, 81), (77, 82), (77, 83), (77, 84), (77, 85), (77, 86), (77,
    87), (77, 88), (77, 89), (77, 90), (77, 91), (77, 92), (77, 93), (77, 94), (79, 79), (79,
    80), (79, 82), (79, 83), (79, 85), (79, 86), (79, 88), (79, 89), (79, 91), (79, 92), (79,
    93), (80, 80), (80, 81), (80, 82), (80, 83), (80, 84), (80, 85)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2592 of the chunked certificate array. -/
def page2592 : RepresentativePage block root flagsPresent where
  representatives := Representatives2592.representativesPart
  coordinates := #[(80, 86), (80, 87), (80, 88), (80, 89), (80, 90), (80, 91), (80, 92), (80,
    93), (80, 94), (82, 82), (82, 83), (82, 85), (82, 86), (82, 88), (82, 89), (82, 91), (82,
    92), (82, 93), (83, 83), (83, 84), (83, 85), (83, 86), (83, 87), (83, 88), (83, 89), (83,
    90), (83, 91), (83, 92), (83, 93), (83, 94), (85, 85), (85, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2624 of the chunked certificate array. -/
def page2624 : RepresentativePage block root flagsPresent where
  representatives := Representatives2624.representativesPart
  coordinates := #[(85, 88), (85, 89), (85, 91), (85, 92), (85, 93), (86, 86), (86, 87), (86,
    88), (86, 89), (86, 90), (86, 91), (86, 92), (86, 93), (86, 94), (88, 88), (88, 89), (88,
    91), (88, 92), (88, 93), (89, 89), (89, 90), (89, 91), (89, 92), (89, 93), (89, 94), (91,
    91), (91, 92), (91, 93), (92, 92), (92, 93), (93, 93), (93, 94)]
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
    page1440, page1472, page1504, page1536, page1568, page1600, page1632, page1664, page1696,
    page1728, page1760, page1792, page1824, page1856, page1888, page1920, page1952, page1984,
    page2016, page2048, page2080, page2112, page2144, page2176, page2208, page2240, page2272,
    page2304, page2336, page2368, page2400, page2432, page2464, page2496, page2528, page2560,
    page2592, page2624]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 1 → ℕ := ![
    (certificateNumeral% "112114621071961597972860180265058853657217516108757750327934679921661\
    4557384163338771262337373184726757558805299284457501802312080034874244550051001928212099\
    20180335478683821208778789639920385242710272")]

theorem packedImages_eq : ∀ (g : Fin 1) (i : Fin 95),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

/- EN.Certificate.ReplayFlagActions.Block312.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 1) := singleRoutes% "0:;1:;1:0;2:;3:;4:;5:;4:0;5:0;6:;7:;8:;9:;\
    10:;9:0;10:0;11:;12:;13:;13:0;14:;15:;16:;17:;17:0;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:\
    \x3b28:;29:;30:;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;18:0;19:0;22:0;23:0;20:0;21:0;24:0\
    \x3b25:0;27:0;26:0;28:0;29:0;30:0;32:0;31:0;33:0;34:0;35:0;37:0;36:0;38:0;39:0;40:0;41:;42\
    :;42:0;43:;43:0;44:;45:;45:0;46:;47:;47:0;48:;49:;49:0;50:;51:;51:0;52:;53:;53:0;54:;55:;5\
    6:;56:0"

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
def RouteRow001 : Array (Route 1) := singleRoutes% "57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68\
    :;69:;70:;71:;72:;73:;74:;75:;76:;77:;78:;79:;80:;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;\
    92:;93:;94:;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:;105:;106:;107:;108:;109:;110:;111:;11\
    2:;113:;114:;115:;116:;117:;118:;119:;120:;121:;122:;123:;124:;125:;126:;127:;128:;129:;130:;1\
    31:;132:;133:;134:;135:;136:;137:;138:;139:;140:;141:;142:;143:;144:;145:;146:;147:;148:;149:;\
    150:"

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
def RouteRow002 : Array (Route 1) := singleRoutes% "57:0;59:0;60:0;63:0;64:0;61:0;62:0;65:0;66\
    :0;67:0;70:0;71:0;68:0;69:0;72:0;73:0;75:0;74:0;76:0;77:0;78:0;80:0;79:0;104:0;105:0;108:0\
    \x3b109:0;106:0;107:0;110:0;111:0;113:0;112:0;114:0;115:0;116:0;118:0;117:0;119:0;120:0;12\
    1:0;123:0;122:0;124:0;125:0;126:0;81:0;82:0;85:0;86:0;83:0;84:0;87:0;88:0;90:0;89:0;91:0;9\
    2:0;93:0;95:0;94:0;96:0;97:0;98:0;100:0;99:0;101:0;102:0;103:0;127:0;129:0;128:0;131:0;130\
    :0;132:0;134:0;133:0;135:0;137:0;136:0;138:0;140:0;139:0;141:0;143:0;142:0;144:0;146:0;145\
    :0;147:0;148:0;150:0;149:0"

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
def RouteRow003 : Array (Route 1) := singleRoutes% "151:;152:;153:;154:;153:0;154:0;155:;156:;\
    157:;158:;159:;158:0;159:0;160:;161:;162:;162:0;163:;164:;165:;166:;166:0;167:;168:;169:;1\
    70:;171:;172:;173:;174:;175:;176:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;1\
    88:;189:;167:0;168:0;171:0;172:0;169:0;170:0;173:0;174:0;176:0;175:0;177:0;178:0;179:0;181\
    :0;180:0;182:0;183:0;184:0;186:0;185:0;187:0;188:0;189:0;190:;191:;191:0;192:;192:0;193:;1\
    94:;194:0;195:;196:;196:0;197:;198:;198:0;199:;200:;200:0;201:;202:;202:0;203:;204:;205:;2\
    05:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 1) := singleRoutes% "206:;207:;208:;207:0;208:0;209:;210:;211:;\
    212:;213:;212:0;213:0;214:;215:;216:;216:0;217:;218:;219:;220:;220:0;221:;222:;223:;224:;2\
    25:;226:;227:;228:;229:;230:;231:;232:;233:;234:;235:;236:;237:;238:;239:;240:;241:;242:;2\
    43:;221:0;222:0;225:0;226:0;223:0;224:0;227:0;228:0;230:0;229:0;231:0;232:0;233:0;235:0;23\
    4:0;236:0;237:0;238:0;240:0;239:0;241:0;242:0;243:0;244:;245:;245:0;246:;246:0;247:;248:;2\
    48:0;249:;250:;250:0;251:;252:;252:0;253:;254:;254:0;255:;256:;256:0;257:;258:;259:;259:0"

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
def RouteRow005 : Array (Route 1) := singleRoutes% "260:;261:;262:;263:;264:;265:;266:;267:;26\
    8:;269:;270:;271:;272:;273:;274:;275:;276:;277:;278:;279:;280:;281:;282:;283:;284:;285:;28\
    6:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301:;302:;303:;30\
    4:;305:;306:;307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;318:;319:;320:;321:;32\
    2:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;336:;337:;338:;339:;34\
    0:;341:;342:;343:;344:;345:;346:;347:;348:;349:"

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
def RouteRow006 : Array (Route 1) := singleRoutes% "350:;351:;352:;353:;354:;355:;356:;357:;35\
    8:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;370:;371:;372:;373:;374:;375:;37\
    6:;377:;378:;379:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;39\
    4:;395:;396:;397:;398:;399:;400:;401:;402:;403:;404:;405:;406:;407:;408:;409:;410:;411:;41\
    2:;413:;414:;415:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;43\
    0:;431:;432:;433:;434:;435:;436:;437:;438:"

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
def RouteRow007 : Array (Route 1) := singleRoutes% "260:0;261:0;264:0;265:0;266:0;269:0;270:0;267:\
    0;268:0;271:0;272:0;274:0;273:0;275:0;276:0;277:0;279:0;278:0;303:0;304:0;307:0;308:0;305:0;30\
    6:0;309:0;310:0;312:0;311:0;313:0;314:0;315:0;317:0;316:0;318:0;319:0;320:0;322:0;321:0;323:0;\
    324:0;325:0;280:0;281:0;284:0;285:0;282:0;283:0;286:0;287:0;289:0;288:0;290:0;291:0;292:0;294:\
    0;293:0;295:0;296:0;297:0;299:0;298:0;300:0;301:0;302:0;326:0;328:0;327:0;330:0;329:0;331:0;33\
    3:0;332:0;334:0;336:0;335:0;337:0;339:0;338:0;340:0;342:0;341:0;343:0;345:0;344:0;346:0;347:0;\
    349:0;348:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 1) := singleRoutes% "350:0;353:0;354:0;355:0;358:0;359:0;356:0;357:\
    0;360:0;361:0;363:0;362:0;364:0;365:0;366:0;368:0;367:0;392:0;393:0;396:0;397:0;394:0;395:0;39\
    8:0;399:0;401:0;400:0;402:0;403:0;404:0;406:0;405:0;407:0;408:0;409:0;411:0;410:0;412:0;413:0;\
    414:0;369:0;370:0;373:0;374:0;371:0;372:0;375:0;376:0;378:0;377:0;379:0;380:0;381:0;383:0;382:\
    0;384:0;385:0;386:0;388:0;387:0;389:0;390:0;391:0;415:0;417:0;416:0;419:0;418:0;420:0;422:0;42\
    1:0;423:0;425:0;424:0;426:0;428:0;427:0;429:0;431:0;430:0;432:0;434:0;433:0;435:0;436:0;438:0;\
    437:0"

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
def RouteRow009 : Array (Route 1) := singleRoutes% "439:;440:;441:;442:;443:;442:0;443:0;444:;\
    445:;446:;446:0;447:;448:;449:;450:;450:0;451:;452:;453:;454:;455:;456:;457:;458:;459:;460\
    :;461:;462:;463:;464:;465:;466:;467:;468:;469:;470:;471:;472:;473:;451:0;452:0;455:0;456:0\
    \x3b453:0;454:0;457:0;458:0;460:0;459:0;461:0;462:0;463:0;465:0;464:0;466:0;467:0;468:0;47\
    0:0;469:0;471:0;472:0;473:0;474:;475:;475:0;476:;476:0;477:;478:;478:0;479:;480:;480:0;481\
    :;482:;482:0;483:;484:;484:0;485:;486:;486:0;487:;488:;489:;489:0"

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
def RouteRow010 : Array (Route 1) := singleRoutes% "490:;491:;492:;493:;492:0;493:0;494:;495:;\
    496:;496:0;497:;498:;499:;500:;500:0;501:;502:;503:;504:;505:;506:;507:;508:;509:;510:;511\
    :;512:;513:;514:;515:;516:;517:;518:;519:;520:;521:;522:;523:;501:0;502:0;505:0;506:0;503:\
    0;504:0;507:0;508:0;510:0;509:0;511:0;512:0;513:0;515:0;514:0;516:0;517:0;518:0;520:0;519:\
    0;521:0;522:0;523:0;524:;525:;525:0;526:;526:0;527:;528:;528:0;529:;530:;530:0;531:;532:;5\
    32:0;533:;534:;534:0;535:;536:;536:0;537:;538:;539:;539:0"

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
def RouteRow011 : Array (Route 1) := singleRoutes% "540:;541:;542:;541:0;542:0;543:;544:;545:;\
    545:0;546:;547:;548:;549:;549:0;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560:;561\
    :;562:;563:;564:;565:;566:;567:;568:;569:;570:;571:;572:;550:0;551:0;554:0;555:0;552:0;553\
    :0;556:0;557:0;559:0;558:0;560:0;561:0;562:0;564:0;563:0;565:0;566:0;567:0;569:0;568:0;570\
    :0;571:0;572:0;573:;574:;574:0;575:;575:0;576:;577:;577:0;578:;579:;579:0;580:;581:;581:0;\
    582:;583:;583:0;584:;585:;585:0;586:;587:;588:;588:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 1) := singleRoutes% "589:;590:;591:;592:;593:;594:;595:;596:;59\
    7:;598:;599:;600:;601:;602:;603:;604:;605:;606:;607:;608:;609:;610:;611:;612:;613:;614:;61\
    5:;616:;617:;618:;619:;620:;621:;622:;623:;624:;625:;626:;627:;628:;629:;630:;631:;632:;63\
    3:;634:;635:;636:;637:;638:;639:;640:;641:;642:;643:;644:;645:;646:;647:;648:;649:;650:;65\
    1:;652:;653:;654:;655:;656:;657:;658:;659:;660:;661:;662:;663:;664:;665:;666:;667:;668:;66\
    9:;670:;671:"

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
def RouteRow013 : Array (Route 1) := singleRoutes% "672:;673:;674:;675:;676:;677:;678:;679:;68\
    0:;681:;682:;683:;684:;685:;686:;687:;688:;689:;690:;691:;692:;693:;694:;695:;696:;697:;69\
    8:;699:;700:;701:;702:;703:;704:;705:;706:;707:;708:;709:;710:;711:;712:;713:;714:;715:;71\
    6:;717:;718:;719:;720:;721:;722:;723:;724:;725:;726:;727:;728:;729:;730:;731:;732:;733:;73\
    4:;735:;736:;737:;738:;739:;740:;741:;742:;743:;744:;745:;746:;747:;748:;749:;750:;751:;75\
    2:;753:"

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
def RouteRow014 : Array (Route 1) := singleRoutes% "589:0;590:0;593:0;594:0;596:0;595:0;597:0;598:\
    0;599:0;601:0;600:0;625:0;626:0;629:0;630:0;627:0;628:0;631:0;632:0;634:0;633:0;635:0;636:0;63\
    7:0;639:0;638:0;640:0;641:0;642:0;644:0;643:0;645:0;646:0;647:0;602:0;603:0;606:0;607:0;604:0;\
    605:0;608:0;609:0;611:0;610:0;612:0;613:0;614:0;616:0;615:0;617:0;618:0;619:0;621:0;620:0;622:\
    0;623:0;624:0;648:0;650:0;649:0;652:0;651:0;653:0;655:0;654:0;656:0;658:0;657:0;659:0;661:0;66\
    0:0;662:0;664:0;663:0;665:0;667:0;666:0;668:0;669:0;671:0;670:0"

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
def RouteRow015 : Array (Route 1) := singleRoutes% "672:0;675:0;676:0;678:0;677:0;679:0;680:0;681:\
    0;683:0;682:0;707:0;708:0;711:0;712:0;709:0;710:0;713:0;714:0;716:0;715:0;717:0;718:0;719:0;72\
    1:0;720:0;722:0;723:0;724:0;726:0;725:0;727:0;728:0;729:0;684:0;685:0;688:0;689:0;686:0;687:0;\
    690:0;691:0;693:0;692:0;694:0;695:0;696:0;698:0;697:0;699:0;700:0;701:0;703:0;702:0;704:0;705:\
    0;706:0;730:0;732:0;731:0;734:0;733:0;735:0;737:0;736:0;738:0;740:0;739:0;741:0;743:0;742:0;74\
    4:0;746:0;745:0;747:0;749:0;748:0;750:0;751:0;753:0;752:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 1) := singleRoutes% "754:;755:;756:;756:0;757:;758:;759:;760:;7\
    60:0;761:;762:;763:;764:;765:;766:;767:;768:;769:;770:;771:;772:;773:;774:;775:;776:;777:;\
    778:;779:;780:;781:;782:;783:;761:0;762:0;765:0;766:0;763:0;764:0;767:0;768:0;770:0;769:0;\
    771:0;772:0;773:0;775:0;774:0;776:0;777:0;778:0;780:0;779:0;781:0;782:0;783:0;784:;785:;78\
    5:0;786:;786:0;787:;788:;788:0;789:;790:;790:0;791:;792:;792:0;793:;794:;794:0;795:;796:;7\
    96:0;797:;798:;799:;799:0"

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
def RouteRow017 : Array (Route 1) := singleRoutes% "800:;801:;801:0;802:;803:;804:;805:;805:0;\
    806:;807:;808:;809:;810:;811:;812:;813:;814:;815:;816:;817:;818:;819:;820:;821:;822:;823:;\
    824:;825:;826:;827:;828:;806:0;807:0;810:0;811:0;808:0;809:0;812:0;813:0;815:0;814:0;816:0\
    \x3b817:0;818:0;820:0;819:0;821:0;822:0;823:0;825:0;824:0;826:0;827:0;828:0;829:;830:;830:\
    0;831:;831:0;832:;833:;833:0;834:;835:;835:0;836:;837:;837:0;838:;839:;839:0;840:;841:;841\
    :0;842:;843:;844:;844:0"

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
def RouteRow018 : Array (Route 1) := singleRoutes% "845:;846:;847:;848:;849:;850:;851:;852:;85\
    3:;854:;855:;856:;857:;858:;859:;860:;861:;862:;863:;864:;865:;866:;867:;868:;869:;870:;87\
    1:;872:;873:;874:;875:;876:;877:;878:;879:;880:;881:;882:;883:;884:;885:;886:;887:;888:;88\
    9:;890:;891:;892:;893:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;904:;905:;906:;90\
    7:;908:;909:;910:;911:;912:;913:;914:;915:;916:;917:;918:;919:;920:;921:"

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
def RouteRow019 : Array (Route 1) := singleRoutes% "845:0;847:0;848:0;849:0;851:0;850:0;875:0;876:\
    0;879:0;880:0;877:0;878:0;881:0;882:0;884:0;883:0;885:0;886:0;887:0;889:0;888:0;890:0;891:0;89\
    2:0;894:0;893:0;895:0;896:0;897:0;852:0;853:0;856:0;857:0;854:0;855:0;858:0;859:0;861:0;860:0;\
    862:0;863:0;864:0;866:0;865:0;867:0;868:0;869:0;871:0;870:0;872:0;873:0;874:0;898:0;900:0;899:\
    0;902:0;901:0;903:0;905:0;904:0;906:0;908:0;907:0;909:0;911:0;910:0;912:0;914:0;913:0;915:0;91\
    7:0;916:0;918:0;919:0;921:0;920:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 1) := singleRoutes% "922:;923:;924:;925:;925:0;926:;927:;928:;9\
    29:;930:;931:;932:;933:;934:;935:;936:;937:;938:;939:;940:;941:;942:;943:;944:;945:;946:;9\
    47:;948:;926:0;927:0;930:0;931:0;928:0;929:0;932:0;933:0;935:0;934:0;936:0;937:0;938:0;940\
    :0;939:0;941:0;942:0;943:0;945:0;944:0;946:0;947:0;948:0;949:;950:;950:0;951:;951:0;952:;9\
    53:;953:0;954:;955:;955:0;956:;957:;957:0;958:;959:;959:0;960:;961:;961:0;962:;963:;964:;9\
    64:0"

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
def RouteRow021 : Array (Route 1) := singleRoutes% "965:;966:;967:;967:0;968:;969:;970:;971:;972:;\
    973:;974:;975:;976:;977:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;968:\
    0;969:0;972:0;973:0;970:0;971:0;974:0;975:0;977:0;976:0;978:0;979:0;980:0;982:0;981:0;983:0;98\
    4:0;985:0;987:0;986:0;988:0;989:0;990:0;991:;992:;992:0;993:;993:0;994:;995:;995:0;996:;997:;9\
    97:0;998:;999:;999:0;1000:;1001:;1001:0;1002:;1003:;1003:0;1004:;1005:;1006:;1006:0"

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
def RouteRow022 : Array (Route 1) := singleRoutes% "1007:;1008:;1008:0;1009:;1010:;1011:;1012:;101\
    3:;1014:;1015:;1016:;1017:;1018:;1019:;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1\
    029:;1030:;1031:;1009:0;1010:0;1013:0;1014:0;1011:0;1012:0;1015:0;1016:0;1018:0;1017:0;1019:0;\
    1020:0;1021:0;1023:0;1022:0;1024:0;1025:0;1026:0;1028:0;1027:0;1029:0;1030:0;1031:0;1032:;1033\
    :;1033:0;1034:;1034:0;1035:;1036:;1036:0;1037:;1038:;1038:0;1039:;1040:;1040:0;1041:;1042:;104\
    2:0;1043:;1044:;1044:0;1045:;1046:;1047:;1047:0"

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
def RouteRow023 : Array (Route 1) := singleRoutes% "1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055\
    :;1056:;1057:;1058:;1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;10\
    71:;1072:;1073:;1074:;1075:;1076:;1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;\
    1087:;1088:;1089:;1090:;1091:;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102\
    :;1103:;1104:;1105:;1106:;1107:;1108:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;1117:;11\
    18:;1119:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 1) := singleRoutes% "1048:0;1073:0;1074:0;1077:0;1078:0;1075:0;\
    1076:0;1079:0;1080:0;1082:0;1081:0;1083:0;1084:0;1085:0;1087:0;1086:0;1088:0;1089:0;1090:0\
    \x3b1092:0;1091:0;1093:0;1094:0;1095:0;1050:0;1051:0;1054:0;1055:0;1052:0;1053:0;1056:0;10\
    57:0;1059:0;1058:0;1060:0;1061:0;1062:0;1064:0;1063:0;1065:0;1066:0;1067:0;1069:0;1068:0;1\
    070:0;1071:0;1072:0;1096:0;1098:0;1097:0;1100:0;1099:0;1101:0;1103:0;1102:0;1104:0;1106:0;\
    1105:0;1107:0;1109:0;1108:0;1110:0;1112:0;1111:0;1113:0;1115:0;1114:0;1116:0;1117:0;1119:0\
    \x3b1118:0"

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
def RouteRow025 : Array (Route 1) := singleRoutes% "1120:;1121:;1122:;1123:;1124:;1125:;1126:;1127\
    :;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;1136:;1137:;1138:;1139:;1140:;1141:;1142:;11\
    43:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;1153:;1154:;1155:;1156:;1157:;1158:;\
    1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;1172:;1173:;1174\
    :;1175:;1176:;1177:;1178:;1179:;1180:;1181:;1182:;1183:;1184:;1185:;1186:;1187:;1188:;1189:"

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
def RouteRow026 : Array (Route 1) := singleRoutes% "1190:;1191:;1192:;1193:;1194:;1195:;1196:;1197\
    :;1198:;1199:;1200:;1201:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;12\
    13:;1214:;1215:;1216:;1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;1228:;\
    1229:;1230:;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;1241:;1242:;1243:;1244\
    :;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;1255:;1256:;1257:;1258:"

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
def RouteRow027 : Array (Route 1) := singleRoutes% "1259:;1260:;1261:;1262:;1263:;1264:;1265:;1266\
    :;1267:;1268:;1269:;1270:;1271:;1272:;1273:;1274:;1275:;1276:;1277:;1278:;1279:;1280:;1281:;12\
    82:;1283:;1284:;1285:;1286:;1287:;1288:;1289:;1290:;1291:;1292:;1293:;1294:;1295:;1296:;1297:;\
    1298:;1299:;1300:;1301:;1302:;1303:;1304:;1305:;1306:;1307:;1308:;1309:;1310:;1311:;1312:;1313\
    :;1314:;1315:;1316:;1317:;1318:;1319:;1320:;1321:;1322:;1323:;1324:;1325:;1326:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 1) := singleRoutes% "1327:;1328:;1329:;1330:;1331:;1332:;1333:;1334\
    :;1335:;1336:;1337:;1338:;1339:;1340:;1341:;1342:;1343:;1344:;1345:;1346:;1347:;1348:;1349:;13\
    50:;1351:;1352:;1353:;1354:;1355:;1356:;1357:;1358:;1359:;1360:;1361:;1362:;1363:;1364:;1365:;\
    1366:;1367:;1368:;1369:;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;1378:;1379:;1380:;1381\
    :;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1390:;1391:;1392:;1393:"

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
def RouteRow029 : Array (Route 1) := singleRoutes% "1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401\
    :;1402:;1403:;1404:;1405:;1406:;1407:;1408:;1409:;1410:;1411:;1412:;1413:;1414:;1415:;1416:;14\
    17:;1418:;1419:;1420:;1421:;1422:;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;\
    1433:;1434:;1435:;1436:;1437:;1438:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;1446:;1447:;1448\
    :;1449:;1450:;1451:;1452:;1453:;1454:;1455:;1456:;1457:;1458:;1459:"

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
def RouteRow030 : Array (Route 1) := singleRoutes% "1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467\
    :;1468:;1469:;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477:;1478:;1479:;1480:;1481:;1482:;14\
    83:;1484:;1485:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;\
    1499:;1500:;1501:;1502:;1503:;1504:;1505:;1506:;1507:;1508:;1509:;1510:;1511:;1512:;1513:;1514\
    :;1515:;1516:;1517:;1518:;1519:;1520:;1521:;1522:;1523:;1524:"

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
def RouteRow031 : Array (Route 1) := singleRoutes% "1525:;1526:;1527:;1528:;1529:;1530:;1531:;1532\
    :;1533:;1534:;1535:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;1547:;15\
    48:;1549:;1550:;1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;1563:;\
    1564:;1565:;1566:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1579\
    :;1580:;1581:;1582:;1583:;1584:;1585:;1586:;1587:;1588:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 1) := singleRoutes% "1589:;1590:;1591:;1592:;1593:;1594:;1595:;1596\
    :;1597:;1598:;1599:;1600:;1601:;1602:;1603:;1604:;1605:;1606:;1607:;1608:;1609:;1610:;1611:;16\
    12:;1613:;1614:;1615:;1616:;1617:;1618:;1619:;1620:;1621:;1622:;1623:;1624:;1625:;1626:;1627:;\
    1628:;1629:;1630:;1631:;1632:;1633:;1634:;1635:;1636:;1637:;1638:;1639:;1640:;1641:;1642:;1643\
    :;1644:;1645:;1646:;1647:;1648:;1649:;1650:;1651:"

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
def RouteRow033 : Array (Route 1) := singleRoutes% "1652:;1653:;1654:;1655:;1656:;1657:;1658:;1659\
    :;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674:;16\
    75:;1676:;1677:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;1686:;1687:;1688:;1689:;1690:;\
    1691:;1692:;1693:;1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:;1703:;1704:;1705:;1706\
    :;1707:;1708:;1709:;1710:;1711:;1712:;1713:"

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
def RouteRow034 : Array (Route 1) := singleRoutes% "1714:;1715:;1716:;1717:;1718:;1719:;1720:;1721\
    :;1722:;1723:;1724:;1725:;1726:;1727:;1728:;1729:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;17\
    37:;1738:;1739:;1740:;1741:;1742:;1743:;1744:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1752:;\
    1753:;1754:;1755:;1756:;1757:;1758:;1759:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;1767:;1768\
    :;1769:;1770:;1771:;1772:;1773:;1774:"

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
def RouteRow035 : Array (Route 1) := singleRoutes% "1775:;1776:;1777:;1778:;1779:;1780:;1781:;1782\
    :;1783:;1784:;1785:;1786:;1787:;1788:;1789:;1790:;1791:;1792:;1793:;1794:;1795:;1796:;1797:;17\
    98:;1799:;1800:;1801:;1802:;1803:;1804:;1805:;1806:;1807:;1808:;1809:;1810:;1811:;1812:;1813:;\
    1814:;1815:;1816:;1817:;1818:;1819:;1820:;1821:;1822:;1823:;1824:;1825:;1826:;1827:;1828:;1829\
    :;1830:;1831:;1832:;1833:;1834:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 1) := singleRoutes% "1835:;1836:;1837:;1838:;1839:;1840:;1841:;1842\
    :;1843:;1844:;1845:;1846:;1847:;1848:;1849:;1850:;1851:;1852:;1853:;1854:;1855:;1856:;1857:;18\
    58:;1859:;1860:;1861:;1862:;1863:;1864:;1865:;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;\
    1874:;1875:;1876:;1877:;1878:;1879:;1880:;1881:;1882:;1883:;1884:;1885:;1886:;1887:;1888:;1889\
    :;1890:;1891:;1892:;1893:"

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
def RouteRow037 : Array (Route 1) := singleRoutes% "1894:;1895:;1896:;1897:;1898:;1899:;1900:;1901\
    :;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;1913:;1914:;1915:;1916:;19\
    17:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;1929:;1930:;1931:;1932:;\
    1933:;1934:;1935:;1936:;1937:;1938:;1939:;1940:;1941:;1942:;1943:;1944:;1945:;1946:;1947:;1948\
    :;1949:;1950:;1951:"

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
def RouteRow038 : Array (Route 1) := singleRoutes% "1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959\
    :;1960:;1961:;1962:;1963:;1964:;1965:;1966:;1967:;1968:;1969:;1970:;1971:;1972:;1973:;1974:;19\
    75:;1976:;1977:;1978:;1979:;1980:;1981:;1982:;1983:;1984:;1985:;1986:;1987:;1988:;1989:;1990:;\
    1991:;1992:;1993:;1994:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;2005:;2006\
    :;2007:;2008:"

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
def RouteRow039 : Array (Route 1) := singleRoutes% "2009:;2010:;2011:;2012:;2013:;2014:;2015:;2016\
    :;2017:;2018:;2019:;2020:;2021:;2022:;2023:;2024:;2025:;2026:;2027:;2028:;2029:;2030:;2031:;20\
    32:;2033:;2034:;2035:;2036:;2037:;2038:;2039:;2040:;2041:;2042:;2043:;2044:;2045:;2046:;2047:;\
    2048:;2049:;2050:;2051:;2052:;2053:;2054:;2055:;2056:;2057:;2058:;2059:;2060:;2061:;2062:;2063\
    :;2064:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 1) := singleRoutes% "2065:;2066:;2067:;2068:;2069:;2070:;2071:;2072\
    :;2073:;2074:;2075:;2076:;2077:;2078:;2079:;2080:;2081:;2082:;2083:;2084:;2085:;2086:;2087:;20\
    88:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;2099:;2100:;2101:;2102:;2103:;\
    2104:;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;2114:;2115:;2116:;2117:;2118:;2119\
    :"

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
def RouteRow041 : Array (Route 1) := singleRoutes% "2120:;2121:;2122:;2123:;2124:;2125:;2126:;2127\
    :;2128:;2129:;2130:;2131:;2132:;2133:;2134:;2135:;2136:;2137:;2138:;2139:;2140:;2141:;2142:;21\
    43:;2144:;2145:;2146:;2147:;2148:;2149:;2150:;2151:;2152:;2153:;2154:;2155:;2156:;2157:;2158:;\
    2159:;2160:;2161:;2162:;2163:;2164:;2165:;2166:;2167:;2168:;2169:;2170:;2171:;2172:;2173:"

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
def RouteRow042 : Array (Route 1) := singleRoutes% "2174:;2175:;2176:;2177:;2178:;2179:;2180:;2181\
    :;2182:;2183:;2184:;2185:;2186:;2187:;2188:;2189:;2190:;2191:;2192:;2193:;2194:;2195:;2196:;21\
    97:;2198:;2199:;2200:;2201:;2202:;2203:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;2211:;2212:;\
    2213:;2214:;2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222:;2223:;2224:;2225:;2226:"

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
def RouteRow043 : Array (Route 1) := singleRoutes% "2227:;2228:;2229:;2230:;2231:;2232:;2233:;2234\
    :;2235:;2236:;2237:;2238:;2239:;2240:;2241:;2242:;2243:;2244:;2245:;2246:;2247:;2248:;2249:;22\
    50:;2251:;2252:;2253:;2254:;2255:;2256:;2257:;2258:;2259:;2260:;2261:;2262:;2263:;2264:;2265:;\
    2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2277:;2278:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 1) := singleRoutes% "2279:;2280:;2281:;2282:;2283:;2284:;2285:;2286\
    :;2287:;2288:;2289:;2290:;2291:;2292:;2293:;2294:;2295:;2296:;2297:;2298:;2299:;2300:;2301:;23\
    02:;2303:;2304:;2305:;2306:;2307:;2308:;2309:;2310:;2311:;2312:;2313:;2314:;2315:;2316:;2317:;\
    2318:;2319:;2320:;2321:;2322:;2323:;2324:;2325:;2326:;2327:;2328:;2329:"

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
def RouteRow045 : Array (Route 1) := singleRoutes% "2330:;2331:;2332:;2333:;2334:;2335:;2336:;2337\
    :;2338:;2339:;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2347:;2348:;2349:;2350:;2351:;2352:;23\
    53:;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;2362:;2363:;2364:;2365:;2366:;2367:;2368:;\
    2369:;2370:;2371:;2372:;2373:;2374:;2375:;2376:;2377:;2378:;2379:"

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
def RouteRow046 : Array (Route 1) := singleRoutes% "2380:;2381:;2382:;2383:;2384:;2385:;2386:;2387\
    :;2388:;2389:;2390:;2391:;2392:;2393:;2394:;2395:;2396:;2397:;2398:;2399:;2400:;2401:;2402:;24\
    03:;2404:;2405:;2406:;2407:;2408:;2409:;2410:;2411:;2412:;2413:;2414:;2415:;2416:;2417:;2418:;\
    2419:;2420:;2421:;2422:;2423:;2424:;2425:;2426:;2427:;2428:"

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
def RouteRow047 : Array (Route 1) := singleRoutes% "2429:;2430:;2431:;2432:;2433:;2434:;2435:;2436\
    :;2437:;2438:;2439:;2440:;2441:;2442:;2443:;2444:;2445:;2446:;2447:;2448:;2449:;2450:;2451:;24\
    52:;2453:;2454:;2455:;2456:;2457:;2458:;2459:;2460:;2461:;2462:;2463:;2464:;2465:;2466:;2467:;\
    2468:;2469:;2470:;2471:;2472:;2473:;2474:;2475:;2476:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 1) := singleRoutes% "1120:0;1121:0;1124:0;1125:0;1122:0;1123:0;1126\
    :0;1127:0;1129:0;1128:0;1130:0;1131:0;1132:0;1134:0;1133:0;1135:0;1136:0;1137:0;1139:0;1138:0;\
    1140:0;1141:0;1142:0;1166:0;1168:0;1167:0;1170:0;1169:0;1171:0;1173:0;1172:0;1174:0;1176:0;117\
    5:0;1177:0;1179:0;1178:0;1180:0;1182:0;1181:0;1183:0;1185:0;1184:0;1186:0;1187:0;1189:0;1188:0"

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
def RouteRow049 : Array (Route 1) := singleRoutes% "1190:0;1193:0;1194:0;1191:0;1192:0;1195:0;1196\
    :0;1198:0;1197:0;1199:0;1200:0;1201:0;1203:0;1202:0;1204:0;1205:0;1206:0;1208:0;1207:0;1209:0;\
    1210:0;1211:0;1235:0;1237:0;1236:0;1239:0;1238:0;1240:0;1242:0;1241:0;1243:0;1245:0;1244:0;124\
    6:0;1248:0;1247:0;1249:0;1251:0;1250:0;1252:0;1254:0;1253:0;1255:0;1256:0;1258:0;1257:0"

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
def RouteRow050 : Array (Route 1) := singleRoutes% "1394:0;1395:0;2477:;2478:;1396:0;1397:0;13\
    99:0;1398:0;1400:0;1401:0;1402:0;1404:0;1403:0;1405:0;1406:0;1407:0;1409:0;1408:0;1410:0;1\
    411:0;1412:0;1436:0;1438:0;1437:0;1440:0;1439:0;1441:0;1443:0;1442:0;1444:0;1446:0;1445:0;\
    1447:0;1449:0;1448:0;1450:0;1452:0;1451:0;1453:0;1455:0;1454:0;1456:0;1457:0;1459:0;1458:0"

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
def RouteRow051 : Array (Route 1) := singleRoutes% "1460:0;2479:;2480:;1461:0;1462:0;1464:0;14\
    63:0;1465:0;1466:0;1467:0;1469:0;1468:0;1470:0;1471:0;1472:0;1474:0;1473:0;1475:0;1476:0;1\
    477:0;1501:0;1503:0;1502:0;1505:0;1504:0;1506:0;1508:0;1507:0;1509:0;1511:0;1510:0;1512:0;\
    1514:0;1513:0;1515:0;1517:0;1516:0;1518:0;1520:0;1519:0;1521:0;1522:0;1524:0;1523:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 1) := singleRoutes% "1259:0;1260:0;1263:0;1264:0;1266:0;1265:0;1267\
    :0;1268:0;1269:0;1271:0;1270:0;1272:0;1273:0;1274:0;1276:0;1275:0;1277:0;1278:0;1279:0;1303:0;\
    1305:0;1304:0;1307:0;1306:0;1308:0;1310:0;1309:0;1311:0;1313:0;1312:0;1314:0;1316:0;1315:0;131\
    7:0;1319:0;1318:0;1320:0;1322:0;1321:0;1323:0;1324:0;1326:0;1325:0"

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
def RouteRow053 : Array (Route 1) := singleRoutes% "1327:0;1330:0;1331:0;1333:0;1332:0;1334:0;1335\
    :0;1336:0;1338:0;1337:0;1339:0;1340:0;1341:0;1343:0;1342:0;1344:0;1345:0;1346:0;1370:0;1372:0;\
    1371:0;1374:0;1373:0;1375:0;1377:0;1376:0;1378:0;1380:0;1379:0;1381:0;1383:0;1382:0;1384:0;138\
    6:0;1385:0;1387:0;1389:0;1388:0;1390:0;1391:0;1393:0;1392:0"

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
def RouteRow054 : Array (Route 1) := singleRoutes% "1525:0;1526:0;1528:0;1527:0;1529:0;1530:0;1531\
    :0;1533:0;1532:0;1534:0;1535:0;1536:0;1538:0;1537:0;1539:0;1540:0;1541:0;1565:0;1567:0;1566:0;\
    1569:0;1568:0;1570:0;1572:0;1571:0;1573:0;1575:0;1574:0;1576:0;1578:0;1577:0;1579:0;1581:0;158\
    0:0;1582:0;1584:0;1583:0;1585:0;1586:0;1588:0;1587:0"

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
def RouteRow055 : Array (Route 1) := singleRoutes% "1589:0;1591:0;1590:0;1592:0;1593:0;1594:0;1596\
    :0;1595:0;1597:0;1598:0;1599:0;1601:0;1600:0;1602:0;1603:0;1604:0;1628:0;1630:0;1629:0;1632:0;\
    1631:0;1633:0;1635:0;1634:0;1636:0;1638:0;1637:0;1639:0;1641:0;1640:0;1642:0;1644:0;1643:0;164\
    5:0;1647:0;1646:0;1648:0;1649:0;1651:0;1650:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 1) := singleRoutes% "1714:0;2481:;1715:0;1716:0;1717:0;1719:0;1718:\
    0;1720:0;1721:0;1722:0;1724:0;1723:0;1725:0;1726:0;1727:0;1751:0;1753:0;1752:0;1755:0;1754:0;1\
    756:0;1758:0;1757:0;1759:0;1761:0;1760:0;1762:0;1764:0;1763:0;1765:0;1767:0;1766:0;1768:0;1770\
    :0;1769:0;1771:0;1772:0;1774:0;1773:0"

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
def RouteRow057 : Array (Route 1) := singleRoutes% "1652:0;1654:0;1655:0;1656:0;1658:0;1657:0;1659\
    :0;1660:0;1661:0;1663:0;1662:0;1664:0;1665:0;1666:0;1690:0;1692:0;1691:0;1694:0;1693:0;1695:0;\
    1697:0;1696:0;1698:0;1700:0;1699:0;1701:0;1703:0;1702:0;1704:0;1706:0;1705:0;1707:0;1709:0;170\
    8:0;1710:0;1711:0;1713:0;1712:0"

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
def RouteRow058 : Array (Route 1) := singleRoutes% "1775:0;1776:0;1777:0;1779:0;1778:0;1780:0;1781\
    :0;1782:0;1784:0;1783:0;1785:0;1786:0;1787:0;1811:0;1813:0;1812:0;1815:0;1814:0;1816:0;1818:0;\
    1817:0;1819:0;1821:0;1820:0;1822:0;1824:0;1823:0;1825:0;1827:0;1826:0;1828:0;1830:0;1829:0;183\
    1:0;1832:0;1834:0;1833:0"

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
def RouteRow059 : Array (Route 1) := singleRoutes% "1835:0;1836:0;1838:0;1837:0;1839:0;1840:0;1841\
    :0;1843:0;1842:0;1844:0;1845:0;1846:0;1870:0;1872:0;1871:0;1874:0;1873:0;1875:0;1877:0;1876:0;\
    1878:0;1880:0;1879:0;1881:0;1883:0;1882:0;1884:0;1886:0;1885:0;1887:0;1889:0;1888:0;1890:0;189\
    1:0;1893:0;1892:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 1) := singleRoutes% "1894:0;1896:0;1895:0;1897:0;1898:0;1899:0;1901\
    :0;1900:0;1902:0;1903:0;1904:0;1928:0;1930:0;1929:0;1932:0;1931:0;1933:0;1935:0;1934:0;1936:0;\
    1938:0;1937:0;1939:0;1941:0;1940:0;1942:0;1944:0;1943:0;1945:0;1947:0;1946:0;1948:0;1949:0;195\
    1:0;1950:0"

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
def RouteRow061 : Array (Route 1) := singleRoutes% "2009:0;2482:;2010:0;2011:0;2012:0;2014:0;2013:\
    0;2015:0;2016:0;2017:0;2041:0;2043:0;2042:0;2045:0;2044:0;2046:0;2048:0;2047:0;2049:0;2051:0;2\
    050:0;2052:0;2054:0;2053:0;2055:0;2057:0;2056:0;2058:0;2060:0;2059:0;2061:0;2062:0;2064:0;2063\
    :0"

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
def RouteRow062 : Array (Route 1) := singleRoutes% "1952:0;1954:0;1955:0;1956:0;1958:0;1957:0;1959\
    :0;1960:0;1961:0;1985:0;1987:0;1986:0;1989:0;1988:0;1990:0;1992:0;1991:0;1993:0;1995:0;1994:0;\
    1996:0;1998:0;1997:0;1999:0;2001:0;2000:0;2002:0;2004:0;2003:0;2005:0;2006:0;2008:0;2007:0"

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
def RouteRow063 : Array (Route 1) := singleRoutes% "2065:0;2066:0;2067:0;2069:0;2068:0;2070:0;2071\
    :0;2072:0;2096:0;2098:0;2097:0;2100:0;2099:0;2101:0;2103:0;2102:0;2104:0;2106:0;2105:0;2107:0;\
    2109:0;2108:0;2110:0;2112:0;2111:0;2113:0;2115:0;2114:0;2116:0;2117:0;2119:0;2118:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 1) := singleRoutes% "2120:0;2121:0;2123:0;2122:0;2124:0;2125:0;2126\
    :0;2150:0;2152:0;2151:0;2154:0;2153:0;2155:0;2157:0;2156:0;2158:0;2160:0;2159:0;2161:0;2163:0;\
    2162:0;2164:0;2166:0;2165:0;2167:0;2169:0;2168:0;2170:0;2171:0;2173:0;2172:0"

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
def RouteRow065 : Array (Route 1) := singleRoutes% "2174:0;2176:0;2175:0;2177:0;2178:0;2179:0;2203\
    :0;2205:0;2204:0;2207:0;2206:0;2208:0;2210:0;2209:0;2211:0;2213:0;2212:0;2214:0;2216:0;2215:0;\
    2217:0;2219:0;2218:0;2220:0;2222:0;2221:0;2223:0;2224:0;2226:0;2225:0"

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
def RouteRow066 : Array (Route 1) := singleRoutes% "2279:0;2483:;2280:0;2281:0;2282:0;2306:0;2308:\
    0;2307:0;2310:0;2309:0;2311:0;2313:0;2312:0;2314:0;2316:0;2315:0;2317:0;2319:0;2318:0;2320:0;2\
    322:0;2321:0;2323:0;2325:0;2324:0;2326:0;2327:0;2329:0;2328:0"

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
def RouteRow067 : Array (Route 1) := singleRoutes% "2227:0;2229:0;2230:0;2231:0;2255:0;2257:0;2256\
    :0;2259:0;2258:0;2260:0;2262:0;2261:0;2263:0;2265:0;2264:0;2266:0;2268:0;2267:0;2269:0;2271:0;\
    2270:0;2272:0;2274:0;2273:0;2275:0;2276:0;2278:0;2277:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 1) := singleRoutes% "2330:0;2331:0;2332:0;2356:0;2358:0;2357:0;2360\
    :0;2359:0;2361:0;2363:0;2362:0;2364:0;2366:0;2365:0;2367:0;2369:0;2368:0;2370:0;2372:0;2371:0;\
    2373:0;2375:0;2374:0;2376:0;2377:0;2379:0;2378:0"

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
def RouteRow069 : Array (Route 1) := singleRoutes% "2380:0;2381:0;2405:0;2407:0;2406:0;2409:0;2408\
    :0;2410:0;2412:0;2411:0;2413:0;2415:0;2414:0;2416:0;2418:0;2417:0;2419:0;2421:0;2420:0;2422:0;\
    2424:0;2423:0;2425:0;2426:0;2428:0;2427:0"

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
def RouteRow070 : Array (Route 1) := singleRoutes% "2429:0;2453:0;2455:0;2454:0;2457:0;2456:0;2458\
    :0;2460:0;2459:0;2461:0;2463:0;2462:0;2464:0;2466:0;2465:0;2467:0;2469:0;2468:0;2470:0;2472:0;\
    2471:0;2473:0;2474:0;2476:0;2475:0"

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
def RouteRow071 : Array (Route 1) := singleRoutes% "2484:;2485:;2485:0;2486:;2486:0;2487:;2488:;24\
    88:0;2489:;2490:;2490:0;2491:;2492:;2492:0;2493:;2494:;2494:0;2495:;2496:;2496:0;2497:;2498:;2\
    499:;2499:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 1) := singleRoutes% "2500:;2501:;2502:;2503:;2504:;2505:;2506:;2507\
    :;2508:;2509:;2510:;2511:;2512:;2513:;2514:;2515:;2516:;2517:;2518:;2519:;2520:;2521:;2522:"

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
def RouteRow073 : Array (Route 1) := singleRoutes% "2500:0;2503:0;2502:0;2504:0;2506:0;2505:0;2507\
    :0;2509:0;2508:0;2510:0;2512:0;2511:0;2513:0;2515:0;2514:0;2516:0;2518:0;2517:0;2519:0;2520:0;\
    2522:0;2521:0"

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
def RouteRow074 : Array (Route 1) := singleRoutes% "2523:;2524:;2525:;2526:;2527:;2528:;2529:;2530\
    :;2531:;2532:;2533:;2534:;2535:;2536:;2537:;2538:;2539:;2540:;2541:;2542:;2543:"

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
def RouteRow075 : Array (Route 1) := singleRoutes% "2523:0;2525:0;2527:0;2526:0;2528:0;2530:0;2529\
    :0;2531:0;2533:0;2532:0;2534:0;2536:0;2535:0;2537:0;2539:0;2538:0;2540:0;2541:0;2543:0;2542:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 076. -/
def RouteRow076 : Array (Route 1) := singleRoutes% "2544:;2545:;2545:0;2546:;2547:;2547:0;2548:;25\
    49:;2549:0;2550:;2551:;2551:0;2552:;2553:;2553:0;2554:;2555:;2556:;2556:0"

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
def RouteRow077 : Array (Route 1) := singleRoutes% "2557:;2558:;2559:;2560:;2561:;2562:;2563:;2564\
    :;2565:;2566:;2567:;2568:;2569:;2570:;2571:;2572:;2573:;2574:"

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
def RouteRow078 : Array (Route 1) := singleRoutes% "2557:0;2559:0;2561:0;2560:0;2562:0;2564:0;2563\
    :0;2565:0;2567:0;2566:0;2568:0;2570:0;2569:0;2571:0;2572:0;2574:0;2573:0"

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
def RouteRow079 : Array (Route 1) := singleRoutes% "2575:;2576:;2576:0;2577:;2578:;2578:0;2579:;25\
    80:;2580:0;2581:;2582:;2582:0;2583:;2584:;2585:;2585:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 1) := singleRoutes% "2586:;2587:;2588:;2589:;2590:;2591:;2592:;2593\
    :;2594:;2595:;2596:;2597:;2598:;2599:;2600:"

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
def RouteRow081 : Array (Route 1) := singleRoutes% "2586:0;2588:0;2590:0;2589:0;2591:0;2593:0;2592\
    :0;2594:0;2596:0;2595:0;2597:0;2598:0;2600:0;2599:0"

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
def RouteRow082 : Array (Route 1) := singleRoutes% "2601:;2602:;2602:0;2603:;2604:;2604:0;2605:;26\
    06:;2606:0;2607:;2608:;2609:;2609:0"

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
def RouteRow083 : Array (Route 1) := singleRoutes% "2610:;2611:;2612:;2613:;2614:;2615:;2616:;2617\
    :;2618:;2619:;2620:;2621:"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 084. -/
def RouteRow084 : Array (Route 1) := singleRoutes% "2610:0;2612:0;2614:0;2613:0;2615:0;2617:0;2616\
    :0;2618:0;2619:0;2621:0;2620:0"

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
def RouteRow085 : Array (Route 1) := singleRoutes% "2622:;2623:;2623:0;2624:;2625:;2625:0;2626:;26\
    27:;2628:;2628:0"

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
def RouteRow086 : Array (Route 1) := singleRoutes% "2629:;2630:;2631:;2632:;2633:;2634:;2635:;2636\
    :;2637:"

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
def RouteRow087 : Array (Route 1) := singleRoutes% "2629:0;2631:0;2633:0;2632:0;2634:0;2635:0;2637\
    :0;2636:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 1) := singleRoutes% "2638:;2639:;2639:0;2640:;2641:;2642:;2642:0"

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
def RouteRow089 : Array (Route 1) := singleRoutes% "2643:;2644:;2645:;2646:;2647:;2648:"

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
def RouteRow090 : Array (Route 1) := singleRoutes% "2643:0;2645:0;2646:0;2648:0;2647:0"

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
def RouteRow091 : Array (Route 1) := singleRoutes% "2649:;2650:;2651:;2651:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312


open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction

/-- The flag-action routes for row index 092. -/
def RouteRow092 : Array (Route 1) := singleRoutes% "2652:;2653:;2653:0"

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
def RouteRow093 : Array (Route 1) := singleRoutes% "2654:;2655:"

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
def RouteRow094 : Array (Route 1) := singleRoutes% "2654:0"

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

end EN.Certificate.ReplayFlagActions.Block312
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block312 -/
section
/- EN.Certificate.ReplayFlagActions.Block312.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block312



open EN.Certificate.ReplayGluingRows.Block312 VerifiedFlagAction



/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 1)) := #[RouteRow000, RouteRow001, RouteRow002,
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
def routeAt (i j : Fin 95) : Route 1 :=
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

end EN.Certificate.ReplayFlagActions.Block312
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block312 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block312



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block312.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block312.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block312.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block312.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block312.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block312.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block312.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block312.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block312.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block312
end
end
end
