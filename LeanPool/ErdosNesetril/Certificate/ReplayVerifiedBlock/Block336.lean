/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock336.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock336.B0005
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock336.B0009
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock336.B0013
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan326337
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block336Matrix

/-! Check gluing witnesses and assemble the verified table for block 336. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block336.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block336.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336



open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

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
    Representatives2624.representativesPart, Representatives2656.representativesPart,
    Representatives2688.representativesPart, Representatives2720.representativesPart,
    Representatives2752.representativesPart, Representatives2784.representativesPart,
    Representatives2816.representativesPart, Representatives2848.representativesPart,
    Representatives2880.representativesPart, Representatives2912.representativesPart,
    Representatives2944.representativesPart, Representatives2976.representativesPart,
    Representatives3008.representativesPart, Representatives3040.representativesPart,
    Representatives3072.representativesPart, Representatives3104.representativesPart,
    Representatives3136.representativesPart, Representatives3168.representativesPart,
    Representatives3200.representativesPart, Representatives3232.representativesPart,
    Representatives3264.representativesPart, Representatives3296.representativesPart,
    Representatives3328.representativesPart, Representatives3360.representativesPart,
    Representatives3392.representativesPart, Representatives3424.representativesPart,
    Representatives3456.representativesPart, Representatives3488.representativesPart,
    Representatives3520.representativesPart, Representatives3552.representativesPart,
    Representatives3584.representativesPart, Representatives3616.representativesPart,
    Representatives3648.representativesPart, Representatives3680.representativesPart,
    Representatives3712.representativesPart, Representatives3744.representativesPart,
    Representatives3776.representativesPart, Representatives3808.representativesPart,
    Representatives3840.representativesPart, Representatives3872.representativesPart,
    Representatives3904.representativesPart, Representatives3936.representativesPart,
    Representatives3968.representativesPart, Representatives4000.representativesPart,
    Representatives4032.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block336
end
end

/- EN.Certificate.ReplayFlagActions.Block336.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11, 12, 13, 14, 17, 18, 15,
    16, 19, 20, 21, 22, 23, 25, 24, 26, 27, 56, 57, 60, 61, 58, 59, 62, 63, 64, 65, 66, 68, 67,
    69, 70, 71, 73, 72, 74, 75, 76, 77, 78, 80, 79, 81, 82, 83, 28, 29, 32, 33, 30, 31, 34, 35,
    36, 37, 38, 40, 39, 41, 42, 43, 45, 44, 46, 47, 48, 49, 50, 52, 51, 53, 54, 55, 84, 86, 85,
    87, 89, 88, 90, 91, 93, 92, 94, 96, 95, 97, 99, 98, 100, 101, 103, 102, 104, 105, 107, 106,
    108, 109, 111, 110, 112, 114, 113, 115]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 116 (0 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (0 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 116 (1 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (1 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 116 (2 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (2 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part3 (i : Fin (indexSliceWidth 116 (3 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (3 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (3 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (3 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part4 (i : Fin (indexSliceWidth 116 (4 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (4 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (4 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (4 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part5 (i : Fin (indexSliceWidth 116 (5 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (5 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (5 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (5 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part6 (i : Fin (indexSliceWidth 116 (6 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (6 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (6 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (6 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part7 (i : Fin (indexSliceWidth 116 (7 : Fin ((116 + 15) / 16)))) :
    action0Check (indexFromSlice (7 : Fin ((116 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 116 (7 : Fin ((116 + 15) / 16))),
      action0Check (indexFromSlice (7 : Fin ((116 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 116, action0Check i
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
    · exact action0Part7

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 1 → VerifiedFlagAction block root flagsPresent := ![action0]

end EN.Certificate.ReplayFlagActions.Block336
end

/- EN.Certificate.ReplayFlagActions.Block336.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336



open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction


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
  coordinates := #[(0, 0), (0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 11), (0,
    12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (0,
    24), (0, 26), (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32), (0, 33), (0, 34), (0,
    35), (0, 36), (0, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := Representatives0032.representativesPart
  coordinates := #[(0, 38), (0, 39), (0, 40), (0, 41), (0, 42), (0, 43), (0, 44), (0, 45), (0,
    46), (0, 47), (0, 48), (0, 49), (0, 50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0,
    84), (0, 85), (0, 87), (0, 88), (0, 90), (0, 91), (0, 92), (0, 94), (0, 95), (0, 97), (0,
    98), (0, 100), (0, 101), (0, 102)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(0, 104), (0, 105), (0, 106), (0, 108), (0, 109), (0, 110), (0, 112), (0,
    113), (0, 115), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1,
    10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1,
    20), (1, 21), (1, 22), (1, 23)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 31), (1,
    32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (1, 39), (1, 40), (1, 41), (1,
    42), (1, 43), (1, 44), (1, 45), (1, 46), (1, 47), (1, 48), (1, 49), (1, 50), (1, 51), (1,
    52), (1, 53), (1, 54), (1, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(1, 56), (1, 57), (1, 58), (1, 59), (1, 60), (1, 61), (1, 62), (1, 63), (1,
    64), (1, 65), (1, 66), (1, 67), (1, 68), (1, 69), (1, 70), (1, 71), (1, 72), (1, 73), (1,
    74), (1, 75), (1, 76), (1, 77), (1, 78), (1, 79), (1, 80), (1, 81), (1, 82), (1, 83), (1,
    84), (1, 85), (1, 86), (1, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(1, 88), (1, 89), (1, 90), (1, 91), (1, 92), (1, 93), (1, 94), (1, 95), (1,
    96), (1, 97), (1, 98), (1, 99), (1, 100), (1, 101), (1, 102), (1, 103), (1, 104), (1, 105),
    (1, 106), (1, 107), (1, 108), (1, 109), (1, 110), (1, 111), (1, 112), (1, 113), (1, 114),
    (1, 115), (3, 3), (3, 4), (3, 5), (3, 6)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(3, 7), (3, 8), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3,
    19), (3, 20), (3, 21), (3, 22), (3, 23), (3, 24), (3, 26), (3, 27), (3, 28), (3, 29), (3,
    30), (3, 31), (3, 32), (3, 33), (3, 34), (3, 35), (3, 36), (3, 37), (3, 38), (3, 39), (3,
    40), (3, 41), (3, 42), (3, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(3, 44), (3, 45), (3, 46), (3, 47), (3, 48), (3, 49), (3, 50), (3, 51), (3,
    52), (3, 53), (3, 54), (3, 55), (3, 84), (3, 85), (3, 87), (3, 88), (3, 90), (3, 91), (3,
    92), (3, 94), (3, 95), (3, 97), (3, 98), (3, 100), (3, 101), (3, 102), (3, 104), (3, 105),
    (3, 106), (3, 108), (3, 109), (3, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(3, 112), (3, 113), (3, 115), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4,
    11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 19), (4, 20), (4, 21), (4, 22), (4,
    23), (4, 24), (4, 26), (4, 27), (4, 28), (4, 29), (4, 30), (4, 31), (4, 32), (4, 33), (4,
    34), (4, 35), (4, 36), (4, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(4, 38), (4, 39), (4, 40), (4, 41), (4, 42), (4, 43), (4, 44), (4, 45), (4,
    46), (4, 47), (4, 48), (4, 49), (4, 50), (4, 51), (4, 52), (4, 53), (4, 54), (4, 55), (4,
    84), (4, 85), (4, 87), (4, 88), (4, 90), (4, 91), (4, 92), (4, 94), (4, 95), (4, 97), (4,
    98), (4, 100), (4, 101), (4, 102)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(4, 104), (4, 105), (4, 106), (4, 108), (4, 109), (4, 110), (4, 112), (4,
    113), (4, 115), (5, 5), (5, 6), (5, 7), (5, 8), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15),
    (5, 16), (5, 19), (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 26), (5, 27), (5, 28),
    (5, 29), (5, 30), (5, 31), (5, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(5, 33), (5, 34), (5, 35), (5, 36), (5, 37), (5, 38), (5, 39), (5, 40), (5,
    41), (5, 42), (5, 43), (5, 44), (5, 45), (5, 46), (5, 47), (5, 48), (5, 49), (5, 50), (5,
    51), (5, 52), (5, 53), (5, 54), (5, 55), (5, 84), (5, 85), (5, 87), (5, 88), (5, 90), (5,
    91), (5, 92), (5, 94), (5, 95)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(5, 97), (5, 98), (5, 100), (5, 101), (5, 102), (5, 104), (5, 105), (5, 106),
    (5, 108), (5, 109), (5, 110), (5, 112), (5, 113), (5, 115), (6, 6), (6, 7), (6, 8), (6, 11),
    (6, 12), (6, 13), (6, 14), (6, 15), (6, 16), (6, 19), (6, 20), (6, 21), (6, 22), (6, 23),
    (6, 24), (6, 26), (6, 27), (6, 28)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(6, 29), (6, 30), (6, 31), (6, 32), (6, 33), (6, 34), (6, 35), (6, 36), (6,
    37), (6, 38), (6, 39), (6, 40), (6, 41), (6, 42), (6, 43), (6, 44), (6, 45), (6, 46), (6,
    47), (6, 48), (6, 49), (6, 50), (6, 51), (6, 52), (6, 53), (6, 54), (6, 55), (6, 84), (6,
    85), (6, 87), (6, 88), (6, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(6, 91), (6, 92), (6, 94), (6, 95), (6, 97), (6, 98), (6, 100), (6, 101), (6,
    102), (6, 104), (6, 105), (6, 106), (6, 108), (6, 109), (6, 110), (6, 112), (6, 113), (6,
    115), (7, 7), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16),
    (7, 17), (7, 18), (7, 19), (7, 20)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(7, 21), (7, 22), (7, 23), (7, 24), (7, 25), (7, 26), (7, 27), (7, 28), (7,
    29), (7, 30), (7, 31), (7, 32), (7, 33), (7, 34), (7, 35), (7, 36), (7, 37), (7, 38), (7,
    39), (7, 40), (7, 41), (7, 42), (7, 43), (7, 44), (7, 45), (7, 46), (7, 47), (7, 48), (7,
    49), (7, 50), (7, 51), (7, 52)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(7, 53), (7, 54), (7, 55), (7, 56), (7, 57), (7, 58), (7, 59), (7, 60), (7,
    61), (7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67), (7, 68), (7, 69), (7, 70), (7,
    71), (7, 72), (7, 73), (7, 74), (7, 75), (7, 76), (7, 77), (7, 78), (7, 79), (7, 80), (7,
    81), (7, 82), (7, 83), (7, 84)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(7, 85), (7, 86), (7, 87), (7, 88), (7, 89), (7, 90), (7, 91), (7, 92), (7,
    93), (7, 94), (7, 95), (7, 96), (7, 97), (7, 98), (7, 99), (7, 100), (7, 101), (7, 102), (7,
    103), (7, 104), (7, 105), (7, 106), (7, 107), (7, 108), (7, 109), (7, 110), (7, 111), (7,
    112), (7, 113), (7, 114), (7, 115), (8, 8)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8,
    17), (8, 18), (8, 19), (8, 20), (8, 21), (8, 22), (8, 23), (8, 24), (8, 25), (8, 26), (8,
    27), (8, 28), (8, 29), (8, 30), (8, 31), (8, 32), (8, 33), (8, 34), (8, 35), (8, 36), (8,
    37), (8, 38), (8, 39), (8, 40)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(8, 41), (8, 42), (8, 43), (8, 44), (8, 45), (8, 46), (8, 47), (8, 48), (8,
    49), (8, 50), (8, 51), (8, 52), (8, 53), (8, 54), (8, 55), (8, 56), (8, 57), (8, 58), (8,
    59), (8, 60), (8, 61), (8, 62), (8, 63), (8, 64), (8, 65), (8, 66), (8, 67), (8, 68), (8,
    69), (8, 70), (8, 71), (8, 72)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(8, 73), (8, 74), (8, 75), (8, 76), (8, 77), (8, 78), (8, 79), (8, 80), (8,
    81), (8, 82), (8, 83), (8, 84), (8, 85), (8, 86), (8, 87), (8, 88), (8, 89), (8, 90), (8,
    91), (8, 92), (8, 93), (8, 94), (8, 95), (8, 96), (8, 97), (8, 98), (8, 99), (8, 100), (8,
    101), (8, 102), (8, 103), (8, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(8, 105), (8, 106), (8, 107), (8, 108), (8, 109), (8, 110), (8, 111), (8,
    112), (8, 113), (8, 114), (8, 115), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15), (11,
    16), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24), (11, 26), (11, 27), (11,
    28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11, 34)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(11, 35), (11, 36), (11, 37), (11, 38), (11, 39), (11, 40), (11, 41), (11,
    42), (11, 43), (11, 44), (11, 45), (11, 46), (11, 47), (11, 48), (11, 49), (11, 50), (11,
    51), (11, 52), (11, 53), (11, 54), (11, 55), (11, 84), (11, 85), (11, 87), (11, 88), (11,
    90), (11, 91), (11, 92), (11, 94), (11, 95), (11, 97), (11, 98)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(11, 100), (11, 101), (11, 102), (11, 104), (11, 105), (11, 106), (11, 108),
    (11, 109), (11, 110), (11, 112), (11, 113), (11, 115), (12, 12), (12, 13), (12, 14), (12,
    15), (12, 16), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (12, 24), (12, 26), (12,
    27), (12, 28), (12, 29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(12, 35), (12, 36), (12, 37), (12, 38), (12, 39), (12, 40), (12, 41), (12,
    42), (12, 43), (12, 44), (12, 45), (12, 46), (12, 47), (12, 48), (12, 49), (12, 50), (12,
    51), (12, 52), (12, 53), (12, 54), (12, 55), (12, 84), (12, 85), (12, 87), (12, 88), (12,
    90), (12, 91), (12, 92), (12, 94), (12, 95), (12, 97), (12, 98)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(12, 100), (12, 101), (12, 102), (12, 104), (12, 105), (12, 106), (12, 108),
    (12, 109), (12, 110), (12, 112), (12, 113), (12, 115), (13, 13), (13, 14), (13, 15), (13,
    16), (13, 19), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 26), (13, 27), (13,
    28), (13, 29), (13, 30), (13, 31), (13, 32), (13, 33), (13, 34), (13, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(13, 36), (13, 37), (13, 38), (13, 39), (13, 40), (13, 41), (13, 42), (13,
    43), (13, 44), (13, 45), (13, 46), (13, 47), (13, 48), (13, 49), (13, 50), (13, 51), (13,
    52), (13, 53), (13, 54), (13, 55), (13, 84), (13, 85), (13, 87), (13, 88), (13, 90), (13,
    91), (13, 92), (13, 94), (13, 95), (13, 97), (13, 98), (13, 100)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(13, 101), (13, 102), (13, 104), (13, 105), (13, 106), (13, 108), (13, 109),
    (13, 110), (13, 112), (13, 113), (13, 115), (14, 14), (14, 15), (14, 16), (14, 19), (14,
    20), (14, 21), (14, 22), (14, 23), (14, 24), (14, 26), (14, 27), (14, 28), (14, 29), (14,
    30), (14, 31), (14, 32), (14, 33), (14, 34), (14, 35), (14, 36), (14, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(14, 38), (14, 39), (14, 40), (14, 41), (14, 42), (14, 43), (14, 44), (14,
    45), (14, 46), (14, 47), (14, 48), (14, 49), (14, 50), (14, 51), (14, 52), (14, 53), (14,
    54), (14, 55), (14, 84), (14, 85), (14, 87), (14, 88), (14, 90), (14, 91), (14, 92), (14,
    94), (14, 95), (14, 97), (14, 98), (14, 100), (14, 101), (14, 102)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(14, 104), (14, 105), (14, 106), (14, 108), (14, 109), (14, 110), (14, 112),
    (14, 113), (14, 115), (15, 15), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21),
    (15, 22), (15, 23), (15, 24), (15, 25), (15, 26), (15, 27), (15, 28), (15, 29), (15, 30),
    (15, 31), (15, 32), (15, 33), (15, 34), (15, 35), (15, 36), (15, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(15, 38), (15, 39), (15, 40), (15, 41), (15, 42), (15, 43), (15, 44), (15,
    45), (15, 46), (15, 47), (15, 48), (15, 49), (15, 50), (15, 51), (15, 52), (15, 53), (15,
    54), (15, 55), (15, 56), (15, 57), (15, 58), (15, 59), (15, 60), (15, 61), (15, 62), (15,
    63), (15, 64), (15, 65), (15, 66), (15, 67), (15, 68), (15, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(15, 70), (15, 71), (15, 72), (15, 73), (15, 74), (15, 75), (15, 76), (15,
    77), (15, 78), (15, 79), (15, 80), (15, 81), (15, 82), (15, 83), (15, 84), (15, 85), (15,
    86), (15, 87), (15, 88), (15, 89), (15, 90), (15, 91), (15, 92), (15, 93), (15, 94), (15,
    95), (15, 96), (15, 97), (15, 98), (15, 99), (15, 100), (15, 101)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := #[(15, 102), (15, 103), (15, 104), (15, 105), (15, 106), (15, 107), (15, 108),
    (15, 109), (15, 110), (15, 111), (15, 112), (15, 113), (15, 114), (15, 115), (16, 16), (16,
    17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (16, 24), (16, 25), (16,
    26), (16, 27), (16, 28), (16, 29), (16, 30), (16, 31), (16, 32), (16, 33)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := #[(16, 34), (16, 35), (16, 36), (16, 37), (16, 38), (16, 39), (16, 40), (16,
    41), (16, 42), (16, 43), (16, 44), (16, 45), (16, 46), (16, 47), (16, 48), (16, 49), (16,
    50), (16, 51), (16, 52), (16, 53), (16, 54), (16, 55), (16, 56), (16, 57), (16, 58), (16,
    59), (16, 60), (16, 61), (16, 62), (16, 63), (16, 64), (16, 65)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := #[(16, 66), (16, 67), (16, 68), (16, 69), (16, 70), (16, 71), (16, 72), (16,
    73), (16, 74), (16, 75), (16, 76), (16, 77), (16, 78), (16, 79), (16, 80), (16, 81), (16,
    82), (16, 83), (16, 84), (16, 85), (16, 86), (16, 87), (16, 88), (16, 89), (16, 90), (16,
    91), (16, 92), (16, 93), (16, 94), (16, 95), (16, 96), (16, 97)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := #[(16, 98), (16, 99), (16, 100), (16, 101), (16, 102), (16, 103), (16, 104),
    (16, 105), (16, 106), (16, 107), (16, 108), (16, 109), (16, 110), (16, 111), (16, 112), (16,
    113), (16, 114), (16, 115), (19, 19), (19, 20), (19, 21), (19, 22), (19, 23), (19, 24), (19,
    26), (19, 27), (19, 28), (19, 29), (19, 30), (19, 31), (19, 32), (19, 33)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := #[(19, 34), (19, 35), (19, 36), (19, 37), (19, 38), (19, 39), (19, 40), (19,
    41), (19, 42), (19, 43), (19, 44), (19, 45), (19, 46), (19, 47), (19, 48), (19, 49), (19,
    50), (19, 51), (19, 52), (19, 53), (19, 54), (19, 55), (19, 84), (19, 85), (19, 87), (19,
    88), (19, 90), (19, 91), (19, 92), (19, 94), (19, 95), (19, 97)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := #[(19, 98), (19, 100), (19, 101), (19, 102), (19, 104), (19, 105), (19, 106),
    (19, 108), (19, 109), (19, 110), (19, 112), (19, 113), (19, 115), (20, 20), (20, 21), (20,
    22), (20, 23), (20, 24), (20, 26), (20, 27), (20, 28), (20, 29), (20, 30), (20, 31), (20,
    32), (20, 33), (20, 34), (20, 35), (20, 36), (20, 37), (20, 38), (20, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := #[(20, 40), (20, 41), (20, 42), (20, 43), (20, 44), (20, 45), (20, 46), (20,
    47), (20, 48), (20, 49), (20, 50), (20, 51), (20, 52), (20, 53), (20, 54), (20, 55), (20,
    84), (20, 85), (20, 87), (20, 88), (20, 90), (20, 91), (20, 92), (20, 94), (20, 95), (20,
    97), (20, 98), (20, 100), (20, 101), (20, 102), (20, 104), (20, 105)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := #[(20, 106), (20, 108), (20, 109), (20, 110), (20, 112), (20, 113), (20, 115),
    (21, 21), (21, 22), (21, 23), (21, 24), (21, 26), (21, 27), (21, 28), (21, 29), (21, 30),
    (21, 31), (21, 32), (21, 33), (21, 34), (21, 35), (21, 36), (21, 37), (21, 38), (21, 39),
    (21, 40), (21, 41), (21, 42), (21, 43), (21, 44), (21, 45), (21, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := #[(21, 47), (21, 48), (21, 49), (21, 50), (21, 51), (21, 52), (21, 53), (21,
    54), (21, 55), (21, 84), (21, 85), (21, 87), (21, 88), (21, 90), (21, 91), (21, 92), (21,
    94), (21, 95), (21, 97), (21, 98), (21, 100), (21, 101), (21, 102), (21, 104), (21, 105),
    (21, 106), (21, 108), (21, 109), (21, 110), (21, 112), (21, 113), (21, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := #[(22, 22), (22, 23), (22, 24), (22, 26), (22, 27), (22, 28), (22, 29), (22,
    30), (22, 31), (22, 32), (22, 33), (22, 34), (22, 35), (22, 36), (22, 37), (22, 38), (22,
    39), (22, 40), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 46), (22, 47), (22,
    48), (22, 49), (22, 50), (22, 51), (22, 52), (22, 53), (22, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := #[(22, 55), (22, 84), (22, 85), (22, 87), (22, 88), (22, 90), (22, 91), (22,
    92), (22, 94), (22, 95), (22, 97), (22, 98), (22, 100), (22, 101), (22, 102), (22, 104),
    (22, 105), (22, 106), (22, 108), (22, 109), (22, 110), (22, 112), (22, 113), (22, 115), (23,
    23), (23, 24), (23, 26), (23, 27), (23, 28), (23, 29), (23, 30), (23, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := #[(23, 32), (23, 33), (23, 34), (23, 35), (23, 36), (23, 37), (23, 38), (23,
    39), (23, 40), (23, 41), (23, 42), (23, 43), (23, 44), (23, 45), (23, 46), (23, 47), (23,
    48), (23, 49), (23, 50), (23, 51), (23, 52), (23, 53), (23, 54), (23, 55), (23, 84), (23,
    85), (23, 87), (23, 88), (23, 90), (23, 91), (23, 92), (23, 94)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := #[(23, 95), (23, 97), (23, 98), (23, 100), (23, 101), (23, 102), (23, 104),
    (23, 105), (23, 106), (23, 108), (23, 109), (23, 110), (23, 112), (23, 113), (23, 115), (24,
    24), (24, 25), (24, 26), (24, 27), (24, 28), (24, 29), (24, 30), (24, 31), (24, 32), (24,
    33), (24, 34), (24, 35), (24, 36), (24, 37), (24, 38), (24, 39), (24, 40)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := #[(24, 41), (24, 42), (24, 43), (24, 44), (24, 45), (24, 46), (24, 47), (24,
    48), (24, 49), (24, 50), (24, 51), (24, 52), (24, 53), (24, 54), (24, 55), (24, 56), (24,
    57), (24, 58), (24, 59), (24, 60), (24, 61), (24, 62), (24, 63), (24, 64), (24, 65), (24,
    66), (24, 67), (24, 68), (24, 69), (24, 70), (24, 71), (24, 72)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := #[(24, 73), (24, 74), (24, 75), (24, 76), (24, 77), (24, 78), (24, 79), (24,
    80), (24, 81), (24, 82), (24, 83), (24, 84), (24, 85), (24, 86), (24, 87), (24, 88), (24,
    89), (24, 90), (24, 91), (24, 92), (24, 93), (24, 94), (24, 95), (24, 96), (24, 97), (24,
    98), (24, 99), (24, 100), (24, 101), (24, 102), (24, 103), (24, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := #[(24, 105), (24, 106), (24, 107), (24, 108), (24, 109), (24, 110), (24, 111),
    (24, 112), (24, 113), (24, 114), (24, 115), (26, 26), (26, 27), (26, 28), (26, 29), (26,
    30), (26, 31), (26, 32), (26, 33), (26, 34), (26, 35), (26, 36), (26, 37), (26, 38), (26,
    39), (26, 40), (26, 41), (26, 42), (26, 43), (26, 44), (26, 45), (26, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := #[(26, 47), (26, 48), (26, 49), (26, 50), (26, 51), (26, 52), (26, 53), (26,
    54), (26, 55), (26, 84), (26, 85), (26, 87), (26, 88), (26, 90), (26, 91), (26, 92), (26,
    94), (26, 95), (26, 97), (26, 98), (26, 100), (26, 101), (26, 102), (26, 104), (26, 105),
    (26, 106), (26, 108), (26, 109), (26, 110), (26, 112), (26, 113), (26, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := #[(27, 27), (27, 28), (27, 29), (27, 30), (27, 31), (27, 32), (27, 33), (27,
    34), (27, 35), (27, 36), (27, 37), (27, 38), (27, 39), (27, 40), (27, 41), (27, 42), (27,
    43), (27, 44), (27, 45), (27, 46), (27, 47), (27, 48), (27, 49), (27, 50), (27, 51), (27,
    52), (27, 53), (27, 54), (27, 55), (27, 84), (27, 85), (27, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := #[(27, 88), (27, 90), (27, 91), (27, 92), (27, 94), (27, 95), (27, 97), (27,
    98), (27, 100), (27, 101), (27, 102), (27, 104), (27, 105), (27, 106), (27, 108), (27, 109),
    (27, 110), (27, 112), (27, 113), (27, 115), (28, 28), (28, 29), (28, 30), (28, 31), (28,
    32), (28, 33), (28, 34), (28, 35), (28, 36), (28, 37), (28, 38), (28, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := #[(28, 40), (28, 41), (28, 42), (28, 43), (28, 44), (28, 45), (28, 46), (28,
    47), (28, 48), (28, 49), (28, 50), (28, 51), (28, 52), (28, 53), (28, 54), (28, 55), (28,
    56), (28, 57), (28, 58), (28, 59), (28, 60), (28, 61), (28, 62), (28, 63), (28, 64), (28,
    65), (28, 66), (28, 67), (28, 68), (28, 69), (28, 70), (28, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := #[(28, 72), (28, 73), (28, 74), (28, 75), (28, 76), (28, 77), (28, 78), (28,
    79), (28, 80), (28, 81), (28, 82), (28, 83), (28, 84), (28, 85), (28, 86), (28, 87), (28,
    88), (28, 89), (28, 90), (28, 91), (28, 92), (28, 93), (28, 94), (28, 95), (28, 96), (28,
    97), (28, 98), (28, 99), (28, 100), (28, 101), (28, 102), (28, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := #[(28, 104), (28, 105), (28, 106), (28, 107), (28, 108), (28, 109), (28, 110),
    (28, 111), (28, 112), (28, 113), (28, 114), (28, 115), (29, 29), (29, 30), (29, 31), (29,
    32), (29, 33), (29, 34), (29, 35), (29, 36), (29, 37), (29, 38), (29, 39), (29, 40), (29,
    41), (29, 42), (29, 43), (29, 44), (29, 45), (29, 46), (29, 47), (29, 48)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := #[(29, 49), (29, 50), (29, 51), (29, 52), (29, 53), (29, 54), (29, 55), (29,
    56), (29, 57), (29, 58), (29, 59), (29, 60), (29, 61), (29, 62), (29, 63), (29, 64), (29,
    65), (29, 66), (29, 67), (29, 68), (29, 69), (29, 70), (29, 71), (29, 72), (29, 73), (29,
    74), (29, 75), (29, 76), (29, 77), (29, 78), (29, 79), (29, 80)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := #[(29, 81), (29, 82), (29, 83), (29, 84), (29, 85), (29, 86), (29, 87), (29,
    88), (29, 89), (29, 90), (29, 91), (29, 92), (29, 93), (29, 94), (29, 95), (29, 96), (29,
    97), (29, 98), (29, 99), (29, 100), (29, 101), (29, 102), (29, 103), (29, 104), (29, 105),
    (29, 106), (29, 107), (29, 108), (29, 109), (29, 110), (29, 111), (29, 112)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := #[(29, 113), (29, 114), (29, 115), (30, 30), (30, 31), (30, 32), (30, 33), (30,
    34), (30, 35), (30, 36), (30, 37), (30, 38), (30, 39), (30, 40), (30, 41), (30, 42), (30,
    43), (30, 44), (30, 45), (30, 46), (30, 47), (30, 48), (30, 49), (30, 50), (30, 51), (30,
    52), (30, 53), (30, 54), (30, 55), (30, 56), (30, 57), (30, 58)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := #[(30, 59), (30, 60), (30, 61), (30, 62), (30, 63), (30, 64), (30, 65), (30,
    66), (30, 67), (30, 68), (30, 69), (30, 70), (30, 71), (30, 72), (30, 73), (30, 74), (30,
    75), (30, 76), (30, 77), (30, 78), (30, 79), (30, 80), (30, 81), (30, 82), (30, 83), (30,
    84), (30, 85), (30, 86), (30, 87), (30, 88), (30, 89), (30, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := #[(30, 91), (30, 92), (30, 93), (30, 94), (30, 95), (30, 96), (30, 97), (30,
    98), (30, 99), (30, 100), (30, 101), (30, 102), (30, 103), (30, 104), (30, 105), (30, 106),
    (30, 107), (30, 108), (30, 109), (30, 110), (30, 111), (30, 112), (30, 113), (30, 114), (30,
    115), (31, 31), (31, 32), (31, 33), (31, 34), (31, 35), (31, 36), (31, 37)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := #[(31, 38), (31, 39), (31, 40), (31, 41), (31, 42), (31, 43), (31, 44), (31,
    45), (31, 46), (31, 47), (31, 48), (31, 49), (31, 50), (31, 51), (31, 52), (31, 53), (31,
    54), (31, 55), (31, 56), (31, 57), (31, 58), (31, 59), (31, 60), (31, 61), (31, 62), (31,
    63), (31, 64), (31, 65), (31, 66), (31, 67), (31, 68), (31, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := #[(31, 70), (31, 71), (31, 72), (31, 73), (31, 74), (31, 75), (31, 76), (31,
    77), (31, 78), (31, 79), (31, 80), (31, 81), (31, 82), (31, 83), (31, 84), (31, 85), (31,
    86), (31, 87), (31, 88), (31, 89), (31, 90), (31, 91), (31, 92), (31, 93), (31, 94), (31,
    95), (31, 96), (31, 97), (31, 98), (31, 99), (31, 100), (31, 101)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := #[(31, 102), (31, 103), (31, 104), (31, 105), (31, 106), (31, 107), (31, 108),
    (31, 109), (31, 110), (31, 111), (31, 112), (31, 113), (31, 114), (31, 115), (32, 32), (32,
    33), (32, 34), (32, 35), (32, 36), (32, 37), (32, 38), (32, 39), (32, 40), (32, 41), (32,
    42), (32, 43), (32, 44), (32, 45), (32, 46), (32, 47), (32, 48), (32, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := #[(32, 50), (32, 51), (32, 52), (32, 53), (32, 54), (32, 55), (32, 56), (32,
    57), (32, 58), (32, 59), (32, 60), (32, 61), (32, 62), (32, 63), (32, 64), (32, 65), (32,
    66), (32, 67), (32, 68), (32, 69), (32, 70), (32, 71), (32, 72), (32, 73), (32, 74), (32,
    75), (32, 76), (32, 77), (32, 78), (32, 79), (32, 80), (32, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := #[(32, 82), (32, 83), (32, 84), (32, 85), (32, 86), (32, 87), (32, 88), (32,
    89), (32, 90), (32, 91), (32, 92), (32, 93), (32, 94), (32, 95), (32, 96), (32, 97), (32,
    98), (32, 99), (32, 100), (32, 101), (32, 102), (32, 103), (32, 104), (32, 105), (32, 106),
    (32, 107), (32, 108), (32, 109), (32, 110), (32, 111), (32, 112), (32, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := #[(32, 114), (32, 115), (33, 33), (33, 34), (33, 35), (33, 36), (33, 37), (33,
    38), (33, 39), (33, 40), (33, 41), (33, 42), (33, 43), (33, 44), (33, 45), (33, 46), (33,
    47), (33, 48), (33, 49), (33, 50), (33, 51), (33, 52), (33, 53), (33, 54), (33, 55), (33,
    56), (33, 57), (33, 58), (33, 59), (33, 60), (33, 61), (33, 62)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := #[(33, 63), (33, 64), (33, 65), (33, 66), (33, 67), (33, 68), (33, 69), (33,
    70), (33, 71), (33, 72), (33, 73), (33, 74), (33, 75), (33, 76), (33, 77), (33, 78), (33,
    79), (33, 80), (33, 81), (33, 82), (33, 83), (33, 84), (33, 85), (33, 86), (33, 87), (33,
    88), (33, 89), (33, 90), (33, 91), (33, 92), (33, 93), (33, 94)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := #[(33, 95), (33, 96), (33, 97), (33, 98), (33, 99), (33, 100), (33, 101), (33,
    102), (33, 103), (33, 104), (33, 105), (33, 106), (33, 107), (33, 108), (33, 109), (33,
    110), (33, 111), (33, 112), (33, 113), (33, 114), (33, 115), (34, 34), (34, 35), (34, 36),
    (34, 37), (34, 38), (34, 39), (34, 40), (34, 41), (34, 42), (34, 43), (34, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := #[(34, 45), (34, 46), (34, 47), (34, 48), (34, 49), (34, 50), (34, 51), (34,
    52), (34, 53), (34, 54), (34, 55), (34, 56), (34, 57), (34, 58), (34, 59), (34, 60), (34,
    61), (34, 62), (34, 63), (34, 64), (34, 65), (34, 66), (34, 67), (34, 68), (34, 69), (34,
    70), (34, 71), (34, 72), (34, 73), (34, 74), (34, 75), (34, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := #[(34, 77), (34, 78), (34, 79), (34, 80), (34, 81), (34, 82), (34, 83), (34,
    84), (34, 85), (34, 86), (34, 87), (34, 88), (34, 89), (34, 90), (34, 91), (34, 92), (34,
    93), (34, 94), (34, 95), (34, 96), (34, 97), (34, 98), (34, 99), (34, 100), (34, 101), (34,
    102), (34, 103), (34, 104), (34, 105), (34, 106), (34, 107), (34, 108)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := #[(34, 109), (34, 110), (34, 111), (34, 112), (34, 113), (34, 114), (34, 115),
    (35, 35), (35, 36), (35, 37), (35, 38), (35, 39), (35, 40), (35, 41), (35, 42), (35, 43),
    (35, 44), (35, 45), (35, 46), (35, 47), (35, 48), (35, 49), (35, 50), (35, 51), (35, 52),
    (35, 53), (35, 54), (35, 55), (35, 56), (35, 57), (35, 58), (35, 59)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := #[(35, 60), (35, 61), (35, 62), (35, 63), (35, 64), (35, 65), (35, 66), (35,
    67), (35, 68), (35, 69), (35, 70), (35, 71), (35, 72), (35, 73), (35, 74), (35, 75), (35,
    76), (35, 77), (35, 78), (35, 79), (35, 80), (35, 81), (35, 82), (35, 83), (35, 84), (35,
    85), (35, 86), (35, 87), (35, 88), (35, 89), (35, 90), (35, 91)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := #[(35, 92), (35, 93), (35, 94), (35, 95), (35, 96), (35, 97), (35, 98), (35,
    99), (35, 100), (35, 101), (35, 102), (35, 103), (35, 104), (35, 105), (35, 106), (35, 107),
    (35, 108), (35, 109), (35, 110), (35, 111), (35, 112), (35, 113), (35, 114), (35, 115), (36,
    36), (36, 37), (36, 38), (36, 39), (36, 40), (36, 41), (36, 42), (36, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := #[(36, 44), (36, 45), (36, 46), (36, 47), (36, 48), (36, 49), (36, 50), (36,
    51), (36, 52), (36, 53), (36, 54), (36, 55), (36, 56), (36, 57), (36, 58), (36, 59), (36,
    60), (36, 61), (36, 62), (36, 63), (36, 64), (36, 65), (36, 66), (36, 67), (36, 68), (36,
    69), (36, 70), (36, 71), (36, 72), (36, 73), (36, 74), (36, 75)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2336 of the chunked certificate array. -/
def page2336 : RepresentativePage block root flagsPresent where
  representatives := Representatives2336.representativesPart
  coordinates := #[(36, 76), (36, 77), (36, 78), (36, 79), (36, 80), (36, 81), (36, 82), (36,
    83), (36, 84), (36, 85), (36, 86), (36, 87), (36, 88), (36, 89), (36, 90), (36, 91), (36,
    92), (36, 93), (36, 94), (36, 95), (36, 96), (36, 97), (36, 98), (36, 99), (36, 100), (36,
    101), (36, 102), (36, 103), (36, 104), (36, 105), (36, 106), (36, 107)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2368 of the chunked certificate array. -/
def page2368 : RepresentativePage block root flagsPresent where
  representatives := Representatives2368.representativesPart
  coordinates := #[(36, 108), (36, 109), (36, 110), (36, 111), (36, 112), (36, 113), (36, 114),
    (36, 115), (37, 37), (37, 38), (37, 39), (37, 40), (37, 41), (37, 42), (37, 43), (37, 44),
    (37, 45), (37, 46), (37, 47), (37, 48), (37, 49), (37, 50), (37, 51), (37, 52), (37, 53),
    (37, 54), (37, 55), (37, 56), (37, 57), (37, 58), (37, 59), (37, 60)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2400 of the chunked certificate array. -/
def page2400 : RepresentativePage block root flagsPresent where
  representatives := Representatives2400.representativesPart
  coordinates := #[(37, 61), (37, 62), (37, 63), (37, 64), (37, 65), (37, 66), (37, 67), (37,
    68), (37, 69), (37, 70), (37, 71), (37, 72), (37, 73), (37, 74), (37, 75), (37, 76), (37,
    77), (37, 78), (37, 79), (37, 80), (37, 81), (37, 82), (37, 83), (37, 84), (37, 85), (37,
    86), (37, 87), (37, 88), (37, 89), (37, 90), (37, 91), (37, 92)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2432 of the chunked certificate array. -/
def page2432 : RepresentativePage block root flagsPresent where
  representatives := Representatives2432.representativesPart
  coordinates := #[(37, 93), (37, 94), (37, 95), (37, 96), (37, 97), (37, 98), (37, 99), (37,
    100), (37, 101), (37, 102), (37, 103), (37, 104), (37, 105), (37, 106), (37, 107), (37,
    108), (37, 109), (37, 110), (37, 111), (37, 112), (37, 113), (37, 114), (37, 115), (38, 38),
    (38, 39), (38, 40), (38, 41), (38, 42), (38, 43), (38, 44), (38, 45), (38, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2464 of the chunked certificate array. -/
def page2464 : RepresentativePage block root flagsPresent where
  representatives := Representatives2464.representativesPart
  coordinates := #[(38, 47), (38, 48), (38, 49), (38, 50), (38, 51), (38, 52), (38, 53), (38,
    54), (38, 55), (38, 56), (38, 57), (38, 58), (38, 59), (38, 60), (38, 61), (38, 62), (38,
    63), (38, 64), (38, 65), (38, 66), (38, 67), (38, 68), (38, 69), (38, 70), (38, 71), (38,
    72), (38, 73), (38, 74), (38, 75), (38, 76), (38, 77), (38, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2496 of the chunked certificate array. -/
def page2496 : RepresentativePage block root flagsPresent where
  representatives := Representatives2496.representativesPart
  coordinates := #[(38, 79), (38, 80), (38, 81), (38, 82), (38, 83), (38, 84), (38, 85), (38,
    86), (38, 87), (38, 88), (38, 89), (38, 90), (38, 91), (38, 92), (38, 93), (38, 94), (38,
    95), (38, 96), (38, 97), (38, 98), (38, 99), (38, 100), (38, 101), (38, 102), (38, 103),
    (38, 104), (38, 105), (38, 106), (38, 107), (38, 108), (38, 109), (38, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2528 of the chunked certificate array. -/
def page2528 : RepresentativePage block root flagsPresent where
  representatives := Representatives2528.representativesPart
  coordinates := #[(38, 111), (38, 112), (38, 113), (38, 114), (38, 115), (39, 39), (39, 40),
    (39, 41), (39, 42), (39, 43), (39, 44), (39, 45), (39, 46), (39, 47), (39, 48), (39, 49),
    (39, 50), (39, 51), (39, 52), (39, 53), (39, 54), (39, 55), (39, 56), (39, 57), (39, 58),
    (39, 59), (39, 60), (39, 61), (39, 62), (39, 63), (39, 64), (39, 65)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2560 of the chunked certificate array. -/
def page2560 : RepresentativePage block root flagsPresent where
  representatives := Representatives2560.representativesPart
  coordinates := #[(39, 66), (39, 67), (39, 68), (39, 69), (39, 70), (39, 71), (39, 72), (39,
    73), (39, 74), (39, 75), (39, 76), (39, 77), (39, 78), (39, 79), (39, 80), (39, 81), (39,
    82), (39, 83), (39, 84), (39, 85), (39, 86), (39, 87), (39, 88), (39, 89), (39, 90), (39,
    91), (39, 92), (39, 93), (39, 94), (39, 95), (39, 96), (39, 97)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2592 of the chunked certificate array. -/
def page2592 : RepresentativePage block root flagsPresent where
  representatives := Representatives2592.representativesPart
  coordinates := #[(39, 98), (39, 99), (39, 100), (39, 101), (39, 102), (39, 103), (39, 104),
    (39, 105), (39, 106), (39, 107), (39, 108), (39, 109), (39, 110), (39, 111), (39, 112), (39,
    113), (39, 114), (39, 115), (40, 40), (40, 41), (40, 42), (40, 43), (40, 44), (40, 45), (40,
    46), (40, 47), (40, 48), (40, 49), (40, 50), (40, 51), (40, 52), (40, 53)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2624 of the chunked certificate array. -/
def page2624 : RepresentativePage block root flagsPresent where
  representatives := Representatives2624.representativesPart
  coordinates := #[(40, 54), (40, 55), (40, 56), (40, 57), (40, 58), (40, 59), (40, 60), (40,
    61), (40, 62), (40, 63), (40, 64), (40, 65), (40, 66), (40, 67), (40, 68), (40, 69), (40,
    70), (40, 71), (40, 72), (40, 73), (40, 74), (40, 75), (40, 76), (40, 77), (40, 78), (40,
    79), (40, 80), (40, 81), (40, 82), (40, 83), (40, 84), (40, 85)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2656 of the chunked certificate array. -/
def page2656 : RepresentativePage block root flagsPresent where
  representatives := Representatives2656.representativesPart
  coordinates := #[(40, 86), (40, 87), (40, 88), (40, 89), (40, 90), (40, 91), (40, 92), (40,
    93), (40, 94), (40, 95), (40, 96), (40, 97), (40, 98), (40, 99), (40, 100), (40, 101), (40,
    102), (40, 103), (40, 104), (40, 105), (40, 106), (40, 107), (40, 108), (40, 109), (40,
    110), (40, 111), (40, 112), (40, 113), (40, 114), (40, 115), (41, 41), (41, 42)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2688 of the chunked certificate array. -/
def page2688 : RepresentativePage block root flagsPresent where
  representatives := Representatives2688.representativesPart
  coordinates := #[(41, 43), (41, 44), (41, 45), (41, 46), (41, 47), (41, 48), (41, 49), (41,
    50), (41, 51), (41, 52), (41, 53), (41, 54), (41, 55), (41, 56), (41, 57), (41, 58), (41,
    59), (41, 60), (41, 61), (41, 62), (41, 63), (41, 64), (41, 65), (41, 66), (41, 67), (41,
    68), (41, 69), (41, 70), (41, 71), (41, 72), (41, 73), (41, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2720 of the chunked certificate array. -/
def page2720 : RepresentativePage block root flagsPresent where
  representatives := Representatives2720.representativesPart
  coordinates := #[(41, 75), (41, 76), (41, 77), (41, 78), (41, 79), (41, 80), (41, 81), (41,
    82), (41, 83), (41, 84), (41, 85), (41, 86), (41, 87), (41, 88), (41, 89), (41, 90), (41,
    91), (41, 92), (41, 93), (41, 94), (41, 95), (41, 96), (41, 97), (41, 98), (41, 99), (41,
    100), (41, 101), (41, 102), (41, 103), (41, 104), (41, 105), (41, 106)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2752 of the chunked certificate array. -/
def page2752 : RepresentativePage block root flagsPresent where
  representatives := Representatives2752.representativesPart
  coordinates := #[(41, 107), (41, 108), (41, 109), (41, 110), (41, 111), (41, 112), (41, 113),
    (41, 114), (41, 115), (42, 42), (42, 43), (42, 44), (42, 45), (42, 46), (42, 47), (42, 48),
    (42, 49), (42, 50), (42, 51), (42, 52), (42, 53), (42, 54), (42, 55), (42, 56), (42, 57),
    (42, 58), (42, 59), (42, 60), (42, 61), (42, 62), (42, 63), (42, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2784 of the chunked certificate array. -/
def page2784 : RepresentativePage block root flagsPresent where
  representatives := Representatives2784.representativesPart
  coordinates := #[(42, 65), (42, 66), (42, 67), (42, 68), (42, 69), (42, 70), (42, 71), (42,
    72), (42, 73), (42, 74), (42, 75), (42, 76), (42, 77), (42, 78), (42, 79), (42, 80), (42,
    81), (42, 82), (42, 83), (42, 84), (42, 85), (42, 86), (42, 87), (42, 88), (42, 89), (42,
    90), (42, 91), (42, 92), (42, 93), (42, 94), (42, 95), (42, 96)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2816 of the chunked certificate array. -/
def page2816 : RepresentativePage block root flagsPresent where
  representatives := Representatives2816.representativesPart
  coordinates := #[(42, 97), (42, 98), (42, 99), (42, 100), (42, 101), (42, 102), (42, 103),
    (42, 104), (42, 105), (42, 106), (42, 107), (42, 108), (42, 109), (42, 110), (42, 111), (42,
    112), (42, 113), (42, 114), (42, 115), (43, 43), (43, 44), (43, 45), (43, 46), (43, 47),
    (43, 48), (43, 49), (43, 50), (43, 51), (43, 52), (43, 53), (43, 54), (43, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2848 of the chunked certificate array. -/
def page2848 : RepresentativePage block root flagsPresent where
  representatives := Representatives2848.representativesPart
  coordinates := #[(43, 56), (43, 57), (43, 58), (43, 59), (43, 60), (43, 61), (43, 62), (43,
    63), (43, 64), (43, 65), (43, 66), (43, 67), (43, 68), (43, 69), (43, 70), (43, 71), (43,
    72), (43, 73), (43, 74), (43, 75), (43, 76), (43, 77), (43, 78), (43, 79), (43, 80), (43,
    81), (43, 82), (43, 83), (43, 84), (43, 85), (43, 86), (43, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2880 of the chunked certificate array. -/
def page2880 : RepresentativePage block root flagsPresent where
  representatives := Representatives2880.representativesPart
  coordinates := #[(43, 88), (43, 89), (43, 90), (43, 91), (43, 92), (43, 93), (43, 94), (43,
    95), (43, 96), (43, 97), (43, 98), (43, 99), (43, 100), (43, 101), (43, 102), (43, 103),
    (43, 104), (43, 105), (43, 106), (43, 107), (43, 108), (43, 109), (43, 110), (43, 111), (43,
    112), (43, 113), (43, 114), (43, 115), (44, 44), (44, 45), (44, 46), (44, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2912 of the chunked certificate array. -/
def page2912 : RepresentativePage block root flagsPresent where
  representatives := Representatives2912.representativesPart
  coordinates := #[(44, 48), (44, 49), (44, 50), (44, 51), (44, 52), (44, 53), (44, 54), (44,
    55), (44, 56), (44, 57), (44, 58), (44, 59), (44, 60), (44, 61), (44, 62), (44, 63), (44,
    64), (44, 65), (44, 66), (44, 67), (44, 68), (44, 69), (44, 70), (44, 71), (44, 72), (44,
    73), (44, 74), (44, 75), (44, 76), (44, 77), (44, 78), (44, 79)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2944 of the chunked certificate array. -/
def page2944 : RepresentativePage block root flagsPresent where
  representatives := Representatives2944.representativesPart
  coordinates := #[(44, 80), (44, 81), (44, 82), (44, 83), (44, 84), (44, 85), (44, 86), (44,
    87), (44, 88), (44, 89), (44, 90), (44, 91), (44, 92), (44, 93), (44, 94), (44, 95), (44,
    96), (44, 97), (44, 98), (44, 99), (44, 100), (44, 101), (44, 102), (44, 103), (44, 104),
    (44, 105), (44, 106), (44, 107), (44, 108), (44, 109), (44, 110), (44, 111)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2976 of the chunked certificate array. -/
def page2976 : RepresentativePage block root flagsPresent where
  representatives := Representatives2976.representativesPart
  coordinates := #[(44, 112), (44, 113), (44, 114), (44, 115), (45, 45), (45, 46), (45, 47),
    (45, 48), (45, 49), (45, 50), (45, 51), (45, 52), (45, 53), (45, 54), (45, 55), (45, 56),
    (45, 57), (45, 58), (45, 59), (45, 60), (45, 61), (45, 62), (45, 63), (45, 64), (45, 65),
    (45, 66), (45, 67), (45, 68), (45, 69), (45, 70), (45, 71), (45, 72)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3008 of the chunked certificate array. -/
def page3008 : RepresentativePage block root flagsPresent where
  representatives := Representatives3008.representativesPart
  coordinates := #[(45, 73), (45, 74), (45, 75), (45, 76), (45, 77), (45, 78), (45, 79), (45,
    80), (45, 81), (45, 82), (45, 83), (45, 84), (45, 85), (45, 86), (45, 87), (45, 88), (45,
    89), (45, 90), (45, 91), (45, 92), (45, 93), (45, 94), (45, 95), (45, 96), (45, 97), (45,
    98), (45, 99), (45, 100), (45, 101), (45, 102), (45, 103), (45, 104)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3040 of the chunked certificate array. -/
def page3040 : RepresentativePage block root flagsPresent where
  representatives := Representatives3040.representativesPart
  coordinates := #[(45, 105), (45, 106), (45, 107), (45, 108), (45, 109), (45, 110), (45, 111),
    (45, 112), (45, 113), (45, 114), (45, 115), (46, 46), (46, 47), (46, 48), (46, 49), (46,
    50), (46, 51), (46, 52), (46, 53), (46, 54), (46, 55), (46, 56), (46, 57), (46, 58), (46,
    59), (46, 60), (46, 61), (46, 62), (46, 63), (46, 64), (46, 65), (46, 66)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3072 of the chunked certificate array. -/
def page3072 : RepresentativePage block root flagsPresent where
  representatives := Representatives3072.representativesPart
  coordinates := #[(46, 67), (46, 68), (46, 69), (46, 70), (46, 71), (46, 72), (46, 73), (46,
    74), (46, 75), (46, 76), (46, 77), (46, 78), (46, 79), (46, 80), (46, 81), (46, 82), (46,
    83), (46, 84), (46, 85), (46, 86), (46, 87), (46, 88), (46, 89), (46, 90), (46, 91), (46,
    92), (46, 93), (46, 94), (46, 95), (46, 96), (46, 97), (46, 98)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3104 of the chunked certificate array. -/
def page3104 : RepresentativePage block root flagsPresent where
  representatives := Representatives3104.representativesPart
  coordinates := #[(46, 99), (46, 100), (46, 101), (46, 102), (46, 103), (46, 104), (46, 105),
    (46, 106), (46, 107), (46, 108), (46, 109), (46, 110), (46, 111), (46, 112), (46, 113), (46,
    114), (46, 115), (47, 47), (47, 48), (47, 49), (47, 50), (47, 51), (47, 52), (47, 53), (47,
    54), (47, 55), (47, 56), (47, 57), (47, 58), (47, 59), (47, 60), (47, 61)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3136 of the chunked certificate array. -/
def page3136 : RepresentativePage block root flagsPresent where
  representatives := Representatives3136.representativesPart
  coordinates := #[(47, 62), (47, 63), (47, 64), (47, 65), (47, 66), (47, 67), (47, 68), (47,
    69), (47, 70), (47, 71), (47, 72), (47, 73), (47, 74), (47, 75), (47, 76), (47, 77), (47,
    78), (47, 79), (47, 80), (47, 81), (47, 82), (47, 83), (47, 84), (47, 85), (47, 86), (47,
    87), (47, 88), (47, 89), (47, 90), (47, 91), (47, 92), (47, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3168 of the chunked certificate array. -/
def page3168 : RepresentativePage block root flagsPresent where
  representatives := Representatives3168.representativesPart
  coordinates := #[(47, 94), (47, 95), (47, 96), (47, 97), (47, 98), (47, 99), (47, 100), (47,
    101), (47, 102), (47, 103), (47, 104), (47, 105), (47, 106), (47, 107), (47, 108), (47,
    109), (47, 110), (47, 111), (47, 112), (47, 113), (47, 114), (47, 115), (48, 48), (48, 49),
    (48, 50), (48, 51), (48, 52), (48, 53), (48, 54), (48, 55), (48, 56), (48, 57)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3200 of the chunked certificate array. -/
def page3200 : RepresentativePage block root flagsPresent where
  representatives := Representatives3200.representativesPart
  coordinates := #[(48, 58), (48, 59), (48, 60), (48, 61), (48, 62), (48, 63), (48, 64), (48,
    65), (48, 66), (48, 67), (48, 68), (48, 69), (48, 70), (48, 71), (48, 72), (48, 73), (48,
    74), (48, 75), (48, 76), (48, 77), (48, 78), (48, 79), (48, 80), (48, 81), (48, 82), (48,
    83), (48, 84), (48, 85), (48, 86), (48, 87), (48, 88), (48, 89)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3232 of the chunked certificate array. -/
def page3232 : RepresentativePage block root flagsPresent where
  representatives := Representatives3232.representativesPart
  coordinates := #[(48, 90), (48, 91), (48, 92), (48, 93), (48, 94), (48, 95), (48, 96), (48,
    97), (48, 98), (48, 99), (48, 100), (48, 101), (48, 102), (48, 103), (48, 104), (48, 105),
    (48, 106), (48, 107), (48, 108), (48, 109), (48, 110), (48, 111), (48, 112), (48, 113), (48,
    114), (48, 115), (49, 49), (49, 50), (49, 51), (49, 52), (49, 53), (49, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3264 of the chunked certificate array. -/
def page3264 : RepresentativePage block root flagsPresent where
  representatives := Representatives3264.representativesPart
  coordinates := #[(49, 55), (49, 56), (49, 57), (49, 58), (49, 59), (49, 60), (49, 61), (49,
    62), (49, 63), (49, 64), (49, 65), (49, 66), (49, 67), (49, 68), (49, 69), (49, 70), (49,
    71), (49, 72), (49, 73), (49, 74), (49, 75), (49, 76), (49, 77), (49, 78), (49, 79), (49,
    80), (49, 81), (49, 82), (49, 83), (49, 84), (49, 85), (49, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3296 of the chunked certificate array. -/
def page3296 : RepresentativePage block root flagsPresent where
  representatives := Representatives3296.representativesPart
  coordinates := #[(49, 87), (49, 88), (49, 89), (49, 90), (49, 91), (49, 92), (49, 93), (49,
    94), (49, 95), (49, 96), (49, 97), (49, 98), (49, 99), (49, 100), (49, 101), (49, 102), (49,
    103), (49, 104), (49, 105), (49, 106), (49, 107), (49, 108), (49, 109), (49, 110), (49,
    111), (49, 112), (49, 113), (49, 114), (49, 115), (50, 50), (50, 51), (50, 52)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3328 of the chunked certificate array. -/
def page3328 : RepresentativePage block root flagsPresent where
  representatives := Representatives3328.representativesPart
  coordinates := #[(50, 53), (50, 54), (50, 55), (50, 56), (50, 57), (50, 58), (50, 59), (50,
    60), (50, 61), (50, 62), (50, 63), (50, 64), (50, 65), (50, 66), (50, 67), (50, 68), (50,
    69), (50, 70), (50, 71), (50, 72), (50, 73), (50, 74), (50, 75), (50, 76), (50, 77), (50,
    78), (50, 79), (50, 80), (50, 81), (50, 82), (50, 83), (50, 84)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3360 of the chunked certificate array. -/
def page3360 : RepresentativePage block root flagsPresent where
  representatives := Representatives3360.representativesPart
  coordinates := #[(50, 85), (50, 86), (50, 87), (50, 88), (50, 89), (50, 90), (50, 91), (50,
    92), (50, 93), (50, 94), (50, 95), (50, 96), (50, 97), (50, 98), (50, 99), (50, 100), (50,
    101), (50, 102), (50, 103), (50, 104), (50, 105), (50, 106), (50, 107), (50, 108), (50,
    109), (50, 110), (50, 111), (50, 112), (50, 113), (50, 114), (50, 115), (51, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3392 of the chunked certificate array. -/
def page3392 : RepresentativePage block root flagsPresent where
  representatives := Representatives3392.representativesPart
  coordinates := #[(51, 52), (51, 53), (51, 54), (51, 55), (51, 56), (51, 57), (51, 58), (51,
    59), (51, 60), (51, 61), (51, 62), (51, 63), (51, 64), (51, 65), (51, 66), (51, 67), (51,
    68), (51, 69), (51, 70), (51, 71), (51, 72), (51, 73), (51, 74), (51, 75), (51, 76), (51,
    77), (51, 78), (51, 79), (51, 80), (51, 81), (51, 82), (51, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3424 of the chunked certificate array. -/
def page3424 : RepresentativePage block root flagsPresent where
  representatives := Representatives3424.representativesPart
  coordinates := #[(51, 84), (51, 85), (51, 86), (51, 87), (51, 88), (51, 89), (51, 90), (51,
    91), (51, 92), (51, 93), (51, 94), (51, 95), (51, 96), (51, 97), (51, 98), (51, 99), (51,
    100), (51, 101), (51, 102), (51, 103), (51, 104), (51, 105), (51, 106), (51, 107), (51,
    108), (51, 109), (51, 110), (51, 111), (51, 112), (51, 113), (51, 114), (51, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3456 of the chunked certificate array. -/
def page3456 : RepresentativePage block root flagsPresent where
  representatives := Representatives3456.representativesPart
  coordinates := #[(52, 52), (52, 53), (52, 54), (52, 55), (52, 56), (52, 57), (52, 58), (52,
    59), (52, 60), (52, 61), (52, 62), (52, 63), (52, 64), (52, 65), (52, 66), (52, 67), (52,
    68), (52, 69), (52, 70), (52, 71), (52, 72), (52, 73), (52, 74), (52, 75), (52, 76), (52,
    77), (52, 78), (52, 79), (52, 80), (52, 81), (52, 82), (52, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3488 of the chunked certificate array. -/
def page3488 : RepresentativePage block root flagsPresent where
  representatives := Representatives3488.representativesPart
  coordinates := #[(52, 84), (52, 85), (52, 86), (52, 87), (52, 88), (52, 89), (52, 90), (52,
    91), (52, 92), (52, 93), (52, 94), (52, 95), (52, 96), (52, 97), (52, 98), (52, 99), (52,
    100), (52, 101), (52, 102), (52, 103), (52, 104), (52, 105), (52, 106), (52, 107), (52,
    108), (52, 109), (52, 110), (52, 111), (52, 112), (52, 113), (52, 114), (52, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3520 of the chunked certificate array. -/
def page3520 : RepresentativePage block root flagsPresent where
  representatives := Representatives3520.representativesPart
  coordinates := #[(53, 53), (53, 54), (53, 55), (53, 56), (53, 57), (53, 58), (53, 59), (53,
    60), (53, 61), (53, 62), (53, 63), (53, 64), (53, 65), (53, 66), (53, 67), (53, 68), (53,
    69), (53, 70), (53, 71), (53, 72), (53, 73), (53, 74), (53, 75), (53, 76), (53, 77), (53,
    78), (53, 79), (53, 80), (53, 81), (53, 82), (53, 83), (53, 84)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3552 of the chunked certificate array. -/
def page3552 : RepresentativePage block root flagsPresent where
  representatives := Representatives3552.representativesPart
  coordinates := #[(53, 85), (53, 86), (53, 87), (53, 88), (53, 89), (53, 90), (53, 91), (53,
    92), (53, 93), (53, 94), (53, 95), (53, 96), (53, 97), (53, 98), (53, 99), (53, 100), (53,
    101), (53, 102), (53, 103), (53, 104), (53, 105), (53, 106), (53, 107), (53, 108), (53,
    109), (53, 110), (53, 111), (53, 112), (53, 113), (53, 114), (53, 115), (54, 54)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3584 of the chunked certificate array. -/
def page3584 : RepresentativePage block root flagsPresent where
  representatives := Representatives3584.representativesPart
  coordinates := #[(54, 55), (54, 56), (54, 57), (54, 58), (54, 59), (54, 60), (54, 61), (54,
    62), (54, 63), (54, 64), (54, 65), (54, 66), (54, 67), (54, 68), (54, 69), (54, 70), (54,
    71), (54, 72), (54, 73), (54, 74), (54, 75), (54, 76), (54, 77), (54, 78), (54, 79), (54,
    80), (54, 81), (54, 82), (54, 83), (54, 84), (54, 85), (54, 86)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3616 of the chunked certificate array. -/
def page3616 : RepresentativePage block root flagsPresent where
  representatives := Representatives3616.representativesPart
  coordinates := #[(54, 87), (54, 88), (54, 89), (54, 90), (54, 91), (54, 92), (54, 93), (54,
    94), (54, 95), (54, 96), (54, 97), (54, 98), (54, 99), (54, 100), (54, 101), (54, 102), (54,
    103), (54, 104), (54, 105), (54, 106), (54, 107), (54, 108), (54, 109), (54, 110), (54,
    111), (54, 112), (54, 113), (54, 114), (54, 115), (55, 55), (55, 56), (55, 57)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3648 of the chunked certificate array. -/
def page3648 : RepresentativePage block root flagsPresent where
  representatives := Representatives3648.representativesPart
  coordinates := #[(55, 58), (55, 59), (55, 60), (55, 61), (55, 62), (55, 63), (55, 64), (55,
    65), (55, 66), (55, 67), (55, 68), (55, 69), (55, 70), (55, 71), (55, 72), (55, 73), (55,
    74), (55, 75), (55, 76), (55, 77), (55, 78), (55, 79), (55, 80), (55, 81), (55, 82), (55,
    83), (55, 84), (55, 85), (55, 86), (55, 87), (55, 88), (55, 89)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3680 of the chunked certificate array. -/
def page3680 : RepresentativePage block root flagsPresent where
  representatives := Representatives3680.representativesPart
  coordinates := #[(55, 90), (55, 91), (55, 92), (55, 93), (55, 94), (55, 95), (55, 96), (55,
    97), (55, 98), (55, 99), (55, 100), (55, 101), (55, 102), (55, 103), (55, 104), (55, 105),
    (55, 106), (55, 107), (55, 108), (55, 109), (55, 110), (55, 111), (55, 112), (55, 113), (55,
    114), (55, 115), (58, 60), (58, 61), (59, 60), (59, 61), (67, 68), (72, 73)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3712 of the chunked certificate array. -/
def page3712 : RepresentativePage block root flagsPresent where
  representatives := Representatives3712.representativesPart
  coordinates := #[(79, 80), (84, 84), (84, 85), (84, 87), (84, 88), (84, 90), (84, 91), (84,
    92), (84, 94), (84, 95), (84, 97), (84, 98), (84, 100), (84, 101), (84, 102), (84, 104),
    (84, 105), (84, 106), (84, 108), (84, 109), (84, 110), (84, 112), (84, 113), (84, 115), (85,
    85), (85, 86), (85, 87), (85, 88), (85, 89), (85, 90), (85, 91), (85, 92)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3744 of the chunked certificate array. -/
def page3744 : RepresentativePage block root flagsPresent where
  representatives := Representatives3744.representativesPart
  coordinates := #[(85, 93), (85, 94), (85, 95), (85, 96), (85, 97), (85, 98), (85, 99), (85,
    100), (85, 101), (85, 102), (85, 103), (85, 104), (85, 105), (85, 106), (85, 107), (85,
    108), (85, 109), (85, 110), (85, 111), (85, 112), (85, 113), (85, 114), (85, 115), (87, 87),
    (87, 88), (87, 90), (87, 91), (87, 92), (87, 94), (87, 95), (87, 97), (87, 98)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3776 of the chunked certificate array. -/
def page3776 : RepresentativePage block root flagsPresent where
  representatives := Representatives3776.representativesPart
  coordinates := #[(87, 100), (87, 101), (87, 102), (87, 104), (87, 105), (87, 106), (87, 108),
    (87, 109), (87, 110), (87, 112), (87, 113), (87, 115), (88, 88), (88, 89), (88, 90), (88,
    91), (88, 92), (88, 93), (88, 94), (88, 95), (88, 96), (88, 97), (88, 98), (88, 99), (88,
    100), (88, 101), (88, 102), (88, 103), (88, 104), (88, 105), (88, 106), (88, 107)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3808 of the chunked certificate array. -/
def page3808 : RepresentativePage block root flagsPresent where
  representatives := Representatives3808.representativesPart
  coordinates := #[(88, 108), (88, 109), (88, 110), (88, 111), (88, 112), (88, 113), (88, 114),
    (88, 115), (90, 90), (90, 91), (90, 92), (90, 94), (90, 95), (90, 97), (90, 98), (90, 100),
    (90, 101), (90, 102), (90, 104), (90, 105), (90, 106), (90, 108), (90, 109), (90, 110), (90,
    112), (90, 113), (90, 115), (91, 91), (91, 92), (91, 94), (91, 95), (91, 97)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3840 of the chunked certificate array. -/
def page3840 : RepresentativePage block root flagsPresent where
  representatives := Representatives3840.representativesPart
  coordinates := #[(91, 98), (91, 100), (91, 101), (91, 102), (91, 104), (91, 105), (91, 106),
    (91, 108), (91, 109), (91, 110), (91, 112), (91, 113), (91, 115), (92, 92), (92, 93), (92,
    94), (92, 95), (92, 96), (92, 97), (92, 98), (92, 99), (92, 100), (92, 101), (92, 102), (92,
    103), (92, 104), (92, 105), (92, 106), (92, 107), (92, 108), (92, 109), (92, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3872 of the chunked certificate array. -/
def page3872 : RepresentativePage block root flagsPresent where
  representatives := Representatives3872.representativesPart
  coordinates := #[(92, 111), (92, 112), (92, 113), (92, 114), (92, 115), (94, 94), (94, 95),
    (94, 97), (94, 98), (94, 100), (94, 101), (94, 102), (94, 104), (94, 105), (94, 106), (94,
    108), (94, 109), (94, 110), (94, 112), (94, 113), (94, 115), (95, 95), (95, 96), (95, 97),
    (95, 98), (95, 99), (95, 100), (95, 101), (95, 102), (95, 103), (95, 104), (95, 105)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3904 of the chunked certificate array. -/
def page3904 : RepresentativePage block root flagsPresent where
  representatives := Representatives3904.representativesPart
  coordinates := #[(95, 106), (95, 107), (95, 108), (95, 109), (95, 110), (95, 111), (95, 112),
    (95, 113), (95, 114), (95, 115), (97, 97), (97, 98), (97, 100), (97, 101), (97, 102), (97,
    104), (97, 105), (97, 106), (97, 108), (97, 109), (97, 110), (97, 112), (97, 113), (97,
    115), (98, 98), (98, 99), (98, 100), (98, 101), (98, 102), (98, 103), (98, 104), (98, 105)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3936 of the chunked certificate array. -/
def page3936 : RepresentativePage block root flagsPresent where
  representatives := Representatives3936.representativesPart
  coordinates := #[(98, 106), (98, 107), (98, 108), (98, 109), (98, 110), (98, 111), (98, 112),
    (98, 113), (98, 114), (98, 115), (100, 100), (100, 101), (100, 102), (100, 104), (100, 105),
    (100, 106), (100, 108), (100, 109), (100, 110), (100, 112), (100, 113), (100, 115), (101,
    101), (101, 102), (101, 104), (101, 105), (101, 106), (101, 108), (101, 109), (101, 110),
    (101, 112), (101, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3968 of the chunked certificate array. -/
def page3968 : RepresentativePage block root flagsPresent where
  representatives := Representatives3968.representativesPart
  coordinates := #[(101, 115), (102, 102), (102, 103), (102, 104), (102, 105), (102, 106), (102,
    107), (102, 108), (102, 109), (102, 110), (102, 111), (102, 112), (102, 113), (102, 114),
    (102, 115), (104, 104), (104, 105), (104, 106), (104, 108), (104, 109), (104, 110), (104,
    112), (104, 113), (104, 115), (105, 105), (105, 106), (105, 108), (105, 109), (105, 110),
    (105, 112), (105, 113), (105, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 4000 of the chunked certificate array. -/
def page4000 : RepresentativePage block root flagsPresent where
  representatives := Representatives4000.representativesPart
  coordinates := #[(106, 106), (106, 107), (106, 108), (106, 109), (106, 110), (106, 111), (106,
    112), (106, 113), (106, 114), (106, 115), (108, 108), (108, 109), (108, 110), (108, 112),
    (108, 113), (108, 115), (109, 109), (109, 110), (109, 112), (109, 113), (109, 115), (110,
    110), (110, 111), (110, 112), (110, 113), (110, 114), (110, 115), (112, 112), (112, 113),
    (112, 115), (113, 113), (113, 114)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 4032 of the chunked certificate array. -/
def page4032 : RepresentativePage block root flagsPresent where
  representatives := Representatives4032.representativesPart
  coordinates := #[(113, 115), (115, 115)]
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
    page2592, page2624, page2656, page2688, page2720, page2752, page2784, page2816, page2848,
    page2880, page2912, page2944, page2976, page3008, page3040, page3072, page3104, page3136,
    page3168, page3200, page3232, page3264, page3296, page3328, page3360, page3392, page3424,
    page3456, page3488, page3520, page3552, page3584, page3616, page3648, page3680, page3712,
    page3744, page3776, page3808, page3840, page3872, page3904, page3936, page3968, page4000,
    page4032]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 1 → ℕ := ![
    (certificateNumeral% "247281606794802350910929917834125032763616390548103537578798661113677\
    8163213447334643213111856605003961903442038771056642015158195390127628840537490965897714\
    3702285137404119780153426284230403598676720079340257978050646819959774320131396799054080")]

theorem packedImages_eq : ∀ (g : Fin 1) (i : Fin 116),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block336
end
end

/- EN.Certificate.ReplayFlagActions.Block336.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 1) := singleRoutes% "0:;1:;1:0;2:;3:;4:;5:;6:;7:;6:0;7:0;8:;9:;\
    10:;11:;12:;13:;12:0;13:0;14:;15:;16:;17:;18:;19:;19:0;20:;21:;22:;23:;24:;25:;26:;27:;28:\
    \x3b29:;30:;31:;32:;33:;34:;35:;36:;37:;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;48:;49:;22\
    :0;23:0;26:0;27:0;24:0;25:0;28:0;29:0;30:0;31:0;32:0;34:0;33:0;35:0;36:0;37:0;39:0;38:0;40\
    :0;41:0;42:0;43:0;44:0;46:0;45:0;47:0;48:0;49:0;50:;51:;51:0;52:;53:;53:0;54:;55:;56:;56:0\
    \x3b57:;58:;58:0;59:;60:;60:0;61:;62:;63:;63:0;64:;65:;66:;66:0;67:;68:;69:;69:0;70:;71:;7\
    1:0;72:"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 116) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 116, RouteRow000Check j :=
  Scan326337.checkRow (w := 116) RouteRow000 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 116) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 116 := @Nat.sub_lt_sub_right j.val 116 0 h j.isLt
  let k : Fin 116 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 1) := singleRoutes% "73:;74:;75:;76:;77:;78:;79:;80:;81:;82:;83\
    :;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:\
    \x3b105:;106:;107:;108:;109:;110:;111:;112:;113:;114:;115:;116:;117:;118:;119:;120:;121:;1\
    22:;123:;124:;125:;126:;127:;128:;129:;130:;131:;132:;133:;134:;135:;136:;137:;138:;139:;1\
    40:;141:;142:;143:;144:;145:;146:;147:;148:;149:;150:;151:;152:;153:;154:;155:;156:;157:;1\
    58:;159:;160:;161:;162:;163:;164:;165:;166:;167:;168:;169:;170:;171:;172:;173:;174:;175:;1\
    76:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 115) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 115, RouteRow001Check j :=
  Scan326337.checkRow (w := 115) RouteRow001 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 116) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 115 := @Nat.sub_lt_sub_right j.val 116 1 h j.isLt
  let k : Fin 115 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 1) := singleRoutes% "73:0;75:0;76:0;77:0;78:0;81:0;82:0;79:0;80:0;8\
    3:0;84:0;85:0;86:0;89:0;90:0;87:0;88:0;91:0;92:0;93:0;94:0;95:0;97:0;96:0;98:0;99:0;128:0;129:\
    0;132:0;133:0;130:0;131:0;134:0;135:0;136:0;137:0;138:0;140:0;139:0;141:0;142:0;143:0;145:0;14\
    4:0;146:0;147:0;148:0;149:0;150:0;152:0;151:0;153:0;154:0;155:0;100:0;101:0;104:0;105:0;102:0;\
    103:0;106:0;107:0;108:0;109:0;110:0;112:0;111:0;113:0;114:0;115:0;117:0;116:0;118:0;119:0;120:\
    0;121:0;122:0;124:0;123:0;125:0;126:0;127:0;156:0;158:0;157:0;159:0;161:0;160:0;162:0;163:0;16\
    5:0;164:0;166:0;168:0;167:0;169:0;171:0;170:0;172:0;173:0;175:0;174:0;176:0;177:0;179:0;178:0;\
    180:0;181:0;183:0;182:0;184:0;186:0;185:0;187:0"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 114) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 114, RouteRow002Check j :=
  Scan326337.checkRow (w := 114) RouteRow002 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 116) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 114 := @Nat.sub_lt_sub_right j.val 116 2 h j.isLt
  let k : Fin 114 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 1) := singleRoutes% "188:;189:;190:;191:;192:;193:;192:0;193:0;\
    194:;195:;196:;197:;198:;199:;198:0;199:0;200:;201:;202:;203:;204:;205:;205:0;206:;207:;20\
    8:;209:;210:;211:;212:;213:;214:;215:;216:;217:;218:;219:;220:;221:;222:;223:;224:;225:;22\
    6:;227:;228:;229:;230:;231:;232:;233:;234:;235:;208:0;209:0;212:0;213:0;210:0;211:0;214:0;\
    215:0;216:0;217:0;218:0;220:0;219:0;221:0;222:0;223:0;225:0;224:0;226:0;227:0;228:0;229:0;\
    230:0;232:0;231:0;233:0;234:0;235:0;236:;237:;237:0;238:;239:;239:0;240:;241:;242:;242:0;2\
    43:;244:;244:0;245:;246:;246:0;247:;248:;249:;249:0;250:;251:;252:;252:0;253:;254:;255:;25\
    5:0;256:;257:;257:0;258:"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 113) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 113, RouteRow003Check j :=
  Scan326337.checkRow (w := 113) RouteRow003 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 116) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 113 := @Nat.sub_lt_sub_right j.val 116 3 h j.isLt
  let k : Fin 113 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 1) := singleRoutes% "259:;260:;261:;262:;263:;262:0;263:0;264:;\
    265:;266:;267:;268:;269:;268:0;269:0;270:;271:;272:;273:;274:;275:;275:0;276:;277:;278:;27\
    9:;280:;281:;282:;283:;284:;285:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;29\
    7:;298:;299:;300:;301:;302:;303:;304:;305:;278:0;279:0;282:0;283:0;280:0;281:0;284:0;285:0\
    \x3b286:0;287:0;288:0;290:0;289:0;291:0;292:0;293:0;295:0;294:0;296:0;297:0;298:0;299:0;30\
    0:0;302:0;301:0;303:0;304:0;305:0;306:;307:;307:0;308:;309:;309:0;310:;311:;312:;312:0;313\
    :;314:;314:0;315:;316:;316:0;317:;318:;319:;319:0;320:;321:;322:;322:0;323:;324:;325:;325:\
    0;326:;327:;327:0;328:"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 112) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 112, RouteRow004Check j :=
  Scan326337.checkRow (w := 112) RouteRow004 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 116) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 112 := @Nat.sub_lt_sub_right j.val 116 4 h j.isLt
  let k : Fin 112 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 1) := singleRoutes% "329:;330:;331:;332:;331:0;332:0;333:;334:;\
    335:;336:;337:;338:;337:0;338:0;339:;340:;341:;342:;343:;344:;344:0;345:;346:;347:;348:;34\
    9:;350:;351:;352:;353:;354:;355:;356:;357:;358:;359:;360:;361:;362:;363:;364:;365:;366:;36\
    7:;368:;369:;370:;371:;372:;373:;374:;347:0;348:0;351:0;352:0;349:0;350:0;353:0;354:0;355:\
    0;356:0;357:0;359:0;358:0;360:0;361:0;362:0;364:0;363:0;365:0;366:0;367:0;368:0;369:0;371:\
    0;370:0;372:0;373:0;374:0;375:;376:;376:0;377:;378:;378:0;379:;380:;381:;381:0;382:;383:;3\
    83:0;384:;385:;385:0;386:;387:;388:;388:0;389:;390:;391:;391:0;392:;393:;394:;394:0;395:;3\
    96:;396:0;397:"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 111) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 111, RouteRow005Check j :=
  Scan326337.checkRow (w := 111) RouteRow005 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 116) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 111 := @Nat.sub_lt_sub_right j.val 116 5 h j.isLt
  let k : Fin 111 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 1) := singleRoutes% "398:;399:;400:;399:0;400:0;401:;402:;403:;\
    404:;405:;406:;405:0;406:0;407:;408:;409:;410:;411:;412:;412:0;413:;414:;415:;416:;417:;41\
    8:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;433:;434:;435:;43\
    6:;437:;438:;439:;440:;441:;442:;415:0;416:0;419:0;420:0;417:0;418:0;421:0;422:0;423:0;424\
    :0;425:0;427:0;426:0;428:0;429:0;430:0;432:0;431:0;433:0;434:0;435:0;436:0;437:0;439:0;438\
    :0;440:0;441:0;442:0;443:;444:;444:0;445:;446:;446:0;447:;448:;449:;449:0;450:;451:;451:0;\
    452:;453:;453:0;454:;455:;456:;456:0;457:;458:;459:;459:0;460:;461:;462:;462:0;463:;464:;4\
    64:0;465:"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 110) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 110, RouteRow006Check j :=
  Scan326337.checkRow (w := 110) RouteRow006 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 116) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 110 := @Nat.sub_lt_sub_right j.val 116 6 h j.isLt
  let k : Fin 110 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 1) := singleRoutes% "466:;467:;468:;469:;470:;471:;472:;473:;47\
    4:;475:;476:;477:;478:;479:;480:;481:;482:;483:;484:;485:;486:;487:;488:;489:;490:;491:;49\
    2:;493:;494:;495:;496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;506:;507:;508:;509:;51\
    0:;511:;512:;513:;514:;515:;516:;517:;518:;519:;520:;521:;522:;523:;524:;525:;526:;527:;52\
    8:;529:;530:;531:;532:;533:;534:;535:;536:;537:;538:;539:;540:;541:;542:;543:;544:;545:;54\
    6:;547:;548:;549:;550:;551:;552:;553:;554:;555:;556:;557:;558:;559:;560:;561:;562:;563:;56\
    4:;565:;566:;567:;568:;569:;570:;571:;572:;573:;574:"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 109) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 109, RouteRow007Check j :=
  Scan326337.checkRow (w := 109) RouteRow007 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 116) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 109 := @Nat.sub_lt_sub_right j.val 116 7 h j.isLt
  let k : Fin 109 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 1) := singleRoutes% "575:;576:;577:;578:;579:;580:;581:;582:;58\
    3:;584:;585:;586:;587:;588:;589:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;60\
    1:;602:;603:;604:;605:;606:;607:;608:;609:;610:;611:;612:;613:;614:;615:;616:;617:;618:;61\
    9:;620:;621:;622:;623:;624:;625:;626:;627:;628:;629:;630:;631:;632:;633:;634:;635:;636:;63\
    7:;638:;639:;640:;641:;642:;643:;644:;645:;646:;647:;648:;649:;650:;651:;652:;653:;654:;65\
    5:;656:;657:;658:;659:;660:;661:;662:;663:;664:;665:;666:;667:;668:;669:;670:;671:;672:;67\
    3:;674:;675:;676:;677:;678:;679:;680:;681:;682:"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 108) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 108, RouteRow008Check j :=
  Scan326337.checkRow (w := 108) RouteRow008 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 116) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 108 := @Nat.sub_lt_sub_right j.val 116 8 h j.isLt
  let k : Fin 108 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 1) := singleRoutes% "466:0;467:0;470:0;471:0;472:0;473:0;476:0;477:\
    0;474:0;475:0;478:0;479:0;480:0;481:0;482:0;484:0;483:0;485:0;486:0;515:0;516:0;519:0;520:0;51\
    7:0;518:0;521:0;522:0;523:0;524:0;525:0;527:0;526:0;528:0;529:0;530:0;532:0;531:0;533:0;534:0;\
    535:0;536:0;537:0;539:0;538:0;540:0;541:0;542:0;487:0;488:0;491:0;492:0;489:0;490:0;493:0;494:\
    0;495:0;496:0;497:0;499:0;498:0;500:0;501:0;502:0;504:0;503:0;505:0;506:0;507:0;508:0;509:0;51\
    1:0;510:0;512:0;513:0;514:0;543:0;545:0;544:0;546:0;548:0;547:0;549:0;550:0;552:0;551:0;553:0;\
    555:0;554:0;556:0;558:0;557:0;559:0;560:0;562:0;561:0;563:0;564:0;566:0;565:0;567:0;568:0;570:\
    0;569:0;571:0;573:0;572:0;574:0"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 107) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 107, RouteRow009Check j :=
  Scan326337.checkRow (w := 107) RouteRow009 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 116) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 107 := @Nat.sub_lt_sub_right j.val 116 9 h j.isLt
  let k : Fin 107 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 1) := singleRoutes% "575:0;578:0;579:0;580:0;581:0;584:0;585:0;582:\
    0;583:0;586:0;587:0;588:0;589:0;590:0;592:0;591:0;593:0;594:0;623:0;624:0;627:0;628:0;625:0;62\
    6:0;629:0;630:0;631:0;632:0;633:0;635:0;634:0;636:0;637:0;638:0;640:0;639:0;641:0;642:0;643:0;\
    644:0;645:0;647:0;646:0;648:0;649:0;650:0;595:0;596:0;599:0;600:0;597:0;598:0;601:0;602:0;603:\
    0;604:0;605:0;607:0;606:0;608:0;609:0;610:0;612:0;611:0;613:0;614:0;615:0;616:0;617:0;619:0;61\
    8:0;620:0;621:0;622:0;651:0;653:0;652:0;654:0;656:0;655:0;657:0;658:0;660:0;659:0;661:0;663:0;\
    662:0;664:0;666:0;665:0;667:0;668:0;670:0;669:0;671:0;672:0;674:0;673:0;675:0;676:0;678:0;677:\
    0;679:0;681:0;680:0;682:0"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 106) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 106, RouteRow010Check j :=
  Scan326337.checkRow (w := 106) RouteRow010 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 116) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 106 := @Nat.sub_lt_sub_right j.val 116 10 h j.isLt
  let k : Fin 106 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 1) := singleRoutes% "683:;684:;685:;686:;687:;688:;687:0;688:0;\
    689:;690:;691:;692:;693:;694:;694:0;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:\
    \x3b706:;707:;708:;709:;710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;7\
    23:;724:;697:0;698:0;701:0;702:0;699:0;700:0;703:0;704:0;705:0;706:0;707:0;709:0;708:0;710\
    :0;711:0;712:0;714:0;713:0;715:0;716:0;717:0;718:0;719:0;721:0;720:0;722:0;723:0;724:0;725\
    :;726:;726:0;727:;728:;728:0;729:;730:;731:;731:0;732:;733:;733:0;734:;735:;735:0;736:;737\
    :;738:;738:0;739:;740:;741:;741:0;742:;743:;744:;744:0;745:;746:;746:0;747:"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 105) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 105, RouteRow011Check j :=
  Scan326337.checkRow (w := 105) RouteRow011 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 116) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 105 := @Nat.sub_lt_sub_right j.val 116 11 h j.isLt
  let k : Fin 105 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 1) := singleRoutes% "748:;749:;750:;751:;752:;751:0;752:0;753:;\
    754:;755:;756:;757:;758:;758:0;759:;760:;761:;762:;763:;764:;765:;766:;767:;768:;769:;770:\
    \x3b771:;772:;773:;774:;775:;776:;777:;778:;779:;780:;781:;782:;783:;784:;785:;786:;787:;7\
    88:;761:0;762:0;765:0;766:0;763:0;764:0;767:0;768:0;769:0;770:0;771:0;773:0;772:0;774:0;77\
    5:0;776:0;778:0;777:0;779:0;780:0;781:0;782:0;783:0;785:0;784:0;786:0;787:0;788:0;789:;790\
    :;790:0;791:;792:;792:0;793:;794:;795:;795:0;796:;797:;797:0;798:;799:;799:0;800:;801:;802\
    :;802:0;803:;804:;805:;805:0;806:;807:;808:;808:0;809:;810:;810:0;811:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 104) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 104, RouteRow012Check j :=
  Scan326337.checkRow (w := 104) RouteRow012 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 116) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 104 := @Nat.sub_lt_sub_right j.val 116 12 h j.isLt
  let k : Fin 104 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 1) := singleRoutes% "812:;813:;814:;815:;814:0;815:0;816:;817:;\
    818:;819:;820:;821:;821:0;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:\
    \x3b835:;836:;837:;838:;839:;840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;8\
    24:0;825:0;828:0;829:0;826:0;827:0;830:0;831:0;832:0;833:0;834:0;836:0;835:0;837:0;838:0;8\
    39:0;841:0;840:0;842:0;843:0;844:0;845:0;846:0;848:0;847:0;849:0;850:0;851:0;852:;853:;853\
    :0;854:;855:;855:0;856:;857:;858:;858:0;859:;860:;860:0;861:;862:;862:0;863:;864:;865:;865\
    :0;866:;867:;868:;868:0;869:;870:;871:;871:0;872:;873:;873:0;874:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 103) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 103, RouteRow013Check j :=
  Scan326337.checkRow (w := 103) RouteRow013 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 116) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 103 := @Nat.sub_lt_sub_right j.val 116 13 h j.isLt
  let k : Fin 103 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 1) := singleRoutes% "875:;876:;877:;876:0;877:0;878:;879:;880:;\
    881:;882:;883:;883:0;884:;885:;886:;887:;888:;889:;890:;891:;892:;893:;894:;895:;896:;897:\
    \x3b898:;899:;900:;901:;902:;903:;904:;905:;906:;907:;908:;909:;910:;911:;912:;913:;886:0;\
    887:0;890:0;891:0;888:0;889:0;892:0;893:0;894:0;895:0;896:0;898:0;897:0;899:0;900:0;901:0;\
    903:0;902:0;904:0;905:0;906:0;907:0;908:0;910:0;909:0;911:0;912:0;913:0;914:;915:;915:0;91\
    6:;917:;917:0;918:;919:;920:;920:0;921:;922:;922:0;923:;924:;924:0;925:;926:;927:;927:0;92\
    8:;929:;930:;930:0;931:;932:;933:;933:0;934:;935:;935:0;936:"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 102) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 102, RouteRow014Check j :=
  Scan326337.checkRow (w := 102) RouteRow014 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 116) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 102 := @Nat.sub_lt_sub_right j.val 116 14 h j.isLt
  let k : Fin 102 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 1) := singleRoutes% "937:;938:;939:;940:;941:;942:;943:;944:;94\
    5:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;956:;957:;958:;959:;960:;961:;962:;96\
    3:;964:;965:;966:;967:;968:;969:;970:;971:;972:;973:;974:;975:;976:;977:;978:;979:;980:;98\
    1:;982:;983:;984:;985:;986:;987:;988:;989:;990:;991:;992:;993:;994:;995:;996:;997:;998:;99\
    9:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;101\
    4:;1015:;1016:;1017:;1018:;1019:;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;102\
    9:;1030:;1031:;1032:;1033:;1034:;1035:;1036:;1037:"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 101) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 101, RouteRow015Check j :=
  Scan326337.checkRow (w := 101) RouteRow015 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 116) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 101 := @Nat.sub_lt_sub_right j.val 116 15 h j.isLt
  let k : Fin 101 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 1) := singleRoutes% "1038:;1039:;1040:;1041:;1042:;1043:;1044:;1045\
    :;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;1056:;1057:;1058:;1059:;1060:;10\
    61:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071:;1072:;1073:;1074:;1075:;1076:;\
    1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1087:;1088:;1089:;1090:;1091:;1092\
    :;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102:;1103:;1104:;1105:;1106:;1107:;11\
    08:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;1117:;1118:;1119:;1120:;1121:;1122:;1123:;\
    1124:;1125:;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;1136:;1137:"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 100) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 100, RouteRow016Check j :=
  Scan326337.checkRow (w := 100) RouteRow016 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 116) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 100 := @Nat.sub_lt_sub_right j.val 116 16 h j.isLt
  let k : Fin 100 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 1) := singleRoutes% "937:0;938:0;941:0;942:0;943:0;944:0;945:0;\
    947:0;946:0;948:0;949:0;978:0;979:0;982:0;983:0;980:0;981:0;984:0;985:0;986:0;987:0;988:0;\
    990:0;989:0;991:0;992:0;993:0;995:0;994:0;996:0;997:0;998:0;999:0;1000:0;1002:0;1001:0;100\
    3:0;1004:0;1005:0;950:0;951:0;954:0;955:0;952:0;953:0;956:0;957:0;958:0;959:0;960:0;962:0;\
    961:0;963:0;964:0;965:0;967:0;966:0;968:0;969:0;970:0;971:0;972:0;974:0;973:0;975:0;976:0;\
    977:0;1006:0;1008:0;1007:0;1009:0;1011:0;1010:0;1012:0;1013:0;1015:0;1014:0;1016:0;1018:0;\
    1017:0;1019:0;1021:0;1020:0;1022:0;1023:0;1025:0;1024:0;1026:0;1027:0;1029:0;1028:0;1030:0\
    \x3b1031:0;1033:0;1032:0;1034:0;1036:0;1035:0;1037:0"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 99) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 99, RouteRow017Check j :=
  Scan326337.checkRow (w := 99) RouteRow017 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 116) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 99 := @Nat.sub_lt_sub_right j.val 116 17 h j.isLt
  let k : Fin 99 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 1) := singleRoutes% "1038:0;1041:0;1042:0;1043:0;1044:0;1045:0;\
    1047:0;1046:0;1048:0;1049:0;1078:0;1079:0;1082:0;1083:0;1080:0;1081:0;1084:0;1085:0;1086:0\
    \x3b1087:0;1088:0;1090:0;1089:0;1091:0;1092:0;1093:0;1095:0;1094:0;1096:0;1097:0;1098:0;10\
    99:0;1100:0;1102:0;1101:0;1103:0;1104:0;1105:0;1050:0;1051:0;1054:0;1055:0;1052:0;1053:0;1\
    056:0;1057:0;1058:0;1059:0;1060:0;1062:0;1061:0;1063:0;1064:0;1065:0;1067:0;1066:0;1068:0;\
    1069:0;1070:0;1071:0;1072:0;1074:0;1073:0;1075:0;1076:0;1077:0;1106:0;1108:0;1107:0;1109:0\
    \x3b1111:0;1110:0;1112:0;1113:0;1115:0;1114:0;1116:0;1118:0;1117:0;1119:0;1121:0;1120:0;11\
    22:0;1123:0;1125:0;1124:0;1126:0;1127:0;1129:0;1128:0;1130:0;1131:0;1133:0;1132:0;1134:0;1\
    136:0;1135:0;1137:0"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 98) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 98, RouteRow018Check j :=
  Scan326337.checkRow (w := 98) RouteRow018 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 116) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 98 := @Nat.sub_lt_sub_right j.val 116 18 h j.isLt
  let k : Fin 98 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 1) := singleRoutes% "1138:;1139:;1140:;1141:;1142:;1143:;1143:0;114\
    4:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;1153:;1154:;1155:;1156:;1157:;1158:;1159:;1\
    160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;1172:;1173:;1146:0;1147\
    :0;1150:0;1151:0;1148:0;1149:0;1152:0;1153:0;1154:0;1155:0;1156:0;1158:0;1157:0;1159:0;1160:0;\
    1161:0;1163:0;1162:0;1164:0;1165:0;1166:0;1167:0;1168:0;1170:0;1169:0;1171:0;1172:0;1173:0;117\
    4:;1175:;1175:0;1176:;1177:;1177:0;1178:;1179:;1180:;1180:0;1181:;1182:;1182:0;1183:;1184:;118\
    4:0;1185:;1186:;1187:;1187:0;1188:;1189:;1190:;1190:0;1191:;1192:;1193:;1193:0;1194:;1195:;119\
    5:0;1196:"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 97) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 97, RouteRow019Check j :=
  Scan326337.checkRow (w := 97) RouteRow019 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 116) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 97 := @Nat.sub_lt_sub_right j.val 116 19 h j.isLt
  let k : Fin 97 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 1) := singleRoutes% "1197:;1198:;1199:;1200:;1201:;1201:0;1202:\
    \x3b1203:;1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;1214:;1215:;1216:;12\
    17:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225:;1226:;1227:;1228:;1229:;1230:;1231:;12\
    04:0;1205:0;1208:0;1209:0;1206:0;1207:0;1210:0;1211:0;1212:0;1213:0;1214:0;1216:0;1215:0;1\
    217:0;1218:0;1219:0;1221:0;1220:0;1222:0;1223:0;1224:0;1225:0;1226:0;1228:0;1227:0;1229:0;\
    1230:0;1231:0;1232:;1233:;1233:0;1234:;1235:;1235:0;1236:;1237:;1238:;1238:0;1239:;1240:;1\
    240:0;1241:;1242:;1242:0;1243:;1244:;1245:;1245:0;1246:;1247:;1248:;1248:0;1249:;1250:;125\
    1:;1251:0;1252:;1253:;1253:0;1254:"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 96) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 96, RouteRow020Check j :=
  Scan326337.checkRow (w := 96) RouteRow020 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 116) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 96 := @Nat.sub_lt_sub_right j.val 116 20 h j.isLt
  let k : Fin 96 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 1) := singleRoutes% "1255:;1256:;1257:;1258:;1258:0;1259:;1260:;126\
    1:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;1270:;1271:;1272:;1273:;1274:;1275:;1276:;1\
    277:;1278:;1279:;1280:;1281:;1282:;1283:;1284:;1285:;1286:;1287:;1288:;1261:0;1262:0;1265:0;12\
    66:0;1263:0;1264:0;1267:0;1268:0;1269:0;1270:0;1271:0;1273:0;1272:0;1274:0;1275:0;1276:0;1278:\
    0;1277:0;1279:0;1280:0;1281:0;1282:0;1283:0;1285:0;1284:0;1286:0;1287:0;1288:0;1289:;1290:;129\
    0:0;1291:;1292:;1292:0;1293:;1294:;1295:;1295:0;1296:;1297:;1297:0;1298:;1299:;1299:0;1300:;13\
    01:;1302:;1302:0;1303:;1304:;1305:;1305:0;1306:;1307:;1308:;1308:0;1309:;1310:;1310:0;1311:"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 95) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 95, RouteRow021Check j :=
  Scan326337.checkRow (w := 95) RouteRow021 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 116) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 95 := @Nat.sub_lt_sub_right j.val 116 21 h j.isLt
  let k : Fin 95 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 1) := singleRoutes% "1312:;1313:;1314:;1314:0;1315:;1316:;1317:;131\
    8:;1319:;1320:;1321:;1322:;1323:;1324:;1325:;1326:;1327:;1328:;1329:;1330:;1331:;1332:;1333:;1\
    334:;1335:;1336:;1337:;1338:;1339:;1340:;1341:;1342:;1343:;1344:;1317:0;1318:0;1321:0;1322:0;1\
    319:0;1320:0;1323:0;1324:0;1325:0;1326:0;1327:0;1329:0;1328:0;1330:0;1331:0;1332:0;1334:0;1333\
    :0;1335:0;1336:0;1337:0;1338:0;1339:0;1341:0;1340:0;1342:0;1343:0;1344:0;1345:;1346:;1346:0;13\
    47:;1348:;1348:0;1349:;1350:;1351:;1351:0;1352:;1353:;1353:0;1354:;1355:;1355:0;1356:;1357:;13\
    58:;1358:0;1359:;1360:;1361:;1361:0;1362:;1363:;1364:;1364:0;1365:;1366:;1366:0;1367:"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 94) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 94, RouteRow022Check j :=
  Scan326337.checkRow (w := 94) RouteRow022 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 116) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 94 := @Nat.sub_lt_sub_right j.val 116 22 h j.isLt
  let k : Fin 94 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 1) := singleRoutes% "1368:;1369:;1369:0;1370:;1371:;1372:;1373:;137\
    4:;1375:;1376:;1377:;1378:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1\
    390:;1391:;1392:;1393:;1394:;1395:;1396:;1397:;1398:;1399:;1372:0;1373:0;1376:0;1377:0;1374:0;\
    1375:0;1378:0;1379:0;1380:0;1381:0;1382:0;1384:0;1383:0;1385:0;1386:0;1387:0;1389:0;1388:0;139\
    0:0;1391:0;1392:0;1393:0;1394:0;1396:0;1395:0;1397:0;1398:0;1399:0;1400:;1401:;1401:0;1402:;14\
    03:;1403:0;1404:;1405:;1406:;1406:0;1407:;1408:;1408:0;1409:;1410:;1410:0;1411:;1412:;1413:;14\
    13:0;1414:;1415:;1416:;1416:0;1417:;1418:;1419:;1419:0;1420:;1421:;1421:0;1422:"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 93) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 93, RouteRow023Check j :=
  Scan326337.checkRow (w := 93) RouteRow023 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 116) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 93 := @Nat.sub_lt_sub_right j.val 116 23 h j.isLt
  let k : Fin 93 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 1) := singleRoutes% "1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430\
    :;1431:;1432:;1433:;1434:;1435:;1436:;1437:;1438:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;14\
    46:;1447:;1448:;1449:;1450:;1451:;1452:;1453:;1454:;1455:;1456:;1457:;1458:;1459:;1460:;1461:;\
    1462:;1463:;1464:;1465:;1466:;1467:;1468:;1469:;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477\
    :;1478:;1479:;1480:;1481:;1482:;1483:;1484:;1485:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;14\
    93:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;1501:;1502:;1503:;1504:;1505:;1506:;1507:;1508:;\
    1509:;1510:;1511:;1512:;1513:;1514:"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 92) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 92, RouteRow024Check j :=
  Scan326337.checkRow (w := 92) RouteRow024 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 116) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 92 := @Nat.sub_lt_sub_right j.val 116 24 h j.isLt
  let k : Fin 92 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 1) := singleRoutes% "1423:0;1425:0;1426:0;1455:0;1456:0;1459:0;\
    1460:0;1457:0;1458:0;1461:0;1462:0;1463:0;1464:0;1465:0;1467:0;1466:0;1468:0;1469:0;1470:0\
    \x3b1472:0;1471:0;1473:0;1474:0;1475:0;1476:0;1477:0;1479:0;1478:0;1480:0;1481:0;1482:0;14\
    27:0;1428:0;1431:0;1432:0;1429:0;1430:0;1433:0;1434:0;1435:0;1436:0;1437:0;1439:0;1438:0;1\
    440:0;1441:0;1442:0;1444:0;1443:0;1445:0;1446:0;1447:0;1448:0;1449:0;1451:0;1450:0;1452:0;\
    1453:0;1454:0;1483:0;1485:0;1484:0;1486:0;1488:0;1487:0;1489:0;1490:0;1492:0;1491:0;1493:0\
    \x3b1495:0;1494:0;1496:0;1498:0;1497:0;1499:0;1500:0;1502:0;1501:0;1503:0;1504:0;1506:0;15\
    05:0;1507:0;1508:0;1510:0;1509:0;1511:0;1513:0;1512:0;1514:0"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 91) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 91, RouteRow025Check j :=
  Scan326337.checkRow (w := 91) RouteRow025 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 116) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 91 := @Nat.sub_lt_sub_right j.val 116 25 h j.isLt
  let k : Fin 91 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 1) := singleRoutes% "1515:;1516:;1517:;1518:;1519:;1520:;1521:;1522\
    :;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;1532:;1533:;1534:;1535:;1536:;1537:;15\
    38:;1539:;1540:;1541:;1542:;1543:;1544:;1517:0;1518:0;1521:0;1522:0;1519:0;1520:0;1523:0;1524:\
    0;1525:0;1526:0;1527:0;1529:0;1528:0;1530:0;1531:0;1532:0;1534:0;1533:0;1535:0;1536:0;1537:0;1\
    538:0;1539:0;1541:0;1540:0;1542:0;1543:0;1544:0;1545:;1546:;1546:0;1547:;1548:;1548:0;1549:;15\
    50:;1551:;1551:0;1552:;1553:;1553:0;1554:;1555:;1555:0;1556:;1557:;1558:;1558:0;1559:;1560:;15\
    61:;1561:0;1562:;1563:;1564:;1564:0;1565:;1566:;1566:0;1567:"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 90) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 90, RouteRow026Check j :=
  Scan326337.checkRow (w := 90) RouteRow026 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 116) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 90 := @Nat.sub_lt_sub_right j.val 116 26 h j.isLt
  let k : Fin 90 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 1) := singleRoutes% "1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575\
    :;1576:;1577:;1578:;1579:;1580:;1581:;1582:;1583:;1584:;1585:;1586:;1587:;1588:;1589:;1590:;15\
    91:;1592:;1593:;1594:;1595:;1596:;1569:0;1570:0;1573:0;1574:0;1571:0;1572:0;1575:0;1576:0;1577\
    :0;1578:0;1579:0;1581:0;1580:0;1582:0;1583:0;1584:0;1586:0;1585:0;1587:0;1588:0;1589:0;1590:0;\
    1591:0;1593:0;1592:0;1594:0;1595:0;1596:0;1597:;1598:;1598:0;1599:;1600:;1600:0;1601:;1602:;16\
    03:;1603:0;1604:;1605:;1605:0;1606:;1607:;1607:0;1608:;1609:;1610:;1610:0;1611:;1612:;1613:;16\
    13:0;1614:;1615:;1616:;1616:0;1617:;1618:;1618:0;1619:"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 89) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 89, RouteRow027Check j :=
  Scan326337.checkRow (w := 89) RouteRow027 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 116) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 89 := @Nat.sub_lt_sub_right j.val 116 27 h j.isLt
  let k : Fin 89 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 1) := singleRoutes% "1620:;1621:;1622:;1623:;1624:;1625:;1626:;1627\
    :;1628:;1629:;1630:;1631:;1632:;1633:;1634:;1635:;1636:;1637:;1638:;1639:;1640:;1641:;1642:;16\
    43:;1644:;1645:;1646:;1647:;1648:;1649:;1650:;1651:;1652:;1653:;1654:;1655:;1656:;1657:;1658:;\
    1659:;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674\
    :;1675:;1676:;1677:;1678:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;1686:;1687:;1688:;1689:;16\
    90:;1691:;1692:;1693:;1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:;1703:;1704:;1705:;\
    1706:;1707:"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 88) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 88, RouteRow028Check j :=
  Scan326337.checkRow (w := 88) RouteRow028 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 116) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 88 := @Nat.sub_lt_sub_right j.val 116 28 h j.isLt
  let k : Fin 88 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 1) := singleRoutes% "1708:;1709:;1710:;1711:;1712:;1713:;1714:;1715\
    :;1716:;1717:;1718:;1719:;1720:;1721:;1722:;1723:;1724:;1725:;1726:;1727:;1728:;1729:;1730:;17\
    31:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739:;1740:;1741:;1742:;1743:;1744:;1745:;1746:;\
    1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754:;1755:;1756:;1757:;1758:;1759:;1760:;1761:;1762\
    :;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;1771:;1772:;1773:;1774:;1775:;1776:;1777:;17\
    78:;1779:;1780:;1781:;1782:;1783:;1784:;1785:;1786:;1787:;1788:;1789:;1790:;1791:;1792:;1793:;\
    1794:"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 87) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 87, RouteRow029Check j :=
  Scan326337.checkRow (w := 87) RouteRow029 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 116) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 87 := @Nat.sub_lt_sub_right j.val 116 29 h j.isLt
  let k : Fin 87 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 1) := singleRoutes% "1795:;1796:;1797:;1798:;1799:;1800:;1801:;1802\
    :;1803:;1804:;1805:;1806:;1807:;1808:;1809:;1810:;1811:;1812:;1813:;1814:;1815:;1816:;1817:;18\
    18:;1819:;1820:;1821:;1822:;1823:;1824:;1825:;1826:;1827:;1828:;1829:;1830:;1831:;1832:;1833:;\
    1834:;1835:;1836:;1837:;1838:;1839:;1840:;1841:;1842:;1843:;1844:;1845:;1846:;1847:;1848:;1849\
    :;1850:;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;1864:;18\
    65:;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;1879:;1880:"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 86) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 86, RouteRow030Check j :=
  Scan326337.checkRow (w := 86) RouteRow030 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 116) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 86 := @Nat.sub_lt_sub_right j.val 116 30 h j.isLt
  let k : Fin 86 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 1) := singleRoutes% "1881:;1882:;1883:;1884:;1885:;1886:;1887:;1888\
    :;1889:;1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897:;1898:;1899:;1900:;1901:;1902:;1903:;19\
    04:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;1913:;1914:;1915:;1916:;1917:;1918:;1919:;\
    1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;1929:;1930:;1931:;1932:;1933:;1934:;1935\
    :;1936:;1937:;1938:;1939:;1940:;1941:;1942:;1943:;1944:;1945:;1946:;1947:;1948:;1949:;1950:;19\
    51:;1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959:;1960:;1961:;1962:;1963:;1964:;1965:"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 85) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 85, RouteRow031Check j :=
  Scan326337.checkRow (w := 85) RouteRow031 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 116) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 85 := @Nat.sub_lt_sub_right j.val 116 31 h j.isLt
  let k : Fin 85 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 1) := singleRoutes% "1966:;1967:;1968:;1969:;1970:;1971:;1972:;1973\
    :;1974:;1975:;1976:;1977:;1978:;1979:;1980:;1981:;1982:;1983:;1984:;1985:;1986:;1987:;1988:;19\
    89:;1990:;1991:;1992:;1993:;1994:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;\
    2005:;2006:;2007:;2008:;2009:;2010:;2011:;2012:;2013:;2014:;2015:;2016:;2017:;2018:;2019:;2020\
    :;2021:;2022:;2023:;2024:;2025:;2026:;2027:;2028:;2029:;2030:;2031:;2032:;2033:;2034:;2035:;20\
    36:;2037:;2038:;2039:;2040:;2041:;2042:;2043:;2044:;2045:;2046:;2047:;2048:;2049:"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 84) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 84, RouteRow032Check j :=
  Scan326337.checkRow (w := 84) RouteRow032 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 116) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 84 := @Nat.sub_lt_sub_right j.val 116 32 h j.isLt
  let k : Fin 84 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 1) := singleRoutes% "2050:;2051:;2052:;2053:;2054:;2055:;2056:;2057\
    :;2058:;2059:;2060:;2061:;2062:;2063:;2064:;2065:;2066:;2067:;2068:;2069:;2070:;2071:;2072:;20\
    73:;2074:;2075:;2076:;2077:;2078:;2079:;2080:;2081:;2082:;2083:;2084:;2085:;2086:;2087:;2088:;\
    2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;2099:;2100:;2101:;2102:;2103:;2104\
    :;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;2114:;2115:;2116:;2117:;2118:;2119:;21\
    20:;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;2129:;2130:;2131:;2132:"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 83) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 83, RouteRow033Check j :=
  Scan326337.checkRow (w := 83) RouteRow033 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 116) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 83 := @Nat.sub_lt_sub_right j.val 116 33 h j.isLt
  let k : Fin 83 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 1) := singleRoutes% "2133:;2134:;2135:;2136:;2137:;2138:;2139:;2140\
    :;2141:;2142:;2143:;2144:;2145:;2146:;2147:;2148:;2149:;2150:;2151:;2152:;2153:;2154:;2155:;21\
    56:;2157:;2158:;2159:;2160:;2161:;2162:;2163:;2164:;2165:;2166:;2167:;2168:;2169:;2170:;2171:;\
    2172:;2173:;2174:;2175:;2176:;2177:;2178:;2179:;2180:;2181:;2182:;2183:;2184:;2185:;2186:;2187\
    :;2188:;2189:;2190:;2191:;2192:;2193:;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;2202:;22\
    03:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;2211:;2212:;2213:;2214:"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 82) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 82, RouteRow034Check j :=
  Scan326337.checkRow (w := 82) RouteRow034 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 116) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 82 := @Nat.sub_lt_sub_right j.val 116 34 h j.isLt
  let k : Fin 82 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 1) := singleRoutes% "2215:;2216:;2217:;2218:;2219:;2220:;2221:;2222\
    :;2223:;2224:;2225:;2226:;2227:;2228:;2229:;2230:;2231:;2232:;2233:;2234:;2235:;2236:;2237:;22\
    38:;2239:;2240:;2241:;2242:;2243:;2244:;2245:;2246:;2247:;2248:;2249:;2250:;2251:;2252:;2253:;\
    2254:;2255:;2256:;2257:;2258:;2259:;2260:;2261:;2262:;2263:;2264:;2265:;2266:;2267:;2268:;2269\
    :;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2277:;2278:;2279:;2280:;2281:;2282:;2283:;2284:;22\
    85:;2286:;2287:;2288:;2289:;2290:;2291:;2292:;2293:;2294:;2295:"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 81) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 81, RouteRow035Check j :=
  Scan326337.checkRow (w := 81) RouteRow035 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 116) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 81 := @Nat.sub_lt_sub_right j.val 116 35 h j.isLt
  let k : Fin 81 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 1) := singleRoutes% "2296:;2297:;2298:;2299:;2300:;2301:;2302:;2303\
    :;2304:;2305:;2306:;2307:;2308:;2309:;2310:;2311:;2312:;2313:;2314:;2315:;2316:;2317:;2318:;23\
    19:;2320:;2321:;2322:;2323:;2324:;2325:;2326:;2327:;2328:;2329:;2330:;2331:;2332:;2333:;2334:;\
    2335:;2336:;2337:;2338:;2339:;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2347:;2348:;2349:;2350\
    :;2351:;2352:;2353:;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;2362:;2363:;2364:;2365:;23\
    66:;2367:;2368:;2369:;2370:;2371:;2372:;2373:;2374:;2375:"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 80) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 80, RouteRow036Check j :=
  Scan326337.checkRow (w := 80) RouteRow036 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 116) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 80 := @Nat.sub_lt_sub_right j.val 116 36 h j.isLt
  let k : Fin 80 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 1) := singleRoutes% "2376:;2377:;2378:;2379:;2380:;2381:;2382:;2383\
    :;2384:;2385:;2386:;2387:;2388:;2389:;2390:;2391:;2392:;2393:;2394:;2395:;2396:;2397:;2398:;23\
    99:;2400:;2401:;2402:;2403:;2404:;2405:;2406:;2407:;2408:;2409:;2410:;2411:;2412:;2413:;2414:;\
    2415:;2416:;2417:;2418:;2419:;2420:;2421:;2422:;2423:;2424:;2425:;2426:;2427:;2428:;2429:;2430\
    :;2431:;2432:;2433:;2434:;2435:;2436:;2437:;2438:;2439:;2440:;2441:;2442:;2443:;2444:;2445:;24\
    46:;2447:;2448:;2449:;2450:;2451:;2452:;2453:;2454:"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 79) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 79, RouteRow037Check j :=
  Scan326337.checkRow (w := 79) RouteRow037 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 116) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 79 := @Nat.sub_lt_sub_right j.val 116 37 h j.isLt
  let k : Fin 79 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 1) := singleRoutes% "2455:;2456:;2457:;2458:;2459:;2460:;2461:;2462\
    :;2463:;2464:;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473:;2474:;2475:;2476:;2477:;24\
    78:;2479:;2480:;2481:;2482:;2483:;2484:;2485:;2486:;2487:;2488:;2489:;2490:;2491:;2492:;2493:;\
    2494:;2495:;2496:;2497:;2498:;2499:;2500:;2501:;2502:;2503:;2504:;2505:;2506:;2507:;2508:;2509\
    :;2510:;2511:;2512:;2513:;2514:;2515:;2516:;2517:;2518:;2519:;2520:;2521:;2522:;2523:;2524:;25\
    25:;2526:;2527:;2528:;2529:;2530:;2531:;2532:"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 78) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 78, RouteRow038Check j :=
  Scan326337.checkRow (w := 78) RouteRow038 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 116) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 78 := @Nat.sub_lt_sub_right j.val 116 38 h j.isLt
  let k : Fin 78 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 1) := singleRoutes% "2533:;2534:;2535:;2536:;2537:;2538:;2539:;2540\
    :;2541:;2542:;2543:;2544:;2545:;2546:;2547:;2548:;2549:;2550:;2551:;2552:;2553:;2554:;2555:;25\
    56:;2557:;2558:;2559:;2560:;2561:;2562:;2563:;2564:;2565:;2566:;2567:;2568:;2569:;2570:;2571:;\
    2572:;2573:;2574:;2575:;2576:;2577:;2578:;2579:;2580:;2581:;2582:;2583:;2584:;2585:;2586:;2587\
    :;2588:;2589:;2590:;2591:;2592:;2593:;2594:;2595:;2596:;2597:;2598:;2599:;2600:;2601:;2602:;26\
    03:;2604:;2605:;2606:;2607:;2608:;2609:"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 77) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 77, RouteRow039Check j :=
  Scan326337.checkRow (w := 77) RouteRow039 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 116) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 77 := @Nat.sub_lt_sub_right j.val 116 39 h j.isLt
  let k : Fin 77 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 1) := singleRoutes% "2610:;2611:;2612:;2613:;2614:;2615:;2616:;2617\
    :;2618:;2619:;2620:;2621:;2622:;2623:;2624:;2625:;2626:;2627:;2628:;2629:;2630:;2631:;2632:;26\
    33:;2634:;2635:;2636:;2637:;2638:;2639:;2640:;2641:;2642:;2643:;2644:;2645:;2646:;2647:;2648:;\
    2649:;2650:;2651:;2652:;2653:;2654:;2655:;2656:;2657:;2658:;2659:;2660:;2661:;2662:;2663:;2664\
    :;2665:;2666:;2667:;2668:;2669:;2670:;2671:;2672:;2673:;2674:;2675:;2676:;2677:;2678:;2679:;26\
    80:;2681:;2682:;2683:;2684:;2685:"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 76) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 76, RouteRow040Check j :=
  Scan326337.checkRow (w := 76) RouteRow040 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow040Valid (j : Fin 116) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 76 := @Nat.sub_lt_sub_right j.val 116 40 h j.isLt
  let k : Fin 76 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 40, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 1) := singleRoutes% "2686:;2687:;2688:;2689:;2690:;2691:;2692:;2693\
    :;2694:;2695:;2696:;2697:;2698:;2699:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707:;2708:;27\
    09:;2710:;2711:;2712:;2713:;2714:;2715:;2716:;2717:;2718:;2719:;2720:;2721:;2722:;2723:;2724:;\
    2725:;2726:;2727:;2728:;2729:;2730:;2731:;2732:;2733:;2734:;2735:;2736:;2737:;2738:;2739:;2740\
    :;2741:;2742:;2743:;2744:;2745:;2746:;2747:;2748:;2749:;2750:;2751:;2752:;2753:;2754:;2755:;27\
    56:;2757:;2758:;2759:;2760:"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 75) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 75, RouteRow041Check j :=
  Scan326337.checkRow (w := 75) RouteRow041 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 116) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 75 := @Nat.sub_lt_sub_right j.val 116 41 h j.isLt
  let k : Fin 75 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

/-- The flag-action routes for row index 042. -/
def RouteRow042 : Array (Route 1) := singleRoutes% "2761:;2762:;2763:;2764:;2765:;2766:;2767:;2768\
    :;2769:;2770:;2771:;2772:;2773:;2774:;2775:;2776:;2777:;2778:;2779:;2780:;2781:;2782:;2783:;27\
    84:;2785:;2786:;2787:;2788:;2789:;2790:;2791:;2792:;2793:;2794:;2795:;2796:;2797:;2798:;2799:;\
    2800:;2801:;2802:;2803:;2804:;2805:;2806:;2807:;2808:;2809:;2810:;2811:;2812:;2813:;2814:;2815\
    :;2816:;2817:;2818:;2819:;2820:;2821:;2822:;2823:;2824:;2825:;2826:;2827:;2828:;2829:;2830:;28\
    31:;2832:;2833:;2834:"

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 74) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 74, RouteRow042Check j :=
  Scan326337.checkRow (w := 74) RouteRow042 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow042Valid (j : Fin 116) (h : 42 ≤ j.val) :
    let route := (RouteRow042[j.val - 42]?).getD default
    gluing (present := flagsPresent) (blockIndex 42, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 42 < 74 := @Nat.sub_lt_sub_right j.val 116 42 h j.isLt
  let k : Fin 74 := ⟨j.val - 42, hj⟩
  have he : 42 + (j.val - 42) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow042OK k
  unfold RouteRow042Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 42, j) hk

/-- The flag-action routes for row index 043. -/
def RouteRow043 : Array (Route 1) := singleRoutes% "2835:;2836:;2837:;2838:;2839:;2840:;2841:;2842\
    :;2843:;2844:;2845:;2846:;2847:;2848:;2849:;2850:;2851:;2852:;2853:;2854:;2855:;2856:;2857:;28\
    58:;2859:;2860:;2861:;2862:;2863:;2864:;2865:;2866:;2867:;2868:;2869:;2870:;2871:;2872:;2873:;\
    2874:;2875:;2876:;2877:;2878:;2879:;2880:;2881:;2882:;2883:;2884:;2885:;2886:;2887:;2888:;2889\
    :;2890:;2891:;2892:;2893:;2894:;2895:;2896:;2897:;2898:;2899:;2900:;2901:;2902:;2903:;2904:;29\
    05:;2906:;2907:"

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 73) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 73, RouteRow043Check j :=
  Scan326337.checkRow (w := 73) RouteRow043 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow043Valid (j : Fin 116) (h : 43 ≤ j.val) :
    let route := (RouteRow043[j.val - 43]?).getD default
    gluing (present := flagsPresent) (blockIndex 43, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 43 < 73 := @Nat.sub_lt_sub_right j.val 116 43 h j.isLt
  let k : Fin 73 := ⟨j.val - 43, hj⟩
  have he : 43 + (j.val - 43) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow043OK k
  unfold RouteRow043Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 43, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 1) := singleRoutes% "2908:;2909:;2910:;2911:;2912:;2913:;2914:;2915\
    :;2916:;2917:;2918:;2919:;2920:;2921:;2922:;2923:;2924:;2925:;2926:;2927:;2928:;2929:;2930:;29\
    31:;2932:;2933:;2934:;2935:;2936:;2937:;2938:;2939:;2940:;2941:;2942:;2943:;2944:;2945:;2946:;\
    2947:;2948:;2949:;2950:;2951:;2952:;2953:;2954:;2955:;2956:;2957:;2958:;2959:;2960:;2961:;2962\
    :;2963:;2964:;2965:;2966:;2967:;2968:;2969:;2970:;2971:;2972:;2973:;2974:;2975:;2976:;2977:;29\
    78:;2979:"

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 72) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 72, RouteRow044Check j :=
  Scan326337.checkRow (w := 72) RouteRow044 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow044Valid (j : Fin 116) (h : 44 ≤ j.val) :
    let route := (RouteRow044[j.val - 44]?).getD default
    gluing (present := flagsPresent) (blockIndex 44, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 44 < 72 := @Nat.sub_lt_sub_right j.val 116 44 h j.isLt
  let k : Fin 72 := ⟨j.val - 44, hj⟩
  have he : 44 + (j.val - 44) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow044OK k
  unfold RouteRow044Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 44, j) hk

/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 1) := singleRoutes% "2980:;2981:;2982:;2983:;2984:;2985:;2986:;2987\
    :;2988:;2989:;2990:;2991:;2992:;2993:;2994:;2995:;2996:;2997:;2998:;2999:;3000:;3001:;3002:;30\
    03:;3004:;3005:;3006:;3007:;3008:;3009:;3010:;3011:;3012:;3013:;3014:;3015:;3016:;3017:;3018:;\
    3019:;3020:;3021:;3022:;3023:;3024:;3025:;3026:;3027:;3028:;3029:;3030:;3031:;3032:;3033:;3034\
    :;3035:;3036:;3037:;3038:;3039:;3040:;3041:;3042:;3043:;3044:;3045:;3046:;3047:;3048:;3049:;30\
    50:"

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 71) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 71, RouteRow045Check j :=
  Scan326337.checkRow (w := 71) RouteRow045 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow045Valid (j : Fin 116) (h : 45 ≤ j.val) :
    let route := (RouteRow045[j.val - 45]?).getD default
    gluing (present := flagsPresent) (blockIndex 45, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 45 < 71 := @Nat.sub_lt_sub_right j.val 116 45 h j.isLt
  let k : Fin 71 := ⟨j.val - 45, hj⟩
  have he : 45 + (j.val - 45) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow045OK k
  unfold RouteRow045Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 45, j) hk

/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 1) := singleRoutes% "3051:;3052:;3053:;3054:;3055:;3056:;3057:;3058\
    :;3059:;3060:;3061:;3062:;3063:;3064:;3065:;3066:;3067:;3068:;3069:;3070:;3071:;3072:;3073:;30\
    74:;3075:;3076:;3077:;3078:;3079:;3080:;3081:;3082:;3083:;3084:;3085:;3086:;3087:;3088:;3089:;\
    3090:;3091:;3092:;3093:;3094:;3095:;3096:;3097:;3098:;3099:;3100:;3101:;3102:;3103:;3104:;3105\
    :;3106:;3107:;3108:;3109:;3110:;3111:;3112:;3113:;3114:;3115:;3116:;3117:;3118:;3119:;3120:"

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 70) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 70, RouteRow046Check j :=
  Scan326337.checkRow (w := 70) RouteRow046 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow046Valid (j : Fin 116) (h : 46 ≤ j.val) :
    let route := (RouteRow046[j.val - 46]?).getD default
    gluing (present := flagsPresent) (blockIndex 46, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 46 < 70 := @Nat.sub_lt_sub_right j.val 116 46 h j.isLt
  let k : Fin 70 := ⟨j.val - 46, hj⟩
  have he : 46 + (j.val - 46) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow046OK k
  unfold RouteRow046Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 46, j) hk

/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 1) := singleRoutes% "3121:;3122:;3123:;3124:;3125:;3126:;3127:;3128\
    :;3129:;3130:;3131:;3132:;3133:;3134:;3135:;3136:;3137:;3138:;3139:;3140:;3141:;3142:;3143:;31\
    44:;3145:;3146:;3147:;3148:;3149:;3150:;3151:;3152:;3153:;3154:;3155:;3156:;3157:;3158:;3159:;\
    3160:;3161:;3162:;3163:;3164:;3165:;3166:;3167:;3168:;3169:;3170:;3171:;3172:;3173:;3174:;3175\
    :;3176:;3177:;3178:;3179:;3180:;3181:;3182:;3183:;3184:;3185:;3186:;3187:;3188:;3189:"

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 69) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 69, RouteRow047Check j :=
  Scan326337.checkRow (w := 69) RouteRow047 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow047Valid (j : Fin 116) (h : 47 ≤ j.val) :
    let route := (RouteRow047[j.val - 47]?).getD default
    gluing (present := flagsPresent) (blockIndex 47, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 47 < 69 := @Nat.sub_lt_sub_right j.val 116 47 h j.isLt
  let k : Fin 69 := ⟨j.val - 47, hj⟩
  have he : 47 + (j.val - 47) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow047OK k
  unfold RouteRow047Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 47, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 1) := singleRoutes% "3190:;3191:;3192:;3193:;3194:;3195:;3196:;3197\
    :;3198:;3199:;3200:;3201:;3202:;3203:;3204:;3205:;3206:;3207:;3208:;3209:;3210:;3211:;3212:;32\
    13:;3214:;3215:;3216:;3217:;3218:;3219:;3220:;3221:;3222:;3223:;3224:;3225:;3226:;3227:;3228:;\
    3229:;3230:;3231:;3232:;3233:;3234:;3235:;3236:;3237:;3238:;3239:;3240:;3241:;3242:;3243:;3244\
    :;3245:;3246:;3247:;3248:;3249:;3250:;3251:;3252:;3253:;3254:;3255:;3256:;3257:"

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 68) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 68, RouteRow048Check j :=
  Scan326337.checkRow (w := 68) RouteRow048 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow048Valid (j : Fin 116) (h : 48 ≤ j.val) :
    let route := (RouteRow048[j.val - 48]?).getD default
    gluing (present := flagsPresent) (blockIndex 48, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 48 < 68 := @Nat.sub_lt_sub_right j.val 116 48 h j.isLt
  let k : Fin 68 := ⟨j.val - 48, hj⟩
  have he : 48 + (j.val - 48) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow048OK k
  unfold RouteRow048Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 48, j) hk

/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 1) := singleRoutes% "3258:;3259:;3260:;3261:;3262:;3263:;3264:;3265\
    :;3266:;3267:;3268:;3269:;3270:;3271:;3272:;3273:;3274:;3275:;3276:;3277:;3278:;3279:;3280:;32\
    81:;3282:;3283:;3284:;3285:;3286:;3287:;3288:;3289:;3290:;3291:;3292:;3293:;3294:;3295:;3296:;\
    3297:;3298:;3299:;3300:;3301:;3302:;3303:;3304:;3305:;3306:;3307:;3308:;3309:;3310:;3311:;3312\
    :;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;3321:;3322:;3323:;3324:"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 67) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 67, RouteRow049Check j :=
  Scan326337.checkRow (w := 67) RouteRow049 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow049Valid (j : Fin 116) (h : 49 ≤ j.val) :
    let route := (RouteRow049[j.val - 49]?).getD default
    gluing (present := flagsPresent) (blockIndex 49, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 49 < 67 := @Nat.sub_lt_sub_right j.val 116 49 h j.isLt
  let k : Fin 67 := ⟨j.val - 49, hj⟩
  have he : 49 + (j.val - 49) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow049OK k
  unfold RouteRow049Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 49, j) hk

/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 1) := singleRoutes% "3325:;3326:;3327:;3328:;3329:;3330:;3331:;3332\
    :;3333:;3334:;3335:;3336:;3337:;3338:;3339:;3340:;3341:;3342:;3343:;3344:;3345:;3346:;3347:;33\
    48:;3349:;3350:;3351:;3352:;3353:;3354:;3355:;3356:;3357:;3358:;3359:;3360:;3361:;3362:;3363:;\
    3364:;3365:;3366:;3367:;3368:;3369:;3370:;3371:;3372:;3373:;3374:;3375:;3376:;3377:;3378:;3379\
    :;3380:;3381:;3382:;3383:;3384:;3385:;3386:;3387:;3388:;3389:;3390:"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 66) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 66, RouteRow050Check j :=
  Scan326337.checkRow (w := 66) RouteRow050 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow050Valid (j : Fin 116) (h : 50 ≤ j.val) :
    let route := (RouteRow050[j.val - 50]?).getD default
    gluing (present := flagsPresent) (blockIndex 50, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 50 < 66 := @Nat.sub_lt_sub_right j.val 116 50 h j.isLt
  let k : Fin 66 := ⟨j.val - 50, hj⟩
  have he : 50 + (j.val - 50) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow050OK k
  unfold RouteRow050Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 50, j) hk

/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 1) := singleRoutes% "3391:;3392:;3393:;3394:;3395:;3396:;3397:;3398\
    :;3399:;3400:;3401:;3402:;3403:;3404:;3405:;3406:;3407:;3408:;3409:;3410:;3411:;3412:;3413:;34\
    14:;3415:;3416:;3417:;3418:;3419:;3420:;3421:;3422:;3423:;3424:;3425:;3426:;3427:;3428:;3429:;\
    3430:;3431:;3432:;3433:;3434:;3435:;3436:;3437:;3438:;3439:;3440:;3441:;3442:;3443:;3444:;3445\
    :;3446:;3447:;3448:;3449:;3450:;3451:;3452:;3453:;3454:;3455:"

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 65) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 65, RouteRow051Check j :=
  Scan326337.checkRow (w := 65) RouteRow051 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow051Valid (j : Fin 116) (h : 51 ≤ j.val) :
    let route := (RouteRow051[j.val - 51]?).getD default
    gluing (present := flagsPresent) (blockIndex 51, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 51 < 65 := @Nat.sub_lt_sub_right j.val 116 51 h j.isLt
  let k : Fin 65 := ⟨j.val - 51, hj⟩
  have he : 51 + (j.val - 51) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow051OK k
  unfold RouteRow051Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 51, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 1) := singleRoutes% "3456:;3457:;3458:;3459:;3460:;3461:;3462:;3463\
    :;3464:;3465:;3466:;3467:;3468:;3469:;3470:;3471:;3472:;3473:;3474:;3475:;3476:;3477:;3478:;34\
    79:;3480:;3481:;3482:;3483:;3484:;3485:;3486:;3487:;3488:;3489:;3490:;3491:;3492:;3493:;3494:;\
    3495:;3496:;3497:;3498:;3499:;3500:;3501:;3502:;3503:;3504:;3505:;3506:;3507:;3508:;3509:;3510\
    :;3511:;3512:;3513:;3514:;3515:;3516:;3517:;3518:;3519:"

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 64) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 64, RouteRow052Check j :=
  Scan326337.checkRow (w := 64) RouteRow052 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow052Valid (j : Fin 116) (h : 52 ≤ j.val) :
    let route := (RouteRow052[j.val - 52]?).getD default
    gluing (present := flagsPresent) (blockIndex 52, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 52 < 64 := @Nat.sub_lt_sub_right j.val 116 52 h j.isLt
  let k : Fin 64 := ⟨j.val - 52, hj⟩
  have he : 52 + (j.val - 52) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow052OK k
  unfold RouteRow052Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 52, j) hk

/-- The flag-action routes for row index 053. -/
def RouteRow053 : Array (Route 1) := singleRoutes% "3520:;3521:;3522:;3523:;3524:;3525:;3526:;3527\
    :;3528:;3529:;3530:;3531:;3532:;3533:;3534:;3535:;3536:;3537:;3538:;3539:;3540:;3541:;3542:;35\
    43:;3544:;3545:;3546:;3547:;3548:;3549:;3550:;3551:;3552:;3553:;3554:;3555:;3556:;3557:;3558:;\
    3559:;3560:;3561:;3562:;3563:;3564:;3565:;3566:;3567:;3568:;3569:;3570:;3571:;3572:;3573:;3574\
    :;3575:;3576:;3577:;3578:;3579:;3580:;3581:;3582:"

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 63) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 63, RouteRow053Check j :=
  Scan326337.checkRow (w := 63) RouteRow053 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow053Valid (j : Fin 116) (h : 53 ≤ j.val) :
    let route := (RouteRow053[j.val - 53]?).getD default
    gluing (present := flagsPresent) (blockIndex 53, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 53 < 63 := @Nat.sub_lt_sub_right j.val 116 53 h j.isLt
  let k : Fin 63 := ⟨j.val - 53, hj⟩
  have he : 53 + (j.val - 53) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow053OK k
  unfold RouteRow053Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 53, j) hk

/-- The flag-action routes for row index 054. -/
def RouteRow054 : Array (Route 1) := singleRoutes% "3583:;3584:;3585:;3586:;3587:;3588:;3589:;3590\
    :;3591:;3592:;3593:;3594:;3595:;3596:;3597:;3598:;3599:;3600:;3601:;3602:;3603:;3604:;3605:;36\
    06:;3607:;3608:;3609:;3610:;3611:;3612:;3613:;3614:;3615:;3616:;3617:;3618:;3619:;3620:;3621:;\
    3622:;3623:;3624:;3625:;3626:;3627:;3628:;3629:;3630:;3631:;3632:;3633:;3634:;3635:;3636:;3637\
    :;3638:;3639:;3640:;3641:;3642:;3643:;3644:"

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 62) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 62, RouteRow054Check j :=
  Scan326337.checkRow (w := 62) RouteRow054 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow054Valid (j : Fin 116) (h : 54 ≤ j.val) :
    let route := (RouteRow054[j.val - 54]?).getD default
    gluing (present := flagsPresent) (blockIndex 54, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 54 < 62 := @Nat.sub_lt_sub_right j.val 116 54 h j.isLt
  let k : Fin 62 := ⟨j.val - 54, hj⟩
  have he : 54 + (j.val - 54) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow054OK k
  unfold RouteRow054Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 54, j) hk

/-- The flag-action routes for row index 055. -/
def RouteRow055 : Array (Route 1) := singleRoutes% "3645:;3646:;3647:;3648:;3649:;3650:;3651:;3652\
    :;3653:;3654:;3655:;3656:;3657:;3658:;3659:;3660:;3661:;3662:;3663:;3664:;3665:;3666:;3667:;36\
    68:;3669:;3670:;3671:;3672:;3673:;3674:;3675:;3676:;3677:;3678:;3679:;3680:;3681:;3682:;3683:;\
    3684:;3685:;3686:;3687:;3688:;3689:;3690:;3691:;3692:;3693:;3694:;3695:;3696:;3697:;3698:;3699\
    :;3700:;3701:;3702:;3703:;3704:;3705:"

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 61) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 61, RouteRow055Check j :=
  Scan326337.checkRow (w := 61) RouteRow055 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow055Valid (j : Fin 116) (h : 55 ≤ j.val) :
    let route := (RouteRow055[j.val - 55]?).getD default
    gluing (present := flagsPresent) (blockIndex 55, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 55 < 61 := @Nat.sub_lt_sub_right j.val 116 55 h j.isLt
  let k : Fin 61 := ⟨j.val - 55, hj⟩
  have he : 55 + (j.val - 55) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow055OK k
  unfold RouteRow055Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 55, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 1) := singleRoutes% "1620:0;1621:0;1624:0;1625:0;1622:0;1623:0;\
    1626:0;1627:0;1628:0;1629:0;1630:0;1632:0;1631:0;1633:0;1634:0;1635:0;1637:0;1636:0;1638:0\
    \x3b1639:0;1640:0;1641:0;1642:0;1644:0;1643:0;1645:0;1646:0;1647:0;1676:0;1678:0;1677:0;16\
    79:0;1681:0;1680:0;1682:0;1683:0;1685:0;1684:0;1686:0;1688:0;1687:0;1689:0;1691:0;1690:0;1\
    692:0;1693:0;1695:0;1694:0;1696:0;1697:0;1699:0;1698:0;1700:0;1701:0;1703:0;1702:0;1704:0;\
    1706:0;1705:0;1707:0"

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 60) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 60, RouteRow056Check j :=
  Scan326337.checkRow (w := 60) RouteRow056 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow056Valid (j : Fin 116) (h : 56 ≤ j.val) :
    let route := (RouteRow056[j.val - 56]?).getD default
    gluing (present := flagsPresent) (blockIndex 56, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 56 < 60 := @Nat.sub_lt_sub_right j.val 116 56 h j.isLt
  let k : Fin 60 := ⟨j.val - 56, hj⟩
  have he : 56 + (j.val - 56) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow056OK k
  unfold RouteRow056Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 56, j) hk

/-- The flag-action routes for row index 057. -/
def RouteRow057 : Array (Route 1) := singleRoutes% "1708:0;1711:0;1712:0;1709:0;1710:0;1713:0;\
    1714:0;1715:0;1716:0;1717:0;1719:0;1718:0;1720:0;1721:0;1722:0;1724:0;1723:0;1725:0;1726:0\
    \x3b1727:0;1728:0;1729:0;1731:0;1730:0;1732:0;1733:0;1734:0;1763:0;1765:0;1764:0;1766:0;17\
    68:0;1767:0;1769:0;1770:0;1772:0;1771:0;1773:0;1775:0;1774:0;1776:0;1778:0;1777:0;1779:0;1\
    780:0;1782:0;1781:0;1783:0;1784:0;1786:0;1785:0;1787:0;1788:0;1790:0;1789:0;1791:0;1793:0;\
    1792:0;1794:0"

/-- The route validity condition for a column of row 057. -/
abbrev RouteRow057Check (j : Fin 59) : Prop :=
  let route := (RouteRow057[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j.val) = true

theorem RouteRow057OK : ∀ j : Fin 59, RouteRow057Check j :=
  Scan326337.checkRow (w := 59) RouteRow057 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow057Valid (j : Fin 116) (h : 57 ≤ j.val) :
    let route := (RouteRow057[j.val - 57]?).getD default
    gluing (present := flagsPresent) (blockIndex 57, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 57 < 59 := @Nat.sub_lt_sub_right j.val 116 57 h j.isLt
  let k : Fin 59 := ⟨j.val - 57, hj⟩
  have he : 57 + (j.val - 57) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow057OK k
  unfold RouteRow057Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 57, j) hk

/-- The flag-action routes for row index 058. -/
def RouteRow058 : Array (Route 1) := singleRoutes% "1966:0;1967:0;3706:;3707:;1968:0;1969:0;19\
    70:0;1971:0;1972:0;1974:0;1973:0;1975:0;1976:0;1977:0;1979:0;1978:0;1980:0;1981:0;1982:0;1\
    983:0;1984:0;1986:0;1985:0;1987:0;1988:0;1989:0;2018:0;2020:0;2019:0;2021:0;2023:0;2022:0;\
    2024:0;2025:0;2027:0;2026:0;2028:0;2030:0;2029:0;2031:0;2033:0;2032:0;2034:0;2035:0;2037:0\
    \x3b2036:0;2038:0;2039:0;2041:0;2040:0;2042:0;2043:0;2045:0;2044:0;2046:0;2048:0;2047:0;20\
    49:0"

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 58) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 58, RouteRow058Check j :=
  Scan326337.checkRow (w := 58) RouteRow058 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow058Valid (j : Fin 116) (h : 58 ≤ j.val) :
    let route := (RouteRow058[j.val - 58]?).getD default
    gluing (present := flagsPresent) (blockIndex 58, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 58 < 58 := @Nat.sub_lt_sub_right j.val 116 58 h j.isLt
  let k : Fin 58 := ⟨j.val - 58, hj⟩
  have he : 58 + (j.val - 58) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow058OK k
  unfold RouteRow058Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 58, j) hk

/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 1) := singleRoutes% "2050:0;3708:;3709:;2051:0;2052:0;2053:0;20\
    54:0;2055:0;2057:0;2056:0;2058:0;2059:0;2060:0;2062:0;2061:0;2063:0;2064:0;2065:0;2066:0;2\
    067:0;2069:0;2068:0;2070:0;2071:0;2072:0;2101:0;2103:0;2102:0;2104:0;2106:0;2105:0;2107:0;\
    2108:0;2110:0;2109:0;2111:0;2113:0;2112:0;2114:0;2116:0;2115:0;2117:0;2118:0;2120:0;2119:0\
    \x3b2121:0;2122:0;2124:0;2123:0;2125:0;2126:0;2128:0;2127:0;2129:0;2131:0;2130:0;2132:0"

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 57) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 57, RouteRow059Check j :=
  Scan326337.checkRow (w := 57) RouteRow059 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow059Valid (j : Fin 116) (h : 59 ≤ j.val) :
    let route := (RouteRow059[j.val - 59]?).getD default
    gluing (present := flagsPresent) (blockIndex 59, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 59 < 57 := @Nat.sub_lt_sub_right j.val 116 59 h j.isLt
  let k : Fin 57 := ⟨j.val - 59, hj⟩
  have he : 59 + (j.val - 59) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow059OK k
  unfold RouteRow059Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 59, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 1) := singleRoutes% "1795:0;1796:0;1799:0;1800:0;1801:0;1802:0;\
    1803:0;1805:0;1804:0;1806:0;1807:0;1808:0;1810:0;1809:0;1811:0;1812:0;1813:0;1814:0;1815:0\
    \x3b1817:0;1816:0;1818:0;1819:0;1820:0;1849:0;1851:0;1850:0;1852:0;1854:0;1853:0;1855:0;18\
    56:0;1858:0;1857:0;1859:0;1861:0;1860:0;1862:0;1864:0;1863:0;1865:0;1866:0;1868:0;1867:0;1\
    869:0;1870:0;1872:0;1871:0;1873:0;1874:0;1876:0;1875:0;1877:0;1879:0;1878:0;1880:0"

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 56) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 56, RouteRow060Check j :=
  Scan326337.checkRow (w := 56) RouteRow060 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow060Valid (j : Fin 116) (h : 60 ≤ j.val) :
    let route := (RouteRow060[j.val - 60]?).getD default
    gluing (present := flagsPresent) (blockIndex 60, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 60 < 56 := @Nat.sub_lt_sub_right j.val 116 60 h j.isLt
  let k : Fin 56 := ⟨j.val - 60, hj⟩
  have he : 60 + (j.val - 60) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow060OK k
  unfold RouteRow060Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 60, j) hk

/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 1) := singleRoutes% "1881:0;1884:0;1885:0;1886:0;1887:0;1888:0;\
    1890:0;1889:0;1891:0;1892:0;1893:0;1895:0;1894:0;1896:0;1897:0;1898:0;1899:0;1900:0;1902:0\
    \x3b1901:0;1903:0;1904:0;1905:0;1934:0;1936:0;1935:0;1937:0;1939:0;1938:0;1940:0;1941:0;19\
    43:0;1942:0;1944:0;1946:0;1945:0;1947:0;1949:0;1948:0;1950:0;1951:0;1953:0;1952:0;1954:0;1\
    955:0;1957:0;1956:0;1958:0;1959:0;1961:0;1960:0;1962:0;1964:0;1963:0;1965:0"

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 55) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 55, RouteRow061Check j :=
  Scan326337.checkRow (w := 55) RouteRow061 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow061Valid (j : Fin 116) (h : 61 ≤ j.val) :
    let route := (RouteRow061[j.val - 61]?).getD default
    gluing (present := flagsPresent) (blockIndex 61, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 61 < 55 := @Nat.sub_lt_sub_right j.val 116 61 h j.isLt
  let k : Fin 55 := ⟨j.val - 61, hj⟩
  have he : 61 + (j.val - 61) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow061OK k
  unfold RouteRow061Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 61, j) hk

/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 1) := singleRoutes% "2133:0;2134:0;2135:0;2136:0;2137:0;2139:0;\
    2138:0;2140:0;2141:0;2142:0;2144:0;2143:0;2145:0;2146:0;2147:0;2148:0;2149:0;2151:0;2150:0\
    \x3b2152:0;2153:0;2154:0;2183:0;2185:0;2184:0;2186:0;2188:0;2187:0;2189:0;2190:0;2192:0;21\
    91:0;2193:0;2195:0;2194:0;2196:0;2198:0;2197:0;2199:0;2200:0;2202:0;2201:0;2203:0;2204:0;2\
    206:0;2205:0;2207:0;2208:0;2210:0;2209:0;2211:0;2213:0;2212:0;2214:0"

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 54) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 54, RouteRow062Check j :=
  Scan326337.checkRow (w := 54) RouteRow062 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow062Valid (j : Fin 116) (h : 62 ≤ j.val) :
    let route := (RouteRow062[j.val - 62]?).getD default
    gluing (present := flagsPresent) (blockIndex 62, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 62 < 54 := @Nat.sub_lt_sub_right j.val 116 62 h j.isLt
  let k : Fin 54 := ⟨j.val - 62, hj⟩
  have he : 62 + (j.val - 62) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow062OK k
  unfold RouteRow062Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 62, j) hk

/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 1) := singleRoutes% "2215:0;2216:0;2217:0;2218:0;2220:0;2219:0;\
    2221:0;2222:0;2223:0;2225:0;2224:0;2226:0;2227:0;2228:0;2229:0;2230:0;2232:0;2231:0;2233:0\
    \x3b2234:0;2235:0;2264:0;2266:0;2265:0;2267:0;2269:0;2268:0;2270:0;2271:0;2273:0;2272:0;22\
    74:0;2276:0;2275:0;2277:0;2279:0;2278:0;2280:0;2281:0;2283:0;2282:0;2284:0;2285:0;2287:0;2\
    286:0;2288:0;2289:0;2291:0;2290:0;2292:0;2294:0;2293:0;2295:0"

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 53) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 53, RouteRow063Check j :=
  Scan326337.checkRow (w := 53) RouteRow063 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow063Valid (j : Fin 116) (h : 63 ≤ j.val) :
    let route := (RouteRow063[j.val - 63]?).getD default
    gluing (present := flagsPresent) (blockIndex 63, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 63 < 53 := @Nat.sub_lt_sub_right j.val 116 63 h j.isLt
  let k : Fin 53 := ⟨j.val - 63, hj⟩
  have he : 63 + (j.val - 63) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow063OK k
  unfold RouteRow063Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 63, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 1) := singleRoutes% "2296:0;2297:0;2298:0;2300:0;2299:0;2301:0;\
    2302:0;2303:0;2305:0;2304:0;2306:0;2307:0;2308:0;2309:0;2310:0;2312:0;2311:0;2313:0;2314:0\
    \x3b2315:0;2344:0;2346:0;2345:0;2347:0;2349:0;2348:0;2350:0;2351:0;2353:0;2352:0;2354:0;23\
    56:0;2355:0;2357:0;2359:0;2358:0;2360:0;2361:0;2363:0;2362:0;2364:0;2365:0;2367:0;2366:0;2\
    368:0;2369:0;2371:0;2370:0;2372:0;2374:0;2373:0;2375:0"

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 52) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 52, RouteRow064Check j :=
  Scan326337.checkRow (w := 52) RouteRow064 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow064Valid (j : Fin 116) (h : 64 ≤ j.val) :
    let route := (RouteRow064[j.val - 64]?).getD default
    gluing (present := flagsPresent) (blockIndex 64, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 64 < 52 := @Nat.sub_lt_sub_right j.val 116 64 h j.isLt
  let k : Fin 52 := ⟨j.val - 64, hj⟩
  have he : 64 + (j.val - 64) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow064OK k
  unfold RouteRow064Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 64, j) hk

/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 1) := singleRoutes% "2376:0;2377:0;2379:0;2378:0;2380:0;2381:0;\
    2382:0;2384:0;2383:0;2385:0;2386:0;2387:0;2388:0;2389:0;2391:0;2390:0;2392:0;2393:0;2394:0\
    \x3b2423:0;2425:0;2424:0;2426:0;2428:0;2427:0;2429:0;2430:0;2432:0;2431:0;2433:0;2435:0;24\
    34:0;2436:0;2438:0;2437:0;2439:0;2440:0;2442:0;2441:0;2443:0;2444:0;2446:0;2445:0;2447:0;2\
    448:0;2450:0;2449:0;2451:0;2453:0;2452:0;2454:0"

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 51) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 51, RouteRow065Check j :=
  Scan326337.checkRow (w := 51) RouteRow065 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow065Valid (j : Fin 116) (h : 65 ≤ j.val) :
    let route := (RouteRow065[j.val - 65]?).getD default
    gluing (present := flagsPresent) (blockIndex 65, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 65 < 51 := @Nat.sub_lt_sub_right j.val 116 65 h j.isLt
  let k : Fin 51 := ⟨j.val - 65, hj⟩
  have he : 65 + (j.val - 65) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow065OK k
  unfold RouteRow065Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 65, j) hk

/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 1) := singleRoutes% "2455:0;2457:0;2456:0;2458:0;2459:0;2460:0;\
    2462:0;2461:0;2463:0;2464:0;2465:0;2466:0;2467:0;2469:0;2468:0;2470:0;2471:0;2472:0;2501:0\
    \x3b2503:0;2502:0;2504:0;2506:0;2505:0;2507:0;2508:0;2510:0;2509:0;2511:0;2513:0;2512:0;25\
    14:0;2516:0;2515:0;2517:0;2518:0;2520:0;2519:0;2521:0;2522:0;2524:0;2523:0;2525:0;2526:0;2\
    528:0;2527:0;2529:0;2531:0;2530:0;2532:0"

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 50) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 50, RouteRow066Check j :=
  Scan326337.checkRow (w := 50) RouteRow066 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow066Valid (j : Fin 116) (h : 66 ≤ j.val) :
    let route := (RouteRow066[j.val - 66]?).getD default
    gluing (present := flagsPresent) (blockIndex 66, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 66 < 50 := @Nat.sub_lt_sub_right j.val 116 66 h j.isLt
  let k : Fin 50 := ⟨j.val - 66, hj⟩
  have he : 66 + (j.val - 66) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow066OK k
  unfold RouteRow066Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 66, j) hk

/-- The flag-action routes for row index 067. -/
def RouteRow067 : Array (Route 1) := singleRoutes% "2610:0;3710:;2611:0;2612:0;2613:0;2615:0;2614:\
    0;2616:0;2617:0;2618:0;2619:0;2620:0;2622:0;2621:0;2623:0;2624:0;2625:0;2654:0;2656:0;2655:0;2\
    657:0;2659:0;2658:0;2660:0;2661:0;2663:0;2662:0;2664:0;2666:0;2665:0;2667:0;2669:0;2668:0;2670\
    :0;2671:0;2673:0;2672:0;2674:0;2675:0;2677:0;2676:0;2678:0;2679:0;2681:0;2680:0;2682:0;2684:0;\
    2683:0;2685:0"

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 49) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 49, RouteRow067Check j :=
  Scan326337.checkRow (w := 49) RouteRow067 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow067Valid (j : Fin 116) (h : 67 ≤ j.val) :
    let route := (RouteRow067[j.val - 67]?).getD default
    gluing (present := flagsPresent) (blockIndex 67, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 67 < 49 := @Nat.sub_lt_sub_right j.val 116 67 h j.isLt
  let k : Fin 49 := ⟨j.val - 67, hj⟩
  have he : 67 + (j.val - 67) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow067OK k
  unfold RouteRow067Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 67, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 1) := singleRoutes% "2533:0;2535:0;2536:0;2537:0;2539:0;2538:0;\
    2540:0;2541:0;2542:0;2543:0;2544:0;2546:0;2545:0;2547:0;2548:0;2549:0;2578:0;2580:0;2579:0\
    \x3b2581:0;2583:0;2582:0;2584:0;2585:0;2587:0;2586:0;2588:0;2590:0;2589:0;2591:0;2593:0;25\
    92:0;2594:0;2595:0;2597:0;2596:0;2598:0;2599:0;2601:0;2600:0;2602:0;2603:0;2605:0;2604:0;2\
    606:0;2608:0;2607:0;2609:0"

/-- The route validity condition for a column of row 068. -/
abbrev RouteRow068Check (j : Fin 48) : Prop :=
  let route := (RouteRow068[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j.val) = true

theorem RouteRow068OK : ∀ j : Fin 48, RouteRow068Check j :=
  Scan326337.checkRow (w := 48) RouteRow068 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow068Valid (j : Fin 116) (h : 68 ≤ j.val) :
    let route := (RouteRow068[j.val - 68]?).getD default
    gluing (present := flagsPresent) (blockIndex 68, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 68 < 48 := @Nat.sub_lt_sub_right j.val 116 68 h j.isLt
  let k : Fin 48 := ⟨j.val - 68, hj⟩
  have he : 68 + (j.val - 68) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow068OK k
  unfold RouteRow068Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 68, j) hk

/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 1) := singleRoutes% "2686:0;2687:0;2688:0;2690:0;2689:0;2691:0;2692\
    :0;2693:0;2694:0;2695:0;2697:0;2696:0;2698:0;2699:0;2700:0;2729:0;2731:0;2730:0;2732:0;2734:0;\
    2733:0;2735:0;2736:0;2738:0;2737:0;2739:0;2741:0;2740:0;2742:0;2744:0;2743:0;2745:0;2746:0;274\
    8:0;2747:0;2749:0;2750:0;2752:0;2751:0;2753:0;2754:0;2756:0;2755:0;2757:0;2759:0;2758:0;2760:0"

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 47) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 47, RouteRow069Check j :=
  Scan326337.checkRow (w := 47) RouteRow069 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow069Valid (j : Fin 116) (h : 69 ≤ j.val) :
    let route := (RouteRow069[j.val - 69]?).getD default
    gluing (present := flagsPresent) (blockIndex 69, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 69 < 47 := @Nat.sub_lt_sub_right j.val 116 69 h j.isLt
  let k : Fin 47 := ⟨j.val - 69, hj⟩
  have he : 69 + (j.val - 69) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow069OK k
  unfold RouteRow069Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 69, j) hk

/-- The flag-action routes for row index 070. -/
def RouteRow070 : Array (Route 1) := singleRoutes% "2761:0;2762:0;2764:0;2763:0;2765:0;2766:0;2767\
    :0;2768:0;2769:0;2771:0;2770:0;2772:0;2773:0;2774:0;2803:0;2805:0;2804:0;2806:0;2808:0;2807:0;\
    2809:0;2810:0;2812:0;2811:0;2813:0;2815:0;2814:0;2816:0;2818:0;2817:0;2819:0;2820:0;2822:0;282\
    1:0;2823:0;2824:0;2826:0;2825:0;2827:0;2828:0;2830:0;2829:0;2831:0;2833:0;2832:0;2834:0"

/-- The route validity condition for a column of row 070. -/
abbrev RouteRow070Check (j : Fin 46) : Prop :=
  let route := (RouteRow070[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j.val) = true

theorem RouteRow070OK : ∀ j : Fin 46, RouteRow070Check j :=
  Scan326337.checkRow (w := 46) RouteRow070 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow070Valid (j : Fin 116) (h : 70 ≤ j.val) :
    let route := (RouteRow070[j.val - 70]?).getD default
    gluing (present := flagsPresent) (blockIndex 70, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 70 < 46 := @Nat.sub_lt_sub_right j.val 116 70 h j.isLt
  let k : Fin 46 := ⟨j.val - 70, hj⟩
  have he : 70 + (j.val - 70) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow070OK k
  unfold RouteRow070Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 70, j) hk

/-- The flag-action routes for row index 071. -/
def RouteRow071 : Array (Route 1) := singleRoutes% "2835:0;2837:0;2836:0;2838:0;2839:0;2840:0;2841\
    :0;2842:0;2844:0;2843:0;2845:0;2846:0;2847:0;2876:0;2878:0;2877:0;2879:0;2881:0;2880:0;2882:0;\
    2883:0;2885:0;2884:0;2886:0;2888:0;2887:0;2889:0;2891:0;2890:0;2892:0;2893:0;2895:0;2894:0;289\
    6:0;2897:0;2899:0;2898:0;2900:0;2901:0;2903:0;2902:0;2904:0;2906:0;2905:0;2907:0"

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 45) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 45, RouteRow071Check j :=
  Scan326337.checkRow (w := 45) RouteRow071 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow071Valid (j : Fin 116) (h : 71 ≤ j.val) :
    let route := (RouteRow071[j.val - 71]?).getD default
    gluing (present := flagsPresent) (blockIndex 71, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 71 < 45 := @Nat.sub_lt_sub_right j.val 116 71 h j.isLt
  let k : Fin 45 := ⟨j.val - 71, hj⟩
  have he : 71 + (j.val - 71) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow071OK k
  unfold RouteRow071Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 71, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 1) := singleRoutes% "2980:0;3711:;2981:0;2982:0;2983:0;2984:0;2985:\
    0;2987:0;2986:0;2988:0;2989:0;2990:0;3019:0;3021:0;3020:0;3022:0;3024:0;3023:0;3025:0;3026:0;3\
    028:0;3027:0;3029:0;3031:0;3030:0;3032:0;3034:0;3033:0;3035:0;3036:0;3038:0;3037:0;3039:0;3040\
    :0;3042:0;3041:0;3043:0;3044:0;3046:0;3045:0;3047:0;3049:0;3048:0;3050:0"

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 44) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 44, RouteRow072Check j :=
  Scan326337.checkRow (w := 44) RouteRow072 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow072Valid (j : Fin 116) (h : 72 ≤ j.val) :
    let route := (RouteRow072[j.val - 72]?).getD default
    gluing (present := flagsPresent) (blockIndex 72, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 72 < 44 := @Nat.sub_lt_sub_right j.val 116 72 h j.isLt
  let k : Fin 44 := ⟨j.val - 72, hj⟩
  have he : 72 + (j.val - 72) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow072OK k
  unfold RouteRow072Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 72, j) hk

/-- The flag-action routes for row index 073. -/
def RouteRow073 : Array (Route 1) := singleRoutes% "2908:0;2910:0;2911:0;2912:0;2913:0;2914:0;2916\
    :0;2915:0;2917:0;2918:0;2919:0;2948:0;2950:0;2949:0;2951:0;2953:0;2952:0;2954:0;2955:0;2957:0;\
    2956:0;2958:0;2960:0;2959:0;2961:0;2963:0;2962:0;2964:0;2965:0;2967:0;2966:0;2968:0;2969:0;297\
    1:0;2970:0;2972:0;2973:0;2975:0;2974:0;2976:0;2978:0;2977:0;2979:0"

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 43) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 43, RouteRow073Check j :=
  Scan326337.checkRow (w := 43) RouteRow073 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow073Valid (j : Fin 116) (h : 73 ≤ j.val) :
    let route := (RouteRow073[j.val - 73]?).getD default
    gluing (present := flagsPresent) (blockIndex 73, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 73 < 43 := @Nat.sub_lt_sub_right j.val 116 73 h j.isLt
  let k : Fin 43 := ⟨j.val - 73, hj⟩
  have he : 73 + (j.val - 73) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow073OK k
  unfold RouteRow073Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 73, j) hk

/-- The flag-action routes for row index 074. -/
def RouteRow074 : Array (Route 1) := singleRoutes% "3051:0;3052:0;3053:0;3054:0;3055:0;3057:0;3056\
    :0;3058:0;3059:0;3060:0;3089:0;3091:0;3090:0;3092:0;3094:0;3093:0;3095:0;3096:0;3098:0;3097:0;\
    3099:0;3101:0;3100:0;3102:0;3104:0;3103:0;3105:0;3106:0;3108:0;3107:0;3109:0;3110:0;3112:0;311\
    1:0;3113:0;3114:0;3116:0;3115:0;3117:0;3119:0;3118:0;3120:0"

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 42) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 42, RouteRow074Check j :=
  Scan326337.checkRow (w := 42) RouteRow074 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow074Valid (j : Fin 116) (h : 74 ≤ j.val) :
    let route := (RouteRow074[j.val - 74]?).getD default
    gluing (present := flagsPresent) (blockIndex 74, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 74 < 42 := @Nat.sub_lt_sub_right j.val 116 74 h j.isLt
  let k : Fin 42 := ⟨j.val - 74, hj⟩
  have he : 74 + (j.val - 74) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow074OK k
  unfold RouteRow074Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 74, j) hk

/-- The flag-action routes for row index 075. -/
def RouteRow075 : Array (Route 1) := singleRoutes% "3121:0;3122:0;3123:0;3124:0;3126:0;3125:0;3127\
    :0;3128:0;3129:0;3158:0;3160:0;3159:0;3161:0;3163:0;3162:0;3164:0;3165:0;3167:0;3166:0;3168:0;\
    3170:0;3169:0;3171:0;3173:0;3172:0;3174:0;3175:0;3177:0;3176:0;3178:0;3179:0;3181:0;3180:0;318\
    2:0;3183:0;3185:0;3184:0;3186:0;3188:0;3187:0;3189:0"

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 41) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 41, RouteRow075Check j :=
  Scan326337.checkRow (w := 41) RouteRow075 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow075Valid (j : Fin 116) (h : 75 ≤ j.val) :
    let route := (RouteRow075[j.val - 75]?).getD default
    gluing (present := flagsPresent) (blockIndex 75, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 75 < 41 := @Nat.sub_lt_sub_right j.val 116 75 h j.isLt
  let k : Fin 41 := ⟨j.val - 75, hj⟩
  have he : 75 + (j.val - 75) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow075OK k
  unfold RouteRow075Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 75, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 076. -/
def RouteRow076 : Array (Route 1) := singleRoutes% "3190:0;3191:0;3192:0;3194:0;3193:0;3195:0;3196\
    :0;3197:0;3226:0;3228:0;3227:0;3229:0;3231:0;3230:0;3232:0;3233:0;3235:0;3234:0;3236:0;3238:0;\
    3237:0;3239:0;3241:0;3240:0;3242:0;3243:0;3245:0;3244:0;3246:0;3247:0;3249:0;3248:0;3250:0;325\
    1:0;3253:0;3252:0;3254:0;3256:0;3255:0;3257:0"

/-- The route validity condition for a column of row 076. -/
abbrev RouteRow076Check (j : Fin 40) : Prop :=
  let route := (RouteRow076[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j.val) = true

theorem RouteRow076OK : ∀ j : Fin 40, RouteRow076Check j :=
  Scan326337.checkRow (w := 40) RouteRow076 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow076Valid (j : Fin 116) (h : 76 ≤ j.val) :
    let route := (RouteRow076[j.val - 76]?).getD default
    gluing (present := flagsPresent) (blockIndex 76, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 76 < 40 := @Nat.sub_lt_sub_right j.val 116 76 h j.isLt
  let k : Fin 40 := ⟨j.val - 76, hj⟩
  have he : 76 + (j.val - 76) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow076OK k
  unfold RouteRow076Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 76, j) hk

/-- The flag-action routes for row index 077. -/
def RouteRow077 : Array (Route 1) := singleRoutes% "3258:0;3259:0;3261:0;3260:0;3262:0;3263:0;3264\
    :0;3293:0;3295:0;3294:0;3296:0;3298:0;3297:0;3299:0;3300:0;3302:0;3301:0;3303:0;3305:0;3304:0;\
    3306:0;3308:0;3307:0;3309:0;3310:0;3312:0;3311:0;3313:0;3314:0;3316:0;3315:0;3317:0;3318:0;332\
    0:0;3319:0;3321:0;3323:0;3322:0;3324:0"

/-- The route validity condition for a column of row 077. -/
abbrev RouteRow077Check (j : Fin 39) : Prop :=
  let route := (RouteRow077[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j.val) = true

theorem RouteRow077OK : ∀ j : Fin 39, RouteRow077Check j :=
  Scan326337.checkRow (w := 39) RouteRow077 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow077Valid (j : Fin 116) (h : 77 ≤ j.val) :
    let route := (RouteRow077[j.val - 77]?).getD default
    gluing (present := flagsPresent) (blockIndex 77, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 77 < 39 := @Nat.sub_lt_sub_right j.val 116 77 h j.isLt
  let k : Fin 39 := ⟨j.val - 77, hj⟩
  have he : 77 + (j.val - 77) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow077OK k
  unfold RouteRow077Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 77, j) hk

/-- The flag-action routes for row index 078. -/
def RouteRow078 : Array (Route 1) := singleRoutes% "3325:0;3327:0;3326:0;3328:0;3329:0;3330:0;3359\
    :0;3361:0;3360:0;3362:0;3364:0;3363:0;3365:0;3366:0;3368:0;3367:0;3369:0;3371:0;3370:0;3372:0;\
    3374:0;3373:0;3375:0;3376:0;3378:0;3377:0;3379:0;3380:0;3382:0;3381:0;3383:0;3384:0;3386:0;338\
    5:0;3387:0;3389:0;3388:0;3390:0"

/-- The route validity condition for a column of row 078. -/
abbrev RouteRow078Check (j : Fin 38) : Prop :=
  let route := (RouteRow078[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j.val) = true

theorem RouteRow078OK : ∀ j : Fin 38, RouteRow078Check j :=
  Scan326337.checkRow (w := 38) RouteRow078 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow078Valid (j : Fin 116) (h : 78 ≤ j.val) :
    let route := (RouteRow078[j.val - 78]?).getD default
    gluing (present := flagsPresent) (blockIndex 78, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 78 < 38 := @Nat.sub_lt_sub_right j.val 116 78 h j.isLt
  let k : Fin 38 := ⟨j.val - 78, hj⟩
  have he : 78 + (j.val - 78) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow078OK k
  unfold RouteRow078Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 78, j) hk

/-- The flag-action routes for row index 079. -/
def RouteRow079 : Array (Route 1) := singleRoutes% "3456:0;3712:;3457:0;3458:0;3459:0;3488:0;3490:\
    0;3489:0;3491:0;3493:0;3492:0;3494:0;3495:0;3497:0;3496:0;3498:0;3500:0;3499:0;3501:0;3503:0;3\
    502:0;3504:0;3505:0;3507:0;3506:0;3508:0;3509:0;3511:0;3510:0;3512:0;3513:0;3515:0;3514:0;3516\
    :0;3518:0;3517:0;3519:0"

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 37) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 37, RouteRow079Check j :=
  Scan326337.checkRow (w := 37) RouteRow079 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow079Valid (j : Fin 116) (h : 79 ≤ j.val) :
    let route := (RouteRow079[j.val - 79]?).getD default
    gluing (present := flagsPresent) (blockIndex 79, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 79 < 37 := @Nat.sub_lt_sub_right j.val 116 79 h j.isLt
  let k : Fin 37 := ⟨j.val - 79, hj⟩
  have he : 79 + (j.val - 79) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow079OK k
  unfold RouteRow079Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 79, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 1) := singleRoutes% "3391:0;3393:0;3394:0;3395:0;3424:0;3426:0;3425\
    :0;3427:0;3429:0;3428:0;3430:0;3431:0;3433:0;3432:0;3434:0;3436:0;3435:0;3437:0;3439:0;3438:0;\
    3440:0;3441:0;3443:0;3442:0;3444:0;3445:0;3447:0;3446:0;3448:0;3449:0;3451:0;3450:0;3452:0;345\
    4:0;3453:0;3455:0"

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 36) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 36, RouteRow080Check j :=
  Scan326337.checkRow (w := 36) RouteRow080 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow080Valid (j : Fin 116) (h : 80 ≤ j.val) :
    let route := (RouteRow080[j.val - 80]?).getD default
    gluing (present := flagsPresent) (blockIndex 80, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 80 < 36 := @Nat.sub_lt_sub_right j.val 116 80 h j.isLt
  let k : Fin 36 := ⟨j.val - 80, hj⟩
  have he : 80 + (j.val - 80) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow080OK k
  unfold RouteRow080Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 80, j) hk

/-- The flag-action routes for row index 081. -/
def RouteRow081 : Array (Route 1) := singleRoutes% "3520:0;3521:0;3522:0;3551:0;3553:0;3552:0;3554\
    :0;3556:0;3555:0;3557:0;3558:0;3560:0;3559:0;3561:0;3563:0;3562:0;3564:0;3566:0;3565:0;3567:0;\
    3568:0;3570:0;3569:0;3571:0;3572:0;3574:0;3573:0;3575:0;3576:0;3578:0;3577:0;3579:0;3581:0;358\
    0:0;3582:0"

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 35) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 35, RouteRow081Check j :=
  Scan326337.checkRow (w := 35) RouteRow081 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow081Valid (j : Fin 116) (h : 81 ≤ j.val) :
    let route := (RouteRow081[j.val - 81]?).getD default
    gluing (present := flagsPresent) (blockIndex 81, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 81 < 35 := @Nat.sub_lt_sub_right j.val 116 81 h j.isLt
  let k : Fin 35 := ⟨j.val - 81, hj⟩
  have he : 81 + (j.val - 81) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow081OK k
  unfold RouteRow081Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 81, j) hk

/-- The flag-action routes for row index 082. -/
def RouteRow082 : Array (Route 1) := singleRoutes% "3583:0;3584:0;3613:0;3615:0;3614:0;3616:0;3618\
    :0;3617:0;3619:0;3620:0;3622:0;3621:0;3623:0;3625:0;3624:0;3626:0;3628:0;3627:0;3629:0;3630:0;\
    3632:0;3631:0;3633:0;3634:0;3636:0;3635:0;3637:0;3638:0;3640:0;3639:0;3641:0;3643:0;3642:0;364\
    4:0"

/-- The route validity condition for a column of row 082. -/
abbrev RouteRow082Check (j : Fin 34) : Prop :=
  let route := (RouteRow082[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j.val) = true

theorem RouteRow082OK : ∀ j : Fin 34, RouteRow082Check j :=
  Scan326337.checkRow (w := 34) RouteRow082 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow082Valid (j : Fin 116) (h : 82 ≤ j.val) :
    let route := (RouteRow082[j.val - 82]?).getD default
    gluing (present := flagsPresent) (blockIndex 82, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 82 < 34 := @Nat.sub_lt_sub_right j.val 116 82 h j.isLt
  let k : Fin 34 := ⟨j.val - 82, hj⟩
  have he : 82 + (j.val - 82) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow082OK k
  unfold RouteRow082Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 82, j) hk

/-- The flag-action routes for row index 083. -/
def RouteRow083 : Array (Route 1) := singleRoutes% "3645:0;3674:0;3676:0;3675:0;3677:0;3679:0;3678\
    :0;3680:0;3681:0;3683:0;3682:0;3684:0;3686:0;3685:0;3687:0;3689:0;3688:0;3690:0;3691:0;3693:0;\
    3692:0;3694:0;3695:0;3697:0;3696:0;3698:0;3699:0;3701:0;3700:0;3702:0;3704:0;3703:0;3705:0"

/-- The route validity condition for a column of row 083. -/
abbrev RouteRow083Check (j : Fin 33) : Prop :=
  let route := (RouteRow083[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j.val) = true

theorem RouteRow083OK : ∀ j : Fin 33, RouteRow083Check j :=
  Scan326337.checkRow (w := 33) RouteRow083 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow083Valid (j : Fin 116) (h : 83 ≤ j.val) :
    let route := (RouteRow083[j.val - 83]?).getD default
    gluing (present := flagsPresent) (blockIndex 83, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 83 < 33 := @Nat.sub_lt_sub_right j.val 116 83 h j.isLt
  let k : Fin 33 := ⟨j.val - 83, hj⟩
  have he : 83 + (j.val - 83) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow083OK k
  unfold RouteRow083Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 83, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 084. -/
def RouteRow084 : Array (Route 1) := singleRoutes% "3713:;3714:;3714:0;3715:;3716:;3716:0;3717:;37\
    18:;3719:;3719:0;3720:;3721:;3721:0;3722:;3723:;3723:0;3724:;3725:;3726:;3726:0;3727:;3728:;37\
    29:;3729:0;3730:;3731:;3732:;3732:0;3733:;3734:;3734:0;3735:"

/-- The route validity condition for a column of row 084. -/
abbrev RouteRow084Check (j : Fin 32) : Prop :=
  let route := (RouteRow084[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j.val) = true

theorem RouteRow084OK : ∀ j : Fin 32, RouteRow084Check j :=
  Scan326337.checkRow (w := 32) RouteRow084 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow084Valid (j : Fin 116) (h : 84 ≤ j.val) :
    let route := (RouteRow084[j.val - 84]?).getD default
    gluing (present := flagsPresent) (blockIndex 84, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 84 < 32 := @Nat.sub_lt_sub_right j.val 116 84 h j.isLt
  let k : Fin 32 := ⟨j.val - 84, hj⟩
  have he : 84 + (j.val - 84) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow084OK k
  unfold RouteRow084Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 84, j) hk

/-- The flag-action routes for row index 085. -/
def RouteRow085 : Array (Route 1) := singleRoutes% "3736:;3737:;3738:;3739:;3740:;3741:;3742:;3743\
    :;3744:;3745:;3746:;3747:;3748:;3749:;3750:;3751:;3752:;3753:;3754:;3755:;3756:;3757:;3758:;37\
    59:;3760:;3761:;3762:;3763:;3764:;3765:;3766:"

/-- The route validity condition for a column of row 085. -/
abbrev RouteRow085Check (j : Fin 31) : Prop :=
  let route := (RouteRow085[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j.val) = true

theorem RouteRow085OK : ∀ j : Fin 31, RouteRow085Check j :=
  Scan326337.checkRow (w := 31) RouteRow085 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow085Valid (j : Fin 116) (h : 85 ≤ j.val) :
    let route := (RouteRow085[j.val - 85]?).getD default
    gluing (present := flagsPresent) (blockIndex 85, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 85 < 31 := @Nat.sub_lt_sub_right j.val 116 85 h j.isLt
  let k : Fin 31 := ⟨j.val - 85, hj⟩
  have he : 85 + (j.val - 85) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow085OK k
  unfold RouteRow085Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 85, j) hk

/-- The flag-action routes for row index 086. -/
def RouteRow086 : Array (Route 1) := singleRoutes% "3736:0;3738:0;3740:0;3739:0;3741:0;3742:0;3744\
    :0;3743:0;3745:0;3747:0;3746:0;3748:0;3750:0;3749:0;3751:0;3752:0;3754:0;3753:0;3755:0;3756:0;\
    3758:0;3757:0;3759:0;3760:0;3762:0;3761:0;3763:0;3765:0;3764:0;3766:0"

/-- The route validity condition for a column of row 086. -/
abbrev RouteRow086Check (j : Fin 30) : Prop :=
  let route := (RouteRow086[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j.val) = true

theorem RouteRow086OK : ∀ j : Fin 30, RouteRow086Check j :=
  Scan326337.checkRow (w := 30) RouteRow086 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow086Valid (j : Fin 116) (h : 86 ≤ j.val) :
    let route := (RouteRow086[j.val - 86]?).getD default
    gluing (present := flagsPresent) (blockIndex 86, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 86 < 30 := @Nat.sub_lt_sub_right j.val 116 86 h j.isLt
  let k : Fin 30 := ⟨j.val - 86, hj⟩
  have he : 86 + (j.val - 86) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow086OK k
  unfold RouteRow086Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 86, j) hk

/-- The flag-action routes for row index 087. -/
def RouteRow087 : Array (Route 1) := singleRoutes% "3767:;3768:;3768:0;3769:;3770:;3771:;3771:0;37\
    72:;3773:;3773:0;3774:;3775:;3775:0;3776:;3777:;3778:;3778:0;3779:;3780:;3781:;3781:0;3782:;37\
    83:;3784:;3784:0;3785:;3786:;3786:0;3787:"

/-- The route validity condition for a column of row 087. -/
abbrev RouteRow087Check (j : Fin 29) : Prop :=
  let route := (RouteRow087[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j.val) = true

theorem RouteRow087OK : ∀ j : Fin 29, RouteRow087Check j :=
  Scan326337.checkRow (w := 29) RouteRow087 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow087Valid (j : Fin 116) (h : 87 ≤ j.val) :
    let route := (RouteRow087[j.val - 87]?).getD default
    gluing (present := flagsPresent) (blockIndex 87, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 87 < 29 := @Nat.sub_lt_sub_right j.val 116 87 h j.isLt
  let k : Fin 29 := ⟨j.val - 87, hj⟩
  have he : 87 + (j.val - 87) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow087OK k
  unfold RouteRow087Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 87, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 1) := singleRoutes% "3788:;3789:;3790:;3791:;3792:;3793:;3794:;3795\
    :;3796:;3797:;3798:;3799:;3800:;3801:;3802:;3803:;3804:;3805:;3806:;3807:;3808:;3809:;3810:;38\
    11:;3812:;3813:;3814:;3815:"

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 28) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 28, RouteRow088Check j :=
  Scan326337.checkRow (w := 28) RouteRow088 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow088Valid (j : Fin 116) (h : 88 ≤ j.val) :
    let route := (RouteRow088[j.val - 88]?).getD default
    gluing (present := flagsPresent) (blockIndex 88, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 88 < 28 := @Nat.sub_lt_sub_right j.val 116 88 h j.isLt
  let k : Fin 28 := ⟨j.val - 88, hj⟩
  have he : 88 + (j.val - 88) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow088OK k
  unfold RouteRow088Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 88, j) hk

/-- The flag-action routes for row index 089. -/
def RouteRow089 : Array (Route 1) := singleRoutes% "3788:0;3790:0;3791:0;3793:0;3792:0;3794:0;3796\
    :0;3795:0;3797:0;3799:0;3798:0;3800:0;3801:0;3803:0;3802:0;3804:0;3805:0;3807:0;3806:0;3808:0;\
    3809:0;3811:0;3810:0;3812:0;3814:0;3813:0;3815:0"

/-- The route validity condition for a column of row 089. -/
abbrev RouteRow089Check (j : Fin 27) : Prop :=
  let route := (RouteRow089[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j.val) = true

theorem RouteRow089OK : ∀ j : Fin 27, RouteRow089Check j :=
  Scan326337.checkRow (w := 27) RouteRow089 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow089Valid (j : Fin 116) (h : 89 ≤ j.val) :
    let route := (RouteRow089[j.val - 89]?).getD default
    gluing (present := flagsPresent) (blockIndex 89, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 89 < 27 := @Nat.sub_lt_sub_right j.val 116 89 h j.isLt
  let k : Fin 27 := ⟨j.val - 89, hj⟩
  have he : 89 + (j.val - 89) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow089OK k
  unfold RouteRow089Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 89, j) hk

/-- The flag-action routes for row index 090. -/
def RouteRow090 : Array (Route 1) := singleRoutes% "3816:;3817:;3818:;3818:0;3819:;3820:;3820:0;38\
    21:;3822:;3822:0;3823:;3824:;3825:;3825:0;3826:;3827:;3828:;3828:0;3829:;3830:;3831:;3831:0;38\
    32:;3833:;3833:0;3834:"

/-- The route validity condition for a column of row 090. -/
abbrev RouteRow090Check (j : Fin 26) : Prop :=
  let route := (RouteRow090[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j.val) = true

theorem RouteRow090OK : ∀ j : Fin 26, RouteRow090Check j :=
  Scan326337.checkRow (w := 26) RouteRow090 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow090Valid (j : Fin 116) (h : 90 ≤ j.val) :
    let route := (RouteRow090[j.val - 90]?).getD default
    gluing (present := flagsPresent) (blockIndex 90, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 90 < 26 := @Nat.sub_lt_sub_right j.val 116 90 h j.isLt
  let k : Fin 26 := ⟨j.val - 90, hj⟩
  have he : 90 + (j.val - 90) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow090OK k
  unfold RouteRow090Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 90, j) hk

/-- The flag-action routes for row index 091. -/
def RouteRow091 : Array (Route 1) := singleRoutes% "3835:;3836:;3836:0;3837:;3838:;3838:0;3839:;38\
    40:;3840:0;3841:;3842:;3843:;3843:0;3844:;3845:;3846:;3846:0;3847:;3848:;3849:;3849:0;3850:;38\
    51:;3851:0;3852:"

/-- The route validity condition for a column of row 091. -/
abbrev RouteRow091Check (j : Fin 25) : Prop :=
  let route := (RouteRow091[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j.val) = true

theorem RouteRow091OK : ∀ j : Fin 25, RouteRow091Check j :=
  Scan326337.checkRow (w := 25) RouteRow091 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow091Valid (j : Fin 116) (h : 91 ≤ j.val) :
    let route := (RouteRow091[j.val - 91]?).getD default
    gluing (present := flagsPresent) (blockIndex 91, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 91 < 25 := @Nat.sub_lt_sub_right j.val 116 91 h j.isLt
  let k : Fin 25 := ⟨j.val - 91, hj⟩
  have he : 91 + (j.val - 91) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow091OK k
  unfold RouteRow091Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 91, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 092. -/
def RouteRow092 : Array (Route 1) := singleRoutes% "3853:;3854:;3855:;3856:;3857:;3858:;3859:;3860\
    :;3861:;3862:;3863:;3864:;3865:;3866:;3867:;3868:;3869:;3870:;3871:;3872:;3873:;3874:;3875:;38\
    76:"

/-- The route validity condition for a column of row 092. -/
abbrev RouteRow092Check (j : Fin 24) : Prop :=
  let route := (RouteRow092[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (92, 92 + j.val) = true

theorem RouteRow092OK : ∀ j : Fin 24, RouteRow092Check j :=
  Scan326337.checkRow (w := 24) RouteRow092 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (92, 92 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow092Valid (j : Fin 116) (h : 92 ≤ j.val) :
    let route := (RouteRow092[j.val - 92]?).getD default
    gluing (present := flagsPresent) (blockIndex 92, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 92 < 24 := @Nat.sub_lt_sub_right j.val 116 92 h j.isLt
  let k : Fin 24 := ⟨j.val - 92, hj⟩
  have he : 92 + (j.val - 92) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow092OK k
  unfold RouteRow092Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 92, j) hk

/-- The flag-action routes for row index 093. -/
def RouteRow093 : Array (Route 1) := singleRoutes% "3853:0;3855:0;3857:0;3856:0;3858:0;3860:0;3859\
    :0;3861:0;3862:0;3864:0;3863:0;3865:0;3866:0;3868:0;3867:0;3869:0;3870:0;3872:0;3871:0;3873:0;\
    3875:0;3874:0;3876:0"

/-- The route validity condition for a column of row 093. -/
abbrev RouteRow093Check (j : Fin 23) : Prop :=
  let route := (RouteRow093[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (93, 93 + j.val) = true

theorem RouteRow093OK : ∀ j : Fin 23, RouteRow093Check j :=
  Scan326337.checkRow (w := 23) RouteRow093 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (93, 93 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow093Valid (j : Fin 116) (h : 93 ≤ j.val) :
    let route := (RouteRow093[j.val - 93]?).getD default
    gluing (present := flagsPresent) (blockIndex 93, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 93 < 23 := @Nat.sub_lt_sub_right j.val 116 93 h j.isLt
  let k : Fin 23 := ⟨j.val - 93, hj⟩
  have he : 93 + (j.val - 93) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow093OK k
  unfold RouteRow093Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 93, j) hk

/-- The flag-action routes for row index 094. -/
def RouteRow094 : Array (Route 1) := singleRoutes% "3877:;3878:;3878:0;3879:;3880:;3880:0;3881:;38\
    82:;3883:;3883:0;3884:;3885:;3886:;3886:0;3887:;3888:;3889:;3889:0;3890:;3891:;3891:0;3892:"

/-- The route validity condition for a column of row 094. -/
abbrev RouteRow094Check (j : Fin 22) : Prop :=
  let route := (RouteRow094[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (94, 94 + j.val) = true

theorem RouteRow094OK : ∀ j : Fin 22, RouteRow094Check j :=
  Scan326337.checkRow (w := 22) RouteRow094 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (94, 94 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow094Valid (j : Fin 116) (h : 94 ≤ j.val) :
    let route := (RouteRow094[j.val - 94]?).getD default
    gluing (present := flagsPresent) (blockIndex 94, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 94 < 22 := @Nat.sub_lt_sub_right j.val 116 94 h j.isLt
  let k : Fin 22 := ⟨j.val - 94, hj⟩
  have he : 94 + (j.val - 94) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow094OK k
  unfold RouteRow094Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 94, j) hk

/-- The flag-action routes for row index 095. -/
def RouteRow095 : Array (Route 1) := singleRoutes% "3893:;3894:;3895:;3896:;3897:;3898:;3899:;3900\
    :;3901:;3902:;3903:;3904:;3905:;3906:;3907:;3908:;3909:;3910:;3911:;3912:;3913:"

/-- The route validity condition for a column of row 095. -/
abbrev RouteRow095Check (j : Fin 21) : Prop :=
  let route := (RouteRow095[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (95, 95 + j.val) = true

theorem RouteRow095OK : ∀ j : Fin 21, RouteRow095Check j :=
  Scan326337.checkRow (w := 21) RouteRow095 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (95, 95 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow095Valid (j : Fin 116) (h : 95 ≤ j.val) :
    let route := (RouteRow095[j.val - 95]?).getD default
    gluing (present := flagsPresent) (blockIndex 95, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 95 < 21 := @Nat.sub_lt_sub_right j.val 116 95 h j.isLt
  let k : Fin 21 := ⟨j.val - 95, hj⟩
  have he : 95 + (j.val - 95) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow095OK k
  unfold RouteRow095Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 95, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 096. -/
def RouteRow096 : Array (Route 1) := singleRoutes% "3893:0;3895:0;3897:0;3896:0;3898:0;3899:0;3901\
    :0;3900:0;3902:0;3903:0;3905:0;3904:0;3906:0;3907:0;3909:0;3908:0;3910:0;3912:0;3911:0;3913:0"

/-- The route validity condition for a column of row 096. -/
abbrev RouteRow096Check (j : Fin 20) : Prop :=
  let route := (RouteRow096[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (96, 96 + j.val) = true

theorem RouteRow096OK : ∀ j : Fin 20, RouteRow096Check j :=
  Scan326337.checkRow (w := 20) RouteRow096 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (96, 96 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow096Valid (j : Fin 116) (h : 96 ≤ j.val) :
    let route := (RouteRow096[j.val - 96]?).getD default
    gluing (present := flagsPresent) (blockIndex 96, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 96 < 20 := @Nat.sub_lt_sub_right j.val 116 96 h j.isLt
  let k : Fin 20 := ⟨j.val - 96, hj⟩
  have he : 96 + (j.val - 96) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow096OK k
  unfold RouteRow096Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 96, j) hk

/-- The flag-action routes for row index 097. -/
def RouteRow097 : Array (Route 1) := singleRoutes% "3914:;3915:;3915:0;3916:;3917:;3918:;3918:0;39\
    19:;3920:;3921:;3921:0;3922:;3923:;3924:;3924:0;3925:;3926:;3926:0;3927:"

/-- The route validity condition for a column of row 097. -/
abbrev RouteRow097Check (j : Fin 19) : Prop :=
  let route := (RouteRow097[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (97, 97 + j.val) = true

theorem RouteRow097OK : ∀ j : Fin 19, RouteRow097Check j :=
  Scan326337.checkRow (w := 19) RouteRow097 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (97, 97 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow097Valid (j : Fin 116) (h : 97 ≤ j.val) :
    let route := (RouteRow097[j.val - 97]?).getD default
    gluing (present := flagsPresent) (blockIndex 97, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 97 < 19 := @Nat.sub_lt_sub_right j.val 116 97 h j.isLt
  let k : Fin 19 := ⟨j.val - 97, hj⟩
  have he : 97 + (j.val - 97) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow097OK k
  unfold RouteRow097Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 97, j) hk

/-- The flag-action routes for row index 098. -/
def RouteRow098 : Array (Route 1) := singleRoutes% "3928:;3929:;3930:;3931:;3932:;3933:;3934:;3935\
    :;3936:;3937:;3938:;3939:;3940:;3941:;3942:;3943:;3944:;3945:"

/-- The route validity condition for a column of row 098. -/
abbrev RouteRow098Check (j : Fin 18) : Prop :=
  let route := (RouteRow098[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (98, 98 + j.val) = true

theorem RouteRow098OK : ∀ j : Fin 18, RouteRow098Check j :=
  Scan326337.checkRow (w := 18) RouteRow098 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (98, 98 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow098Valid (j : Fin 116) (h : 98 ≤ j.val) :
    let route := (RouteRow098[j.val - 98]?).getD default
    gluing (present := flagsPresent) (blockIndex 98, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 98 < 18 := @Nat.sub_lt_sub_right j.val 116 98 h j.isLt
  let k : Fin 18 := ⟨j.val - 98, hj⟩
  have he : 98 + (j.val - 98) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow098OK k
  unfold RouteRow098Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 98, j) hk

/-- The flag-action routes for row index 099. -/
def RouteRow099 : Array (Route 1) := singleRoutes% "3928:0;3930:0;3931:0;3933:0;3932:0;3934:0;3935\
    :0;3937:0;3936:0;3938:0;3939:0;3941:0;3940:0;3942:0;3944:0;3943:0;3945:0"

/-- The route validity condition for a column of row 099. -/
abbrev RouteRow099Check (j : Fin 17) : Prop :=
  let route := (RouteRow099[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (99, 99 + j.val) = true

theorem RouteRow099OK : ∀ j : Fin 17, RouteRow099Check j :=
  Scan326337.checkRow (w := 17) RouteRow099 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (99, 99 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow099Valid (j : Fin 116) (h : 99 ≤ j.val) :
    let route := (RouteRow099[j.val - 99]?).getD default
    gluing (present := flagsPresent) (blockIndex 99, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 99 < 17 := @Nat.sub_lt_sub_right j.val 116 99 h j.isLt
  let k : Fin 17 := ⟨j.val - 99, hj⟩
  have he : 99 + (j.val - 99) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow099OK k
  unfold RouteRow099Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 99, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 100. -/
def RouteRow100 : Array (Route 1) := singleRoutes% "3946:;3947:;3948:;3948:0;3949:;3950:;3951:;395\
    1:0;3952:;3953:;3954:;3954:0;3955:;3956:;3956:0;3957:"

/-- The route validity condition for a column of row 100. -/
abbrev RouteRow100Check (j : Fin 16) : Prop :=
  let route := (RouteRow100[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (100, 100 + j.val) = true

theorem RouteRow100OK : ∀ j : Fin 16, RouteRow100Check j :=
  Scan326337.checkRow (w := 16) RouteRow100 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (100, 100 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow100Valid (j : Fin 116) (h : 100 ≤ j.val) :
    let route := (RouteRow100[j.val - 100]?).getD default
    gluing (present := flagsPresent) (blockIndex 100, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 100 < 16 := @Nat.sub_lt_sub_right j.val 116 100 h j.isLt
  let k : Fin 16 := ⟨j.val - 100, hj⟩
  have he : 100 + (j.val - 100) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow100OK k
  unfold RouteRow100Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 100, j) hk

/-- The flag-action routes for row index 101. -/
def RouteRow101 : Array (Route 1) := singleRoutes% "3958:;3959:;3959:0;3960:;3961:;3962:;3962:0;39\
    63:;3964:;3965:;3965:0;3966:;3967:;3967:0;3968:"

/-- The route validity condition for a column of row 101. -/
abbrev RouteRow101Check (j : Fin 15) : Prop :=
  let route := (RouteRow101[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (101, 101 + j.val) = true

theorem RouteRow101OK : ∀ j : Fin 15, RouteRow101Check j :=
  Scan326337.checkRow (w := 15) RouteRow101 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (101, 101 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow101Valid (j : Fin 116) (h : 101 ≤ j.val) :
    let route := (RouteRow101[j.val - 101]?).getD default
    gluing (present := flagsPresent) (blockIndex 101, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 101 < 15 := @Nat.sub_lt_sub_right j.val 116 101 h j.isLt
  let k : Fin 15 := ⟨j.val - 101, hj⟩
  have he : 101 + (j.val - 101) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow101OK k
  unfold RouteRow101Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 101, j) hk

/-- The flag-action routes for row index 102. -/
def RouteRow102 : Array (Route 1) := singleRoutes% "3969:;3970:;3971:;3972:;3973:;3974:;3975:;3976\
    :;3977:;3978:;3979:;3980:;3981:;3982:"

/-- The route validity condition for a column of row 102. -/
abbrev RouteRow102Check (j : Fin 14) : Prop :=
  let route := (RouteRow102[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (102, 102 + j.val) = true

theorem RouteRow102OK : ∀ j : Fin 14, RouteRow102Check j :=
  Scan326337.checkRow (w := 14) RouteRow102 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (102, 102 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow102Valid (j : Fin 116) (h : 102 ≤ j.val) :
    let route := (RouteRow102[j.val - 102]?).getD default
    gluing (present := flagsPresent) (blockIndex 102, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 102 < 14 := @Nat.sub_lt_sub_right j.val 116 102 h j.isLt
  let k : Fin 14 := ⟨j.val - 102, hj⟩
  have he : 102 + (j.val - 102) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow102OK k
  unfold RouteRow102Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 102, j) hk

/-- The flag-action routes for row index 103. -/
def RouteRow103 : Array (Route 1) := singleRoutes% "3969:0;3971:0;3972:0;3974:0;3973:0;3975:0;3976\
    :0;3978:0;3977:0;3979:0;3981:0;3980:0;3982:0"

/-- The route validity condition for a column of row 103. -/
abbrev RouteRow103Check (j : Fin 13) : Prop :=
  let route := (RouteRow103[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (103, 103 + j.val) = true

theorem RouteRow103OK : ∀ j : Fin 13, RouteRow103Check j :=
  Scan326337.checkRow (w := 13) RouteRow103 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (103, 103 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow103Valid (j : Fin 116) (h : 103 ≤ j.val) :
    let route := (RouteRow103[j.val - 103]?).getD default
    gluing (present := flagsPresent) (blockIndex 103, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 103 < 13 := @Nat.sub_lt_sub_right j.val 116 103 h j.isLt
  let k : Fin 13 := ⟨j.val - 103, hj⟩
  have he : 103 + (j.val - 103) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow103OK k
  unfold RouteRow103Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 103, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 104. -/
def RouteRow104 : Array (Route 1) := singleRoutes% "3983:;3984:;3985:;3985:0;3986:;3987:;3988:;398\
    8:0;3989:;3990:;3990:0;3991:"

/-- The route validity condition for a column of row 104. -/
abbrev RouteRow104Check (j : Fin 12) : Prop :=
  let route := (RouteRow104[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (104, 104 + j.val) = true

theorem RouteRow104OK : ∀ j : Fin 12, RouteRow104Check j :=
  Scan326337.checkRow (w := 12) RouteRow104 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (104, 104 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow104Valid (j : Fin 116) (h : 104 ≤ j.val) :
    let route := (RouteRow104[j.val - 104]?).getD default
    gluing (present := flagsPresent) (blockIndex 104, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 104 < 12 := @Nat.sub_lt_sub_right j.val 116 104 h j.isLt
  let k : Fin 12 := ⟨j.val - 104, hj⟩
  have he : 104 + (j.val - 104) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow104OK k
  unfold RouteRow104Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 104, j) hk

/-- The flag-action routes for row index 105. -/
def RouteRow105 : Array (Route 1) := singleRoutes% "3992:;3993:;3993:0;3994:;3995:;3996:;3996:0;39\
    97:;3998:;3998:0;3999:"

/-- The route validity condition for a column of row 105. -/
abbrev RouteRow105Check (j : Fin 11) : Prop :=
  let route := (RouteRow105[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (105, 105 + j.val) = true

theorem RouteRow105OK : ∀ j : Fin 11, RouteRow105Check j :=
  Scan326337.checkRow (w := 11) RouteRow105 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (105, 105 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow105Valid (j : Fin 116) (h : 105 ≤ j.val) :
    let route := (RouteRow105[j.val - 105]?).getD default
    gluing (present := flagsPresent) (blockIndex 105, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 105 < 11 := @Nat.sub_lt_sub_right j.val 116 105 h j.isLt
  let k : Fin 11 := ⟨j.val - 105, hj⟩
  have he : 105 + (j.val - 105) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow105OK k
  unfold RouteRow105Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 105, j) hk

/-- The flag-action routes for row index 106. -/
def RouteRow106 : Array (Route 1) := singleRoutes% "4000:;4001:;4002:;4003:;4004:;4005:;4006:;4007\
    :;4008:;4009:"

/-- The route validity condition for a column of row 106. -/
abbrev RouteRow106Check (j : Fin 10) : Prop :=
  let route := (RouteRow106[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (106, 106 + j.val) = true

theorem RouteRow106OK : ∀ j : Fin 10, RouteRow106Check j :=
  Scan326337.checkRow (w := 10) RouteRow106 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (106, 106 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow106Valid (j : Fin 116) (h : 106 ≤ j.val) :
    let route := (RouteRow106[j.val - 106]?).getD default
    gluing (present := flagsPresent) (blockIndex 106, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 106 < 10 := @Nat.sub_lt_sub_right j.val 116 106 h j.isLt
  let k : Fin 10 := ⟨j.val - 106, hj⟩
  have he : 106 + (j.val - 106) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow106OK k
  unfold RouteRow106Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 106, j) hk

/-- The flag-action routes for row index 107. -/
def RouteRow107 : Array (Route 1) := singleRoutes% "4000:0;4002:0;4003:0;4005:0;4004:0;4006:0;4008\
    :0;4007:0;4009:0"

/-- The route validity condition for a column of row 107. -/
abbrev RouteRow107Check (j : Fin 9) : Prop :=
  let route := (RouteRow107[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (107, 107 + j.val) = true

theorem RouteRow107OK : ∀ j : Fin 9, RouteRow107Check j :=
  Scan326337.checkRow (w := 9) RouteRow107 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (107, 107 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow107Valid (j : Fin 116) (h : 107 ≤ j.val) :
    let route := (RouteRow107[j.val - 107]?).getD default
    gluing (present := flagsPresent) (blockIndex 107, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 107 < 9 := @Nat.sub_lt_sub_right j.val 116 107 h j.isLt
  let k : Fin 9 := ⟨j.val - 107, hj⟩
  have he : 107 + (j.val - 107) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow107OK k
  unfold RouteRow107Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 107, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 108. -/
def RouteRow108 : Array (Route 1) := singleRoutes% "4010:;4011:;4012:;4012:0;4013:;4014:;4014:0;40\
    15:"

/-- The route validity condition for a column of row 108. -/
abbrev RouteRow108Check (j : Fin 8) : Prop :=
  let route := (RouteRow108[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (108, 108 + j.val) = true

theorem RouteRow108OK : ∀ j : Fin 8, RouteRow108Check j :=
  Scan326337.checkRow (w := 8) RouteRow108 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (108, 108 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow108Valid (j : Fin 116) (h : 108 ≤ j.val) :
    let route := (RouteRow108[j.val - 108]?).getD default
    gluing (present := flagsPresent) (blockIndex 108, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 108 < 8 := @Nat.sub_lt_sub_right j.val 116 108 h j.isLt
  let k : Fin 8 := ⟨j.val - 108, hj⟩
  have he : 108 + (j.val - 108) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow108OK k
  unfold RouteRow108Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 108, j) hk

/-- The flag-action routes for row index 109. -/
def RouteRow109 : Array (Route 1) := singleRoutes% "4016:;4017:;4017:0;4018:;4019:;4019:0;4020:"

/-- The route validity condition for a column of row 109. -/
abbrev RouteRow109Check (j : Fin 7) : Prop :=
  let route := (RouteRow109[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (109, 109 + j.val) = true

theorem RouteRow109OK : ∀ j : Fin 7, RouteRow109Check j :=
  Scan326337.checkRow (w := 7) RouteRow109 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (109, 109 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow109Valid (j : Fin 116) (h : 109 ≤ j.val) :
    let route := (RouteRow109[j.val - 109]?).getD default
    gluing (present := flagsPresent) (blockIndex 109, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 109 < 7 := @Nat.sub_lt_sub_right j.val 116 109 h j.isLt
  let k : Fin 7 := ⟨j.val - 109, hj⟩
  have he : 109 + (j.val - 109) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow109OK k
  unfold RouteRow109Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 109, j) hk

/-- The flag-action routes for row index 110. -/
def RouteRow110 : Array (Route 1) := singleRoutes% "4021:;4022:;4023:;4024:;4025:;4026:"

/-- The route validity condition for a column of row 110. -/
abbrev RouteRow110Check (j : Fin 6) : Prop :=
  let route := (RouteRow110[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (110, 110 + j.val) = true

theorem RouteRow110OK : ∀ j : Fin 6, RouteRow110Check j :=
  Scan326337.checkRow (w := 6) RouteRow110 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (110, 110 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow110Valid (j : Fin 116) (h : 110 ≤ j.val) :
    let route := (RouteRow110[j.val - 110]?).getD default
    gluing (present := flagsPresent) (blockIndex 110, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 110 < 6 := @Nat.sub_lt_sub_right j.val 116 110 h j.isLt
  let k : Fin 6 := ⟨j.val - 110, hj⟩
  have he : 110 + (j.val - 110) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow110OK k
  unfold RouteRow110Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 110, j) hk

/-- The flag-action routes for row index 111. -/
def RouteRow111 : Array (Route 1) := singleRoutes% "4021:0;4023:0;4025:0;4024:0;4026:0"

/-- The route validity condition for a column of row 111. -/
abbrev RouteRow111Check (j : Fin 5) : Prop :=
  let route := (RouteRow111[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (111, 111 + j.val) = true

theorem RouteRow111OK : ∀ j : Fin 5, RouteRow111Check j :=
  Scan326337.checkRow (w := 5) RouteRow111 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (111, 111 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow111Valid (j : Fin 116) (h : 111 ≤ j.val) :
    let route := (RouteRow111[j.val - 111]?).getD default
    gluing (present := flagsPresent) (blockIndex 111, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 111 < 5 := @Nat.sub_lt_sub_right j.val 116 111 h j.isLt
  let k : Fin 5 := ⟨j.val - 111, hj⟩
  have he : 111 + (j.val - 111) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow111OK k
  unfold RouteRow111Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 111, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336


open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction

/-- The flag-action routes for row index 112. -/
def RouteRow112 : Array (Route 1) := singleRoutes% "4027:;4028:;4028:0;4029:"

/-- The route validity condition for a column of row 112. -/
abbrev RouteRow112Check (j : Fin 4) : Prop :=
  let route := (RouteRow112[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (112, 112 + j.val) = true

theorem RouteRow112OK : ∀ j : Fin 4, RouteRow112Check j :=
  Scan326337.checkRow (w := 4) RouteRow112 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (112, 112 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow112Valid (j : Fin 116) (h : 112 ≤ j.val) :
    let route := (RouteRow112[j.val - 112]?).getD default
    gluing (present := flagsPresent) (blockIndex 112, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 112 < 4 := @Nat.sub_lt_sub_right j.val 116 112 h j.isLt
  let k : Fin 4 := ⟨j.val - 112, hj⟩
  have he : 112 + (j.val - 112) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow112OK k
  unfold RouteRow112Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 112, j) hk

/-- The flag-action routes for row index 113. -/
def RouteRow113 : Array (Route 1) := singleRoutes% "4030:;4031:;4032:"

/-- The route validity condition for a column of row 113. -/
abbrev RouteRow113Check (j : Fin 3) : Prop :=
  let route := (RouteRow113[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (113, 113 + j.val) = true

theorem RouteRow113OK : ∀ j : Fin 3, RouteRow113Check j :=
  Scan326337.checkRow (w := 3) RouteRow113 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (113, 113 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow113Valid (j : Fin 116) (h : 113 ≤ j.val) :
    let route := (RouteRow113[j.val - 113]?).getD default
    gluing (present := flagsPresent) (blockIndex 113, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 113 < 3 := @Nat.sub_lt_sub_right j.val 116 113 h j.isLt
  let k : Fin 3 := ⟨j.val - 113, hj⟩
  have he : 113 + (j.val - 113) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow113OK k
  unfold RouteRow113Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 113, j) hk

/-- The flag-action routes for row index 114. -/
def RouteRow114 : Array (Route 1) := singleRoutes% "4030:0;4032:0"

/-- The route validity condition for a column of row 114. -/
abbrev RouteRow114Check (j : Fin 2) : Prop :=
  let route := (RouteRow114[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (114, 114 + j.val) = true

theorem RouteRow114OK : ∀ j : Fin 2, RouteRow114Check j :=
  Scan326337.checkRow (w := 2) RouteRow114 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (114, 114 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow114Valid (j : Fin 116) (h : 114 ≤ j.val) :
    let route := (RouteRow114[j.val - 114]?).getD default
    gluing (present := flagsPresent) (blockIndex 114, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 114 < 2 := @Nat.sub_lt_sub_right j.val 116 114 h j.isLt
  let k : Fin 2 := ⟨j.val - 114, hj⟩
  have he : 114 + (j.val - 114) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow114OK k
  unfold RouteRow114Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 114, j) hk

/-- The flag-action routes for row index 115. -/
def RouteRow115 : Array (Route 1) := singleRoutes% "4033:"

/-- The route validity condition for a column of row 115. -/
abbrev RouteRow115Check (j : Fin 1) : Prop :=
  let route := (RouteRow115[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (115, 115 + j.val) = true

theorem RouteRow115OK : ∀ j : Fin 1, RouteRow115Check j :=
  Scan326337.checkRow (w := 1) RouteRow115 (fun j route =>
    packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (115, 115 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow115Valid (j : Fin 116) (h : 115 ≤ j.val) :
    let route := (RouteRow115[j.val - 115]?).getD default
    gluing (present := flagsPresent) (blockIndex 115, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 115 < 1 := @Nat.sub_lt_sub_right j.val 116 115 h j.isLt
  let k : Fin 1 := ⟨j.val - 115, hj⟩
  have he : 115 + (j.val - 115) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow115OK k
  unfold RouteRow115Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 7 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 115, j) hk

end EN.Certificate.ReplayFlagActions.Block336
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block336 -/
section
/- EN.Certificate.ReplayFlagActions.Block336.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block336



open EN.Certificate.ReplayGluingRows.Block336 VerifiedFlagAction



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
    RouteRow094, RouteRow095, RouteRow096, RouteRow097, RouteRow098, RouteRow099, RouteRow100,
    RouteRow101, RouteRow102, RouteRow103, RouteRow104, RouteRow105, RouteRow106, RouteRow107,
    RouteRow108, RouteRow109, RouteRow110, RouteRow111, RouteRow112, RouteRow113, RouteRow114,
    RouteRow115]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 116) : Route 1 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 116) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 116) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 116 (0 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (0 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((116 + 15) / 16)) i) j := by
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
theorem rowsPart1 (i : Fin (indexSliceWidth 116 (1 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (1 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((116 + 15) / 16)) i) j := by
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
theorem rowsPart2 (i : Fin (indexSliceWidth 116 (2 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (2 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((116 + 15) / 16)) i) j := by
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
theorem rowsPart3 (i : Fin (indexSliceWidth 116 (3 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (3 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (3 : Fin ((116 + 15) / 16)) i) j := by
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
theorem rowsPart4 (i : Fin (indexSliceWidth 116 (4 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (4 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (4 : Fin ((116 + 15) / 16)) i) j := by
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
theorem rowsPart5 (i : Fin (indexSliceWidth 116 (5 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (5 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (5 : Fin ((116 + 15) / 16)) i) j := by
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
  · exact RouteRow095Valid j h
theorem rowsPart6 (i : Fin (indexSliceWidth 116 (6 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (6 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (6 : Fin ((116 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow096Valid j h
  · exact RouteRow097Valid j h
  · exact RouteRow098Valid j h
  · exact RouteRow099Valid j h
  · exact RouteRow100Valid j h
  · exact RouteRow101Valid j h
  · exact RouteRow102Valid j h
  · exact RouteRow103Valid j h
  · exact RouteRow104Valid j h
  · exact RouteRow105Valid j h
  · exact RouteRow106Valid j h
  · exact RouteRow107Valid j h
  · exact RouteRow108Valid j h
  · exact RouteRow109Valid j h
  · exact RouteRow110Valid j h
  · exact RouteRow111Valid j h
theorem rowsPart7 (i : Fin (indexSliceWidth 116 (7 : Fin ((116 + 15) / 16))))
    (j : Fin 116) (h : (indexFromSlice (7 : Fin ((116 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (7 : Fin ((116 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow112Valid j h
  · exact RouteRow113Valid j h
  · exact RouteRow114Valid j h
  · exact RouteRow115Valid j h

theorem routesOK : ∀ i j : Fin 116, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h
  · exact fun i j h => rowsPart3 i j h
  · exact fun i j h => rowsPart4 i j h
  · exact fun i j h => rowsPart5 i j h
  · exact fun i j h => rowsPart6 i j h
  · exact fun i j h => rowsPart7 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 116) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 116) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block336
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block336 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block336



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block336.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block336.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block336.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block336.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block336.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block336.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block336.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block336.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block336.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block336
end
end
end
