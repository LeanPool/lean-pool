/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock315.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock315.B0005
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock315.B0009
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock315.B0013
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block315Matrix

/-! Check gluing witnesses and assemble the verified table for block 315. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block315.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block315.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315



open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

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
    Representatives3776.representativesPart, Representatives3808.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block315
end
end

/- EN.Certificate.ReplayFlagActions.Block315.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 30, 31, 28, 29, 32,
    33, 34, 35, 36, 38, 37, 39, 40, 41, 42, 15, 16, 13, 14, 17, 18, 19, 20, 21, 23, 22, 24, 25,
    26, 27, 44, 43, 45, 46, 48, 47, 50, 49, 51, 52, 53, 55, 54, 58, 59, 56, 57, 60, 61, 62, 63,
    64, 66, 65, 67, 68, 69, 70, 85, 84, 86, 87, 88, 89, 91, 90, 92, 93, 94, 95, 96, 72, 71, 73,
    74, 75, 76, 78, 77, 79, 80, 81, 82, 83, 98, 97, 99, 100, 102, 101, 103, 105, 104, 106, 107,
    108, 110, 109, 111, 113, 112, 114, 115]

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

end EN.Certificate.ReplayFlagActions.Block315
end

/- EN.Certificate.ReplayFlagActions.Block315.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315



open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction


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
    40), (0, 41), (0, 42), (0, 43), (0, 44), (0, 45), (0, 46), (0, 47), (0, 48), (0, 49), (0,
    50), (0, 51), (0, 52), (0, 53), (0, 54), (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0,
    60), (0, 61), (0, 62), (0, 63)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(0, 64), (0, 65), (0, 66), (0, 67), (0, 68), (0, 69), (0, 70), (0, 71), (0,
    72), (0, 73), (0, 74), (0, 75), (0, 76), (0, 77), (0, 78), (0, 79), (0, 80), (0, 81), (0,
    82), (0, 83), (0, 84), (0, 85), (0, 86), (0, 87), (0, 88), (0, 89), (0, 90), (0, 91), (0,
    92), (0, 93), (0, 94), (0, 95)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(0, 96), (0, 97), (0, 98), (0, 99), (0, 100), (0, 101), (0, 102), (0, 103),
    (0, 104), (0, 105), (0, 106), (0, 107), (0, 108), (0, 109), (0, 110), (0, 111), (0, 112),
    (0, 113), (0, 114), (0, 115), (2, 2), (2, 3), (2, 4), (2, 5), (2, 8), (2, 9), (2, 10), (2,
    11), (2, 12), (2, 13), (2, 14), (2, 15)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(2, 16), (2, 17), (2, 18), (2, 19), (2, 20), (2, 21), (2, 22), (2, 23), (2,
    24), (2, 25), (2, 26), (2, 27), (2, 43), (2, 45), (2, 46), (2, 47), (2, 49), (2, 51), (2,
    52), (2, 53), (2, 54), (2, 56), (2, 57), (2, 60), (2, 61), (2, 62), (2, 63), (2, 64), (2,
    65), (2, 67), (2, 68), (2, 69)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(2, 70), (2, 71), (2, 72), (2, 73), (2, 74), (2, 75), (2, 76), (2, 77), (2,
    78), (2, 79), (2, 80), (2, 81), (2, 82), (2, 83), (2, 97), (2, 99), (2, 100), (2, 101), (2,
    103), (2, 104), (2, 106), (2, 107), (2, 108), (2, 109), (2, 111), (2, 112), (2, 114), (2,
    115), (3, 3), (3, 4), (3, 5), (3, 8)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16), (3,
    17), (3, 18), (3, 19), (3, 20), (3, 21), (3, 22), (3, 23), (3, 24), (3, 25), (3, 26), (3,
    27), (3, 43), (3, 45), (3, 46), (3, 47), (3, 49), (3, 51), (3, 52), (3, 53), (3, 54), (3,
    56), (3, 57), (3, 60), (3, 61)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := Representatives0224.representativesPart
  coordinates := #[(3, 62), (3, 63), (3, 64), (3, 65), (3, 67), (3, 68), (3, 69), (3, 70), (3,
    71), (3, 72), (3, 73), (3, 74), (3, 75), (3, 76), (3, 77), (3, 78), (3, 79), (3, 80), (3,
    81), (3, 82), (3, 83), (3, 97), (3, 99), (3, 100), (3, 101), (3, 103), (3, 104), (3, 106),
    (3, 107), (3, 108), (3, 109), (3, 111)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0256 of the chunked certificate array. -/
def page0256 : RepresentativePage block root flagsPresent where
  representatives := Representatives0256.representativesPart
  coordinates := #[(3, 112), (3, 114), (3, 115), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9),
    (4, 10), (4, 11), (4, 12), (4, 13), (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (4, 19),
    (4, 20), (4, 21), (4, 22), (4, 23), (4, 24), (4, 25), (4, 26), (4, 27), (4, 28), (4, 29),
    (4, 30), (4, 31), (4, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0288 of the chunked certificate array. -/
def page0288 : RepresentativePage block root flagsPresent where
  representatives := Representatives0288.representativesPart
  coordinates := #[(4, 33), (4, 34), (4, 35), (4, 36), (4, 37), (4, 38), (4, 39), (4, 40), (4,
    41), (4, 42), (4, 43), (4, 44), (4, 45), (4, 46), (4, 47), (4, 48), (4, 49), (4, 50), (4,
    51), (4, 52), (4, 53), (4, 54), (4, 55), (4, 56), (4, 57), (4, 58), (4, 59), (4, 60), (4,
    61), (4, 62), (4, 63), (4, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0320 of the chunked certificate array. -/
def page0320 : RepresentativePage block root flagsPresent where
  representatives := Representatives0320.representativesPart
  coordinates := #[(4, 65), (4, 66), (4, 67), (4, 68), (4, 69), (4, 70), (4, 71), (4, 72), (4,
    73), (4, 74), (4, 75), (4, 76), (4, 77), (4, 78), (4, 79), (4, 80), (4, 81), (4, 82), (4,
    83), (4, 84), (4, 85), (4, 86), (4, 87), (4, 88), (4, 89), (4, 90), (4, 91), (4, 92), (4,
    93), (4, 94), (4, 95), (4, 96)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0352 of the chunked certificate array. -/
def page0352 : RepresentativePage block root flagsPresent where
  representatives := Representatives0352.representativesPart
  coordinates := #[(4, 97), (4, 98), (4, 99), (4, 100), (4, 101), (4, 102), (4, 103), (4, 104),
    (4, 105), (4, 106), (4, 107), (4, 108), (4, 109), (4, 110), (4, 111), (4, 112), (4, 113),
    (4, 114), (4, 115), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5,
    13), (5, 14), (5, 15), (5, 16), (5, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0384 of the chunked certificate array. -/
def page0384 : RepresentativePage block root flagsPresent where
  representatives := Representatives0384.representativesPart
  coordinates := #[(5, 18), (5, 19), (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25), (5,
    26), (5, 27), (5, 28), (5, 29), (5, 30), (5, 31), (5, 32), (5, 33), (5, 34), (5, 35), (5,
    36), (5, 37), (5, 38), (5, 39), (5, 40), (5, 41), (5, 42), (5, 43), (5, 44), (5, 45), (5,
    46), (5, 47), (5, 48), (5, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0416 of the chunked certificate array. -/
def page0416 : RepresentativePage block root flagsPresent where
  representatives := Representatives0416.representativesPart
  coordinates := #[(5, 50), (5, 51), (5, 52), (5, 53), (5, 54), (5, 55), (5, 56), (5, 57), (5,
    58), (5, 59), (5, 60), (5, 61), (5, 62), (5, 63), (5, 64), (5, 65), (5, 66), (5, 67), (5,
    68), (5, 69), (5, 70), (5, 71), (5, 72), (5, 73), (5, 74), (5, 75), (5, 76), (5, 77), (5,
    78), (5, 79), (5, 80), (5, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0448 of the chunked certificate array. -/
def page0448 : RepresentativePage block root flagsPresent where
  representatives := Representatives0448.representativesPart
  coordinates := #[(5, 82), (5, 83), (5, 84), (5, 85), (5, 86), (5, 87), (5, 88), (5, 89), (5,
    90), (5, 91), (5, 92), (5, 93), (5, 94), (5, 95), (5, 96), (5, 97), (5, 98), (5, 99), (5,
    100), (5, 101), (5, 102), (5, 103), (5, 104), (5, 105), (5, 106), (5, 107), (5, 108), (5,
    109), (5, 110), (5, 111), (5, 112), (5, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0480 of the chunked certificate array. -/
def page0480 : RepresentativePage block root flagsPresent where
  representatives := Representatives0480.representativesPart
  coordinates := #[(5, 114), (5, 115), (8, 8), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8,
    14), (8, 15), (8, 16), (8, 17), (8, 18), (8, 19), (8, 20), (8, 21), (8, 22), (8, 23), (8,
    24), (8, 25), (8, 26), (8, 27), (8, 43), (8, 45), (8, 46), (8, 47), (8, 49), (8, 51), (8,
    52), (8, 53), (8, 54), (8, 56)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0512 of the chunked certificate array. -/
def page0512 : RepresentativePage block root flagsPresent where
  representatives := Representatives0512.representativesPart
  coordinates := #[(8, 57), (8, 60), (8, 61), (8, 62), (8, 63), (8, 64), (8, 65), (8, 67), (8,
    68), (8, 69), (8, 70), (8, 71), (8, 72), (8, 73), (8, 74), (8, 75), (8, 76), (8, 77), (8,
    78), (8, 79), (8, 80), (8, 81), (8, 82), (8, 83), (8, 97), (8, 99), (8, 100), (8, 101), (8,
    103), (8, 104), (8, 106), (8, 107)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0544 of the chunked certificate array. -/
def page0544 : RepresentativePage block root flagsPresent where
  representatives := Representatives0544.representativesPart
  coordinates := #[(8, 108), (8, 109), (8, 111), (8, 112), (8, 114), (8, 115), (9, 9), (9, 10),
    (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 18), (9, 19), (9, 20),
    (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9, 26), (9, 27), (9, 43), (9, 45), (9, 46),
    (9, 47), (9, 49), (9, 51), (9, 52)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0576 of the chunked certificate array. -/
def page0576 : RepresentativePage block root flagsPresent where
  representatives := Representatives0576.representativesPart
  coordinates := #[(9, 53), (9, 54), (9, 56), (9, 57), (9, 60), (9, 61), (9, 62), (9, 63), (9,
    64), (9, 65), (9, 67), (9, 68), (9, 69), (9, 70), (9, 71), (9, 72), (9, 73), (9, 74), (9,
    75), (9, 76), (9, 77), (9, 78), (9, 79), (9, 80), (9, 81), (9, 82), (9, 83), (9, 97), (9,
    99), (9, 100), (9, 101), (9, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0608 of the chunked certificate array. -/
def page0608 : RepresentativePage block root flagsPresent where
  representatives := Representatives0608.representativesPart
  coordinates := #[(9, 104), (9, 106), (9, 107), (9, 108), (9, 109), (9, 111), (9, 112), (9,
    114), (9, 115), (10, 10), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10,
    17), (10, 18), (10, 19), (10, 20), (10, 21), (10, 22), (10, 23), (10, 24), (10, 25), (10,
    26), (10, 27), (10, 43), (10, 45), (10, 46), (10, 47), (10, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0640 of the chunked certificate array. -/
def page0640 : RepresentativePage block root flagsPresent where
  representatives := Representatives0640.representativesPart
  coordinates := #[(10, 51), (10, 52), (10, 53), (10, 54), (10, 56), (10, 57), (10, 60), (10,
    61), (10, 62), (10, 63), (10, 64), (10, 65), (10, 67), (10, 68), (10, 69), (10, 70), (10,
    71), (10, 72), (10, 73), (10, 74), (10, 75), (10, 76), (10, 77), (10, 78), (10, 79), (10,
    80), (10, 81), (10, 82), (10, 83), (10, 97), (10, 99), (10, 100)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0672 of the chunked certificate array. -/
def page0672 : RepresentativePage block root flagsPresent where
  representatives := Representatives0672.representativesPart
  coordinates := #[(10, 101), (10, 103), (10, 104), (10, 106), (10, 107), (10, 108), (10, 109),
    (10, 111), (10, 112), (10, 114), (10, 115), (11, 11), (11, 12), (11, 13), (11, 14), (11,
    15), (11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11,
    24), (11, 25), (11, 26), (11, 27), (11, 43), (11, 45), (11, 46), (11, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0704 of the chunked certificate array. -/
def page0704 : RepresentativePage block root flagsPresent where
  representatives := Representatives0704.representativesPart
  coordinates := #[(11, 49), (11, 51), (11, 52), (11, 53), (11, 54), (11, 56), (11, 57), (11,
    60), (11, 61), (11, 62), (11, 63), (11, 64), (11, 65), (11, 67), (11, 68), (11, 69), (11,
    70), (11, 71), (11, 72), (11, 73), (11, 74), (11, 75), (11, 76), (11, 77), (11, 78), (11,
    79), (11, 80), (11, 81), (11, 82), (11, 83), (11, 97), (11, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0736 of the chunked certificate array. -/
def page0736 : RepresentativePage block root flagsPresent where
  representatives := Representatives0736.representativesPart
  coordinates := #[(11, 100), (11, 101), (11, 103), (11, 104), (11, 106), (11, 107), (11, 108),
    (11, 109), (11, 111), (11, 112), (11, 114), (11, 115), (12, 12), (12, 13), (12, 14), (12,
    15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (12,
    24), (12, 25), (12, 26), (12, 27), (12, 43), (12, 45), (12, 46), (12, 47)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0768 of the chunked certificate array. -/
def page0768 : RepresentativePage block root flagsPresent where
  representatives := Representatives0768.representativesPart
  coordinates := #[(12, 49), (12, 51), (12, 52), (12, 53), (12, 54), (12, 56), (12, 57), (12,
    60), (12, 61), (12, 62), (12, 63), (12, 64), (12, 65), (12, 67), (12, 68), (12, 69), (12,
    70), (12, 71), (12, 72), (12, 73), (12, 74), (12, 75), (12, 76), (12, 77), (12, 78), (12,
    79), (12, 80), (12, 81), (12, 82), (12, 83), (12, 97), (12, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0800 of the chunked certificate array. -/
def page0800 : RepresentativePage block root flagsPresent where
  representatives := Representatives0800.representativesPart
  coordinates := #[(12, 100), (12, 101), (12, 103), (12, 104), (12, 106), (12, 107), (12, 108),
    (12, 109), (12, 111), (12, 112), (12, 114), (12, 115), (13, 13), (13, 14), (13, 15), (13,
    16), (13, 17), (13, 18), (13, 19), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13,
    25), (13, 26), (13, 27), (13, 28), (13, 29), (13, 30), (13, 31), (13, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0832 of the chunked certificate array. -/
def page0832 : RepresentativePage block root flagsPresent where
  representatives := Representatives0832.representativesPart
  coordinates := #[(13, 33), (13, 34), (13, 35), (13, 36), (13, 37), (13, 38), (13, 39), (13,
    40), (13, 41), (13, 42), (13, 43), (13, 44), (13, 45), (13, 46), (13, 47), (13, 48), (13,
    49), (13, 50), (13, 51), (13, 52), (13, 53), (13, 54), (13, 55), (13, 56), (13, 57), (13,
    58), (13, 59), (13, 60), (13, 61), (13, 62), (13, 63), (13, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0864 of the chunked certificate array. -/
def page0864 : RepresentativePage block root flagsPresent where
  representatives := Representatives0864.representativesPart
  coordinates := #[(13, 65), (13, 66), (13, 67), (13, 68), (13, 69), (13, 70), (13, 71), (13,
    72), (13, 73), (13, 74), (13, 75), (13, 76), (13, 77), (13, 78), (13, 79), (13, 80), (13,
    81), (13, 82), (13, 83), (13, 84), (13, 85), (13, 86), (13, 87), (13, 88), (13, 89), (13,
    90), (13, 91), (13, 92), (13, 93), (13, 94), (13, 95), (13, 96)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0896 of the chunked certificate array. -/
def page0896 : RepresentativePage block root flagsPresent where
  representatives := Representatives0896.representativesPart
  coordinates := #[(13, 97), (13, 98), (13, 99), (13, 100), (13, 101), (13, 102), (13, 103),
    (13, 104), (13, 105), (13, 106), (13, 107), (13, 108), (13, 109), (13, 110), (13, 111), (13,
    112), (13, 113), (13, 114), (13, 115), (14, 14), (14, 15), (14, 16), (14, 17), (14, 18),
    (14, 19), (14, 20), (14, 21), (14, 22), (14, 23), (14, 24), (14, 25), (14, 26)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0928 of the chunked certificate array. -/
def page0928 : RepresentativePage block root flagsPresent where
  representatives := Representatives0928.representativesPart
  coordinates := #[(14, 27), (14, 28), (14, 29), (14, 30), (14, 31), (14, 32), (14, 33), (14,
    34), (14, 35), (14, 36), (14, 37), (14, 38), (14, 39), (14, 40), (14, 41), (14, 42), (14,
    43), (14, 44), (14, 45), (14, 46), (14, 47), (14, 48), (14, 49), (14, 50), (14, 51), (14,
    52), (14, 53), (14, 54), (14, 55), (14, 56), (14, 57), (14, 58)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0960 of the chunked certificate array. -/
def page0960 : RepresentativePage block root flagsPresent where
  representatives := Representatives0960.representativesPart
  coordinates := #[(14, 59), (14, 60), (14, 61), (14, 62), (14, 63), (14, 64), (14, 65), (14,
    66), (14, 67), (14, 68), (14, 69), (14, 70), (14, 71), (14, 72), (14, 73), (14, 74), (14,
    75), (14, 76), (14, 77), (14, 78), (14, 79), (14, 80), (14, 81), (14, 82), (14, 83), (14,
    84), (14, 85), (14, 86), (14, 87), (14, 88), (14, 89), (14, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0992 of the chunked certificate array. -/
def page0992 : RepresentativePage block root flagsPresent where
  representatives := Representatives0992.representativesPart
  coordinates := #[(14, 91), (14, 92), (14, 93), (14, 94), (14, 95), (14, 96), (14, 97), (14,
    98), (14, 99), (14, 100), (14, 101), (14, 102), (14, 103), (14, 104), (14, 105), (14, 106),
    (14, 107), (14, 108), (14, 109), (14, 110), (14, 111), (14, 112), (14, 113), (14, 114), (14,
    115), (15, 15), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1024 of the chunked certificate array. -/
def page1024 : RepresentativePage block root flagsPresent where
  representatives := Representatives1024.representativesPart
  coordinates := #[(15, 22), (15, 23), (15, 24), (15, 25), (15, 26), (15, 27), (15, 28), (15,
    29), (15, 30), (15, 31), (15, 32), (15, 33), (15, 34), (15, 35), (15, 36), (15, 37), (15,
    38), (15, 39), (15, 40), (15, 41), (15, 42), (15, 43), (15, 44), (15, 45), (15, 46), (15,
    47), (15, 48), (15, 49), (15, 50), (15, 51), (15, 52), (15, 53)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1056 of the chunked certificate array. -/
def page1056 : RepresentativePage block root flagsPresent where
  representatives := Representatives1056.representativesPart
  coordinates := #[(15, 54), (15, 55), (15, 56), (15, 57), (15, 58), (15, 59), (15, 60), (15,
    61), (15, 62), (15, 63), (15, 64), (15, 65), (15, 66), (15, 67), (15, 68), (15, 69), (15,
    70), (15, 71), (15, 72), (15, 73), (15, 74), (15, 75), (15, 76), (15, 77), (15, 78), (15,
    79), (15, 80), (15, 81), (15, 82), (15, 83), (15, 84), (15, 85)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1088 of the chunked certificate array. -/
def page1088 : RepresentativePage block root flagsPresent where
  representatives := Representatives1088.representativesPart
  coordinates := #[(15, 86), (15, 87), (15, 88), (15, 89), (15, 90), (15, 91), (15, 92), (15,
    93), (15, 94), (15, 95), (15, 96), (15, 97), (15, 98), (15, 99), (15, 100), (15, 101), (15,
    102), (15, 103), (15, 104), (15, 105), (15, 106), (15, 107), (15, 108), (15, 109), (15,
    110), (15, 111), (15, 112), (15, 113), (15, 114), (15, 115), (16, 16), (16, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1120 of the chunked certificate array. -/
def page1120 : RepresentativePage block root flagsPresent where
  representatives := Representatives1120.representativesPart
  coordinates := #[(16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (16, 24), (16,
    25), (16, 26), (16, 27), (16, 28), (16, 29), (16, 30), (16, 31), (16, 32), (16, 33), (16,
    34), (16, 35), (16, 36), (16, 37), (16, 38), (16, 39), (16, 40), (16, 41), (16, 42), (16,
    43), (16, 44), (16, 45), (16, 46), (16, 47), (16, 48), (16, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1152 of the chunked certificate array. -/
def page1152 : RepresentativePage block root flagsPresent where
  representatives := Representatives1152.representativesPart
  coordinates := #[(16, 50), (16, 51), (16, 52), (16, 53), (16, 54), (16, 55), (16, 56), (16,
    57), (16, 58), (16, 59), (16, 60), (16, 61), (16, 62), (16, 63), (16, 64), (16, 65), (16,
    66), (16, 67), (16, 68), (16, 69), (16, 70), (16, 71), (16, 72), (16, 73), (16, 74), (16,
    75), (16, 76), (16, 77), (16, 78), (16, 79), (16, 80), (16, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1184 of the chunked certificate array. -/
def page1184 : RepresentativePage block root flagsPresent where
  representatives := Representatives1184.representativesPart
  coordinates := #[(16, 82), (16, 83), (16, 84), (16, 85), (16, 86), (16, 87), (16, 88), (16,
    89), (16, 90), (16, 91), (16, 92), (16, 93), (16, 94), (16, 95), (16, 96), (16, 97), (16,
    98), (16, 99), (16, 100), (16, 101), (16, 102), (16, 103), (16, 104), (16, 105), (16, 106),
    (16, 107), (16, 108), (16, 109), (16, 110), (16, 111), (16, 112), (16, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1216 of the chunked certificate array. -/
def page1216 : RepresentativePage block root flagsPresent where
  representatives := Representatives1216.representativesPart
  coordinates := #[(16, 114), (16, 115), (17, 17), (17, 18), (17, 19), (17, 20), (17, 21), (17,
    22), (17, 23), (17, 24), (17, 25), (17, 26), (17, 27), (17, 28), (17, 29), (17, 30), (17,
    31), (17, 32), (17, 33), (17, 34), (17, 35), (17, 36), (17, 37), (17, 38), (17, 39), (17,
    40), (17, 41), (17, 42), (17, 43), (17, 44), (17, 45), (17, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1248 of the chunked certificate array. -/
def page1248 : RepresentativePage block root flagsPresent where
  representatives := Representatives1248.representativesPart
  coordinates := #[(17, 47), (17, 48), (17, 49), (17, 50), (17, 51), (17, 52), (17, 53), (17,
    54), (17, 55), (17, 56), (17, 57), (17, 58), (17, 59), (17, 60), (17, 61), (17, 62), (17,
    63), (17, 64), (17, 65), (17, 66), (17, 67), (17, 68), (17, 69), (17, 70), (17, 71), (17,
    72), (17, 73), (17, 74), (17, 75), (17, 76), (17, 77), (17, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1280 of the chunked certificate array. -/
def page1280 : RepresentativePage block root flagsPresent where
  representatives := Representatives1280.representativesPart
  coordinates := #[(17, 79), (17, 80), (17, 81), (17, 82), (17, 83), (17, 84), (17, 85), (17,
    86), (17, 87), (17, 88), (17, 89), (17, 90), (17, 91), (17, 92), (17, 93), (17, 94), (17,
    95), (17, 96), (17, 97), (17, 98), (17, 99), (17, 100), (17, 101), (17, 102), (17, 103),
    (17, 104), (17, 105), (17, 106), (17, 107), (17, 108), (17, 109), (17, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1312 of the chunked certificate array. -/
def page1312 : RepresentativePage block root flagsPresent where
  representatives := Representatives1312.representativesPart
  coordinates := #[(17, 111), (17, 112), (17, 113), (17, 114), (17, 115), (18, 18), (18, 19),
    (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18, 25), (18, 26), (18, 27), (18, 28),
    (18, 29), (18, 30), (18, 31), (18, 32), (18, 33), (18, 34), (18, 35), (18, 36), (18, 37),
    (18, 38), (18, 39), (18, 40), (18, 41), (18, 42), (18, 43), (18, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1344 of the chunked certificate array. -/
def page1344 : RepresentativePage block root flagsPresent where
  representatives := Representatives1344.representativesPart
  coordinates := #[(18, 45), (18, 46), (18, 47), (18, 48), (18, 49), (18, 50), (18, 51), (18,
    52), (18, 53), (18, 54), (18, 55), (18, 56), (18, 57), (18, 58), (18, 59), (18, 60), (18,
    61), (18, 62), (18, 63), (18, 64), (18, 65), (18, 66), (18, 67), (18, 68), (18, 69), (18,
    70), (18, 71), (18, 72), (18, 73), (18, 74), (18, 75), (18, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1376 of the chunked certificate array. -/
def page1376 : RepresentativePage block root flagsPresent where
  representatives := Representatives1376.representativesPart
  coordinates := #[(18, 77), (18, 78), (18, 79), (18, 80), (18, 81), (18, 82), (18, 83), (18,
    84), (18, 85), (18, 86), (18, 87), (18, 88), (18, 89), (18, 90), (18, 91), (18, 92), (18,
    93), (18, 94), (18, 95), (18, 96), (18, 97), (18, 98), (18, 99), (18, 100), (18, 101), (18,
    102), (18, 103), (18, 104), (18, 105), (18, 106), (18, 107), (18, 108)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1408 of the chunked certificate array. -/
def page1408 : RepresentativePage block root flagsPresent where
  representatives := Representatives1408.representativesPart
  coordinates := #[(18, 109), (18, 110), (18, 111), (18, 112), (18, 113), (18, 114), (18, 115),
    (19, 19), (19, 20), (19, 21), (19, 22), (19, 23), (19, 24), (19, 25), (19, 26), (19, 27),
    (19, 28), (19, 29), (19, 30), (19, 31), (19, 32), (19, 33), (19, 34), (19, 35), (19, 36),
    (19, 37), (19, 38), (19, 39), (19, 40), (19, 41), (19, 42), (19, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1440 of the chunked certificate array. -/
def page1440 : RepresentativePage block root flagsPresent where
  representatives := Representatives1440.representativesPart
  coordinates := #[(19, 44), (19, 45), (19, 46), (19, 47), (19, 48), (19, 49), (19, 50), (19,
    51), (19, 52), (19, 53), (19, 54), (19, 55), (19, 56), (19, 57), (19, 58), (19, 59), (19,
    60), (19, 61), (19, 62), (19, 63), (19, 64), (19, 65), (19, 66), (19, 67), (19, 68), (19,
    69), (19, 70), (19, 71), (19, 72), (19, 73), (19, 74), (19, 75)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1472 of the chunked certificate array. -/
def page1472 : RepresentativePage block root flagsPresent where
  representatives := Representatives1472.representativesPart
  coordinates := #[(19, 76), (19, 77), (19, 78), (19, 79), (19, 80), (19, 81), (19, 82), (19,
    83), (19, 84), (19, 85), (19, 86), (19, 87), (19, 88), (19, 89), (19, 90), (19, 91), (19,
    92), (19, 93), (19, 94), (19, 95), (19, 96), (19, 97), (19, 98), (19, 99), (19, 100), (19,
    101), (19, 102), (19, 103), (19, 104), (19, 105), (19, 106), (19, 107)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1504 of the chunked certificate array. -/
def page1504 : RepresentativePage block root flagsPresent where
  representatives := Representatives1504.representativesPart
  coordinates := #[(19, 108), (19, 109), (19, 110), (19, 111), (19, 112), (19, 113), (19, 114),
    (19, 115), (20, 20), (20, 21), (20, 22), (20, 23), (20, 24), (20, 25), (20, 26), (20, 27),
    (20, 28), (20, 29), (20, 30), (20, 31), (20, 32), (20, 33), (20, 34), (20, 35), (20, 36),
    (20, 37), (20, 38), (20, 39), (20, 40), (20, 41), (20, 42), (20, 43)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1536 of the chunked certificate array. -/
def page1536 : RepresentativePage block root flagsPresent where
  representatives := Representatives1536.representativesPart
  coordinates := #[(20, 44), (20, 45), (20, 46), (20, 47), (20, 48), (20, 49), (20, 50), (20,
    51), (20, 52), (20, 53), (20, 54), (20, 55), (20, 56), (20, 57), (20, 58), (20, 59), (20,
    60), (20, 61), (20, 62), (20, 63), (20, 64), (20, 65), (20, 66), (20, 67), (20, 68), (20,
    69), (20, 70), (20, 71), (20, 72), (20, 73), (20, 74), (20, 75)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1568 of the chunked certificate array. -/
def page1568 : RepresentativePage block root flagsPresent where
  representatives := Representatives1568.representativesPart
  coordinates := #[(20, 76), (20, 77), (20, 78), (20, 79), (20, 80), (20, 81), (20, 82), (20,
    83), (20, 84), (20, 85), (20, 86), (20, 87), (20, 88), (20, 89), (20, 90), (20, 91), (20,
    92), (20, 93), (20, 94), (20, 95), (20, 96), (20, 97), (20, 98), (20, 99), (20, 100), (20,
    101), (20, 102), (20, 103), (20, 104), (20, 105), (20, 106), (20, 107)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1600 of the chunked certificate array. -/
def page1600 : RepresentativePage block root flagsPresent where
  representatives := Representatives1600.representativesPart
  coordinates := #[(20, 108), (20, 109), (20, 110), (20, 111), (20, 112), (20, 113), (20, 114),
    (20, 115), (21, 21), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (21, 27), (21, 28),
    (21, 29), (21, 30), (21, 31), (21, 32), (21, 33), (21, 34), (21, 35), (21, 36), (21, 37),
    (21, 38), (21, 39), (21, 40), (21, 41), (21, 42), (21, 43), (21, 44)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1632 of the chunked certificate array. -/
def page1632 : RepresentativePage block root flagsPresent where
  representatives := Representatives1632.representativesPart
  coordinates := #[(21, 45), (21, 46), (21, 47), (21, 48), (21, 49), (21, 50), (21, 51), (21,
    52), (21, 53), (21, 54), (21, 55), (21, 56), (21, 57), (21, 58), (21, 59), (21, 60), (21,
    61), (21, 62), (21, 63), (21, 64), (21, 65), (21, 66), (21, 67), (21, 68), (21, 69), (21,
    70), (21, 71), (21, 72), (21, 73), (21, 74), (21, 75), (21, 76)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1664 of the chunked certificate array. -/
def page1664 : RepresentativePage block root flagsPresent where
  representatives := Representatives1664.representativesPart
  coordinates := #[(21, 77), (21, 78), (21, 79), (21, 80), (21, 81), (21, 82), (21, 83), (21,
    84), (21, 85), (21, 86), (21, 87), (21, 88), (21, 89), (21, 90), (21, 91), (21, 92), (21,
    93), (21, 94), (21, 95), (21, 96), (21, 97), (21, 98), (21, 99), (21, 100), (21, 101), (21,
    102), (21, 103), (21, 104), (21, 105), (21, 106), (21, 107), (21, 108)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1696 of the chunked certificate array. -/
def page1696 : RepresentativePage block root flagsPresent where
  representatives := Representatives1696.representativesPart
  coordinates := #[(21, 109), (21, 110), (21, 111), (21, 112), (21, 113), (21, 114), (21, 115),
    (22, 22), (22, 23), (22, 24), (22, 25), (22, 26), (22, 27), (22, 28), (22, 29), (22, 30),
    (22, 31), (22, 32), (22, 33), (22, 34), (22, 35), (22, 36), (22, 37), (22, 38), (22, 39),
    (22, 40), (22, 41), (22, 42), (22, 43), (22, 44), (22, 45), (22, 46)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1728 of the chunked certificate array. -/
def page1728 : RepresentativePage block root flagsPresent where
  representatives := Representatives1728.representativesPart
  coordinates := #[(22, 47), (22, 48), (22, 49), (22, 50), (22, 51), (22, 52), (22, 53), (22,
    54), (22, 55), (22, 56), (22, 57), (22, 58), (22, 59), (22, 60), (22, 61), (22, 62), (22,
    63), (22, 64), (22, 65), (22, 66), (22, 67), (22, 68), (22, 69), (22, 70), (22, 71), (22,
    72), (22, 73), (22, 74), (22, 75), (22, 76), (22, 77), (22, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1760 of the chunked certificate array. -/
def page1760 : RepresentativePage block root flagsPresent where
  representatives := Representatives1760.representativesPart
  coordinates := #[(22, 79), (22, 80), (22, 81), (22, 82), (22, 83), (22, 84), (22, 85), (22,
    86), (22, 87), (22, 88), (22, 89), (22, 90), (22, 91), (22, 92), (22, 93), (22, 94), (22,
    95), (22, 96), (22, 97), (22, 98), (22, 99), (22, 100), (22, 101), (22, 102), (22, 103),
    (22, 104), (22, 105), (22, 106), (22, 107), (22, 108), (22, 109), (22, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1792 of the chunked certificate array. -/
def page1792 : RepresentativePage block root flagsPresent where
  representatives := Representatives1792.representativesPart
  coordinates := #[(22, 111), (22, 112), (22, 113), (22, 114), (22, 115), (23, 23), (23, 24),
    (23, 25), (23, 26), (23, 27), (23, 28), (23, 29), (23, 30), (23, 31), (23, 32), (23, 33),
    (23, 34), (23, 35), (23, 36), (23, 37), (23, 38), (23, 39), (23, 40), (23, 41), (23, 42),
    (23, 43), (23, 44), (23, 45), (23, 46), (23, 47), (23, 48), (23, 49)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1824 of the chunked certificate array. -/
def page1824 : RepresentativePage block root flagsPresent where
  representatives := Representatives1824.representativesPart
  coordinates := #[(23, 50), (23, 51), (23, 52), (23, 53), (23, 54), (23, 55), (23, 56), (23,
    57), (23, 58), (23, 59), (23, 60), (23, 61), (23, 62), (23, 63), (23, 64), (23, 65), (23,
    66), (23, 67), (23, 68), (23, 69), (23, 70), (23, 71), (23, 72), (23, 73), (23, 74), (23,
    75), (23, 76), (23, 77), (23, 78), (23, 79), (23, 80), (23, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1856 of the chunked certificate array. -/
def page1856 : RepresentativePage block root flagsPresent where
  representatives := Representatives1856.representativesPart
  coordinates := #[(23, 82), (23, 83), (23, 84), (23, 85), (23, 86), (23, 87), (23, 88), (23,
    89), (23, 90), (23, 91), (23, 92), (23, 93), (23, 94), (23, 95), (23, 96), (23, 97), (23,
    98), (23, 99), (23, 100), (23, 101), (23, 102), (23, 103), (23, 104), (23, 105), (23, 106),
    (23, 107), (23, 108), (23, 109), (23, 110), (23, 111), (23, 112), (23, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1888 of the chunked certificate array. -/
def page1888 : RepresentativePage block root flagsPresent where
  representatives := Representatives1888.representativesPart
  coordinates := #[(23, 114), (23, 115), (24, 24), (24, 25), (24, 26), (24, 27), (24, 28), (24,
    29), (24, 30), (24, 31), (24, 32), (24, 33), (24, 34), (24, 35), (24, 36), (24, 37), (24,
    38), (24, 39), (24, 40), (24, 41), (24, 42), (24, 43), (24, 44), (24, 45), (24, 46), (24,
    47), (24, 48), (24, 49), (24, 50), (24, 51), (24, 52), (24, 53)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1920 of the chunked certificate array. -/
def page1920 : RepresentativePage block root flagsPresent where
  representatives := Representatives1920.representativesPart
  coordinates := #[(24, 54), (24, 55), (24, 56), (24, 57), (24, 58), (24, 59), (24, 60), (24,
    61), (24, 62), (24, 63), (24, 64), (24, 65), (24, 66), (24, 67), (24, 68), (24, 69), (24,
    70), (24, 71), (24, 72), (24, 73), (24, 74), (24, 75), (24, 76), (24, 77), (24, 78), (24,
    79), (24, 80), (24, 81), (24, 82), (24, 83), (24, 84), (24, 85)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1952 of the chunked certificate array. -/
def page1952 : RepresentativePage block root flagsPresent where
  representatives := Representatives1952.representativesPart
  coordinates := #[(24, 86), (24, 87), (24, 88), (24, 89), (24, 90), (24, 91), (24, 92), (24,
    93), (24, 94), (24, 95), (24, 96), (24, 97), (24, 98), (24, 99), (24, 100), (24, 101), (24,
    102), (24, 103), (24, 104), (24, 105), (24, 106), (24, 107), (24, 108), (24, 109), (24,
    110), (24, 111), (24, 112), (24, 113), (24, 114), (24, 115), (25, 25), (25, 26)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 1984 of the chunked certificate array. -/
def page1984 : RepresentativePage block root flagsPresent where
  representatives := Representatives1984.representativesPart
  coordinates := #[(25, 27), (25, 28), (25, 29), (25, 30), (25, 31), (25, 32), (25, 33), (25,
    34), (25, 35), (25, 36), (25, 37), (25, 38), (25, 39), (25, 40), (25, 41), (25, 42), (25,
    43), (25, 44), (25, 45), (25, 46), (25, 47), (25, 48), (25, 49), (25, 50), (25, 51), (25,
    52), (25, 53), (25, 54), (25, 55), (25, 56), (25, 57), (25, 58)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2016 of the chunked certificate array. -/
def page2016 : RepresentativePage block root flagsPresent where
  representatives := Representatives2016.representativesPart
  coordinates := #[(25, 59), (25, 60), (25, 61), (25, 62), (25, 63), (25, 64), (25, 65), (25,
    66), (25, 67), (25, 68), (25, 69), (25, 70), (25, 71), (25, 72), (25, 73), (25, 74), (25,
    75), (25, 76), (25, 77), (25, 78), (25, 79), (25, 80), (25, 81), (25, 82), (25, 83), (25,
    84), (25, 85), (25, 86), (25, 87), (25, 88), (25, 89), (25, 90)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2048 of the chunked certificate array. -/
def page2048 : RepresentativePage block root flagsPresent where
  representatives := Representatives2048.representativesPart
  coordinates := #[(25, 91), (25, 92), (25, 93), (25, 94), (25, 95), (25, 96), (25, 97), (25,
    98), (25, 99), (25, 100), (25, 101), (25, 102), (25, 103), (25, 104), (25, 105), (25, 106),
    (25, 107), (25, 108), (25, 109), (25, 110), (25, 111), (25, 112), (25, 113), (25, 114), (25,
    115), (26, 26), (26, 27), (26, 28), (26, 29), (26, 30), (26, 31), (26, 32)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2080 of the chunked certificate array. -/
def page2080 : RepresentativePage block root flagsPresent where
  representatives := Representatives2080.representativesPart
  coordinates := #[(26, 33), (26, 34), (26, 35), (26, 36), (26, 37), (26, 38), (26, 39), (26,
    40), (26, 41), (26, 42), (26, 43), (26, 44), (26, 45), (26, 46), (26, 47), (26, 48), (26,
    49), (26, 50), (26, 51), (26, 52), (26, 53), (26, 54), (26, 55), (26, 56), (26, 57), (26,
    58), (26, 59), (26, 60), (26, 61), (26, 62), (26, 63), (26, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2112 of the chunked certificate array. -/
def page2112 : RepresentativePage block root flagsPresent where
  representatives := Representatives2112.representativesPart
  coordinates := #[(26, 65), (26, 66), (26, 67), (26, 68), (26, 69), (26, 70), (26, 71), (26,
    72), (26, 73), (26, 74), (26, 75), (26, 76), (26, 77), (26, 78), (26, 79), (26, 80), (26,
    81), (26, 82), (26, 83), (26, 84), (26, 85), (26, 86), (26, 87), (26, 88), (26, 89), (26,
    90), (26, 91), (26, 92), (26, 93), (26, 94), (26, 95), (26, 96)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2144 of the chunked certificate array. -/
def page2144 : RepresentativePage block root flagsPresent where
  representatives := Representatives2144.representativesPart
  coordinates := #[(26, 97), (26, 98), (26, 99), (26, 100), (26, 101), (26, 102), (26, 103),
    (26, 104), (26, 105), (26, 106), (26, 107), (26, 108), (26, 109), (26, 110), (26, 111), (26,
    112), (26, 113), (26, 114), (26, 115), (27, 27), (27, 28), (27, 29), (27, 30), (27, 31),
    (27, 32), (27, 33), (27, 34), (27, 35), (27, 36), (27, 37), (27, 38), (27, 39)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2176 of the chunked certificate array. -/
def page2176 : RepresentativePage block root flagsPresent where
  representatives := Representatives2176.representativesPart
  coordinates := #[(27, 40), (27, 41), (27, 42), (27, 43), (27, 44), (27, 45), (27, 46), (27,
    47), (27, 48), (27, 49), (27, 50), (27, 51), (27, 52), (27, 53), (27, 54), (27, 55), (27,
    56), (27, 57), (27, 58), (27, 59), (27, 60), (27, 61), (27, 62), (27, 63), (27, 64), (27,
    65), (27, 66), (27, 67), (27, 68), (27, 69), (27, 70), (27, 71)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2208 of the chunked certificate array. -/
def page2208 : RepresentativePage block root flagsPresent where
  representatives := Representatives2208.representativesPart
  coordinates := #[(27, 72), (27, 73), (27, 74), (27, 75), (27, 76), (27, 77), (27, 78), (27,
    79), (27, 80), (27, 81), (27, 82), (27, 83), (27, 84), (27, 85), (27, 86), (27, 87), (27,
    88), (27, 89), (27, 90), (27, 91), (27, 92), (27, 93), (27, 94), (27, 95), (27, 96), (27,
    97), (27, 98), (27, 99), (27, 100), (27, 101), (27, 102), (27, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2240 of the chunked certificate array. -/
def page2240 : RepresentativePage block root flagsPresent where
  representatives := Representatives2240.representativesPart
  coordinates := #[(27, 104), (27, 105), (27, 106), (27, 107), (27, 108), (27, 109), (27, 110),
    (27, 111), (27, 112), (27, 113), (27, 114), (27, 115), (28, 30), (28, 31), (29, 30), (29,
    31), (37, 38), (43, 43), (43, 44), (43, 45), (43, 46), (43, 47), (43, 48), (43, 49), (43,
    50), (43, 51), (43, 52), (43, 53), (43, 54), (43, 55), (43, 56), (43, 57)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2272 of the chunked certificate array. -/
def page2272 : RepresentativePage block root flagsPresent where
  representatives := Representatives2272.representativesPart
  coordinates := #[(43, 58), (43, 59), (43, 60), (43, 61), (43, 62), (43, 63), (43, 64), (43,
    65), (43, 66), (43, 67), (43, 68), (43, 69), (43, 70), (43, 71), (43, 72), (43, 73), (43,
    74), (43, 75), (43, 76), (43, 77), (43, 78), (43, 79), (43, 80), (43, 81), (43, 82), (43,
    83), (43, 84), (43, 85), (43, 86), (43, 87), (43, 88), (43, 89)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2304 of the chunked certificate array. -/
def page2304 : RepresentativePage block root flagsPresent where
  representatives := Representatives2304.representativesPart
  coordinates := #[(43, 90), (43, 91), (43, 92), (43, 93), (43, 94), (43, 95), (43, 96), (43,
    97), (43, 98), (43, 99), (43, 100), (43, 101), (43, 102), (43, 103), (43, 104), (43, 105),
    (43, 106), (43, 107), (43, 108), (43, 109), (43, 110), (43, 111), (43, 112), (43, 113), (43,
    114), (43, 115), (45, 45), (45, 46), (45, 47), (45, 49), (45, 51), (45, 52)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2336 of the chunked certificate array. -/
def page2336 : RepresentativePage block root flagsPresent where
  representatives := Representatives2336.representativesPart
  coordinates := #[(45, 53), (45, 54), (45, 56), (45, 57), (45, 60), (45, 61), (45, 62), (45,
    63), (45, 64), (45, 65), (45, 67), (45, 68), (45, 69), (45, 70), (45, 71), (45, 72), (45,
    73), (45, 74), (45, 75), (45, 76), (45, 77), (45, 78), (45, 79), (45, 80), (45, 81), (45,
    82), (45, 83), (45, 97), (45, 99), (45, 100), (45, 101), (45, 103)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2368 of the chunked certificate array. -/
def page2368 : RepresentativePage block root flagsPresent where
  representatives := Representatives2368.representativesPart
  coordinates := #[(45, 104), (45, 106), (45, 107), (45, 108), (45, 109), (45, 111), (45, 112),
    (45, 114), (45, 115), (46, 46), (46, 47), (46, 49), (46, 51), (46, 52), (46, 53), (46, 54),
    (46, 56), (46, 57), (46, 60), (46, 61), (46, 62), (46, 63), (46, 64), (46, 65), (46, 67),
    (46, 68), (46, 69), (46, 70), (46, 71), (46, 72), (46, 73), (46, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2400 of the chunked certificate array. -/
def page2400 : RepresentativePage block root flagsPresent where
  representatives := Representatives2400.representativesPart
  coordinates := #[(46, 75), (46, 76), (46, 77), (46, 78), (46, 79), (46, 80), (46, 81), (46,
    82), (46, 83), (46, 97), (46, 99), (46, 100), (46, 101), (46, 103), (46, 104), (46, 106),
    (46, 107), (46, 108), (46, 109), (46, 111), (46, 112), (46, 114), (46, 115), (47, 47), (47,
    48), (47, 49), (47, 50), (47, 51), (47, 52), (47, 53), (47, 54), (47, 55)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2432 of the chunked certificate array. -/
def page2432 : RepresentativePage block root flagsPresent where
  representatives := Representatives2432.representativesPart
  coordinates := #[(47, 56), (47, 57), (47, 58), (47, 59), (47, 60), (47, 61), (47, 62), (47,
    63), (47, 64), (47, 65), (47, 66), (47, 67), (47, 68), (47, 69), (47, 70), (47, 71), (47,
    72), (47, 73), (47, 74), (47, 75), (47, 76), (47, 77), (47, 78), (47, 79), (47, 80), (47,
    81), (47, 82), (47, 83), (47, 84), (47, 85), (47, 86), (47, 87)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2464 of the chunked certificate array. -/
def page2464 : RepresentativePage block root flagsPresent where
  representatives := Representatives2464.representativesPart
  coordinates := #[(47, 88), (47, 89), (47, 90), (47, 91), (47, 92), (47, 93), (47, 94), (47,
    95), (47, 96), (47, 97), (47, 98), (47, 99), (47, 100), (47, 101), (47, 102), (47, 103),
    (47, 104), (47, 105), (47, 106), (47, 107), (47, 108), (47, 109), (47, 110), (47, 111), (47,
    112), (47, 113), (47, 114), (47, 115), (49, 49), (49, 50), (49, 51), (49, 52)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2496 of the chunked certificate array. -/
def page2496 : RepresentativePage block root flagsPresent where
  representatives := Representatives2496.representativesPart
  coordinates := #[(49, 53), (49, 54), (49, 55), (49, 56), (49, 57), (49, 58), (49, 59), (49,
    60), (49, 61), (49, 62), (49, 63), (49, 64), (49, 65), (49, 66), (49, 67), (49, 68), (49,
    69), (49, 70), (49, 71), (49, 72), (49, 73), (49, 74), (49, 75), (49, 76), (49, 77), (49,
    78), (49, 79), (49, 80), (49, 81), (49, 82), (49, 83), (49, 84)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2528 of the chunked certificate array. -/
def page2528 : RepresentativePage block root flagsPresent where
  representatives := Representatives2528.representativesPart
  coordinates := #[(49, 85), (49, 86), (49, 87), (49, 88), (49, 89), (49, 90), (49, 91), (49,
    92), (49, 93), (49, 94), (49, 95), (49, 96), (49, 97), (49, 98), (49, 99), (49, 100), (49,
    101), (49, 102), (49, 103), (49, 104), (49, 105), (49, 106), (49, 107), (49, 108), (49,
    109), (49, 110), (49, 111), (49, 112), (49, 113), (49, 114), (49, 115), (51, 51)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2560 of the chunked certificate array. -/
def page2560 : RepresentativePage block root flagsPresent where
  representatives := Representatives2560.representativesPart
  coordinates := #[(51, 52), (51, 53), (51, 54), (51, 56), (51, 57), (51, 60), (51, 61), (51,
    62), (51, 63), (51, 64), (51, 65), (51, 67), (51, 68), (51, 69), (51, 70), (51, 71), (51,
    72), (51, 73), (51, 74), (51, 75), (51, 76), (51, 77), (51, 78), (51, 79), (51, 80), (51,
    81), (51, 82), (51, 83), (51, 97), (51, 99), (51, 100), (51, 101)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2592 of the chunked certificate array. -/
def page2592 : RepresentativePage block root flagsPresent where
  representatives := Representatives2592.representativesPart
  coordinates := #[(51, 103), (51, 104), (51, 106), (51, 107), (51, 108), (51, 109), (51, 111),
    (51, 112), (51, 114), (51, 115), (52, 52), (52, 53), (52, 54), (52, 56), (52, 57), (52, 60),
    (52, 61), (52, 62), (52, 63), (52, 64), (52, 65), (52, 67), (52, 68), (52, 69), (52, 70),
    (52, 71), (52, 72), (52, 73), (52, 74), (52, 75), (52, 76), (52, 77)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2624 of the chunked certificate array. -/
def page2624 : RepresentativePage block root flagsPresent where
  representatives := Representatives2624.representativesPart
  coordinates := #[(52, 78), (52, 79), (52, 80), (52, 81), (52, 82), (52, 83), (52, 97), (52,
    99), (52, 100), (52, 101), (52, 103), (52, 104), (52, 106), (52, 107), (52, 108), (52, 109),
    (52, 111), (52, 112), (52, 114), (52, 115), (53, 53), (53, 54), (53, 56), (53, 57), (53,
    60), (53, 61), (53, 62), (53, 63), (53, 64), (53, 65), (53, 67), (53, 68)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2656 of the chunked certificate array. -/
def page2656 : RepresentativePage block root flagsPresent where
  representatives := Representatives2656.representativesPart
  coordinates := #[(53, 69), (53, 70), (53, 71), (53, 72), (53, 73), (53, 74), (53, 75), (53,
    76), (53, 77), (53, 78), (53, 79), (53, 80), (53, 81), (53, 82), (53, 83), (53, 97), (53,
    99), (53, 100), (53, 101), (53, 103), (53, 104), (53, 106), (53, 107), (53, 108), (53, 109),
    (53, 111), (53, 112), (53, 114), (53, 115), (54, 54), (54, 55), (54, 56)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2688 of the chunked certificate array. -/
def page2688 : RepresentativePage block root flagsPresent where
  representatives := Representatives2688.representativesPart
  coordinates := #[(54, 57), (54, 58), (54, 59), (54, 60), (54, 61), (54, 62), (54, 63), (54,
    64), (54, 65), (54, 66), (54, 67), (54, 68), (54, 69), (54, 70), (54, 71), (54, 72), (54,
    73), (54, 74), (54, 75), (54, 76), (54, 77), (54, 78), (54, 79), (54, 80), (54, 81), (54,
    82), (54, 83), (54, 84), (54, 85), (54, 86), (54, 87), (54, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2720 of the chunked certificate array. -/
def page2720 : RepresentativePage block root flagsPresent where
  representatives := Representatives2720.representativesPart
  coordinates := #[(54, 89), (54, 90), (54, 91), (54, 92), (54, 93), (54, 94), (54, 95), (54,
    96), (54, 97), (54, 98), (54, 99), (54, 100), (54, 101), (54, 102), (54, 103), (54, 104),
    (54, 105), (54, 106), (54, 107), (54, 108), (54, 109), (54, 110), (54, 111), (54, 112), (54,
    113), (54, 114), (54, 115), (56, 56), (56, 57), (56, 58), (56, 59), (56, 60)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2752 of the chunked certificate array. -/
def page2752 : RepresentativePage block root flagsPresent where
  representatives := Representatives2752.representativesPart
  coordinates := #[(56, 61), (56, 62), (56, 63), (56, 64), (56, 65), (56, 66), (56, 67), (56,
    68), (56, 69), (56, 70), (56, 71), (56, 72), (56, 73), (56, 74), (56, 75), (56, 76), (56,
    77), (56, 78), (56, 79), (56, 80), (56, 81), (56, 82), (56, 83), (56, 84), (56, 85), (56,
    86), (56, 87), (56, 88), (56, 89), (56, 90), (56, 91), (56, 92)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2784 of the chunked certificate array. -/
def page2784 : RepresentativePage block root flagsPresent where
  representatives := Representatives2784.representativesPart
  coordinates := #[(56, 93), (56, 94), (56, 95), (56, 96), (56, 97), (56, 98), (56, 99), (56,
    100), (56, 101), (56, 102), (56, 103), (56, 104), (56, 105), (56, 106), (56, 107), (56,
    108), (56, 109), (56, 110), (56, 111), (56, 112), (56, 113), (56, 114), (56, 115), (57, 57),
    (57, 58), (57, 59), (57, 60), (57, 61), (57, 62), (57, 63), (57, 64), (57, 65)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2816 of the chunked certificate array. -/
def page2816 : RepresentativePage block root flagsPresent where
  representatives := Representatives2816.representativesPart
  coordinates := #[(57, 66), (57, 67), (57, 68), (57, 69), (57, 70), (57, 71), (57, 72), (57,
    73), (57, 74), (57, 75), (57, 76), (57, 77), (57, 78), (57, 79), (57, 80), (57, 81), (57,
    82), (57, 83), (57, 84), (57, 85), (57, 86), (57, 87), (57, 88), (57, 89), (57, 90), (57,
    91), (57, 92), (57, 93), (57, 94), (57, 95), (57, 96), (57, 97)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2848 of the chunked certificate array. -/
def page2848 : RepresentativePage block root flagsPresent where
  representatives := Representatives2848.representativesPart
  coordinates := #[(57, 98), (57, 99), (57, 100), (57, 101), (57, 102), (57, 103), (57, 104),
    (57, 105), (57, 106), (57, 107), (57, 108), (57, 109), (57, 110), (57, 111), (57, 112), (57,
    113), (57, 114), (57, 115), (60, 60), (60, 61), (60, 62), (60, 63), (60, 64), (60, 65), (60,
    67), (60, 68), (60, 69), (60, 70), (60, 71), (60, 72), (60, 73), (60, 74)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2880 of the chunked certificate array. -/
def page2880 : RepresentativePage block root flagsPresent where
  representatives := Representatives2880.representativesPart
  coordinates := #[(60, 75), (60, 76), (60, 77), (60, 78), (60, 79), (60, 80), (60, 81), (60,
    82), (60, 83), (60, 97), (60, 99), (60, 100), (60, 101), (60, 103), (60, 104), (60, 106),
    (60, 107), (60, 108), (60, 109), (60, 111), (60, 112), (60, 114), (60, 115), (61, 61), (61,
    62), (61, 63), (61, 64), (61, 65), (61, 67), (61, 68), (61, 69), (61, 70)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2912 of the chunked certificate array. -/
def page2912 : RepresentativePage block root flagsPresent where
  representatives := Representatives2912.representativesPart
  coordinates := #[(61, 71), (61, 72), (61, 73), (61, 74), (61, 75), (61, 76), (61, 77), (61,
    78), (61, 79), (61, 80), (61, 81), (61, 82), (61, 83), (61, 97), (61, 99), (61, 100), (61,
    101), (61, 103), (61, 104), (61, 106), (61, 107), (61, 108), (61, 109), (61, 111), (61,
    112), (61, 114), (61, 115), (62, 62), (62, 63), (62, 64), (62, 65), (62, 67)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2944 of the chunked certificate array. -/
def page2944 : RepresentativePage block root flagsPresent where
  representatives := Representatives2944.representativesPart
  coordinates := #[(62, 68), (62, 69), (62, 70), (62, 71), (62, 72), (62, 73), (62, 74), (62,
    75), (62, 76), (62, 77), (62, 78), (62, 79), (62, 80), (62, 81), (62, 82), (62, 83), (62,
    97), (62, 99), (62, 100), (62, 101), (62, 103), (62, 104), (62, 106), (62, 107), (62, 108),
    (62, 109), (62, 111), (62, 112), (62, 114), (62, 115), (63, 63), (63, 64)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 2976 of the chunked certificate array. -/
def page2976 : RepresentativePage block root flagsPresent where
  representatives := Representatives2976.representativesPart
  coordinates := #[(63, 65), (63, 67), (63, 68), (63, 69), (63, 70), (63, 71), (63, 72), (63,
    73), (63, 74), (63, 75), (63, 76), (63, 77), (63, 78), (63, 79), (63, 80), (63, 81), (63,
    82), (63, 83), (63, 97), (63, 99), (63, 100), (63, 101), (63, 103), (63, 104), (63, 106),
    (63, 107), (63, 108), (63, 109), (63, 111), (63, 112), (63, 114), (63, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3008 of the chunked certificate array. -/
def page3008 : RepresentativePage block root flagsPresent where
  representatives := Representatives3008.representativesPart
  coordinates := #[(64, 64), (64, 65), (64, 67), (64, 68), (64, 69), (64, 70), (64, 71), (64,
    72), (64, 73), (64, 74), (64, 75), (64, 76), (64, 77), (64, 78), (64, 79), (64, 80), (64,
    81), (64, 82), (64, 83), (64, 97), (64, 99), (64, 100), (64, 101), (64, 103), (64, 104),
    (64, 106), (64, 107), (64, 108), (64, 109), (64, 111), (64, 112), (64, 114)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3040 of the chunked certificate array. -/
def page3040 : RepresentativePage block root flagsPresent where
  representatives := Representatives3040.representativesPart
  coordinates := #[(64, 115), (65, 65), (65, 66), (65, 67), (65, 68), (65, 69), (65, 70), (65,
    71), (65, 72), (65, 73), (65, 74), (65, 75), (65, 76), (65, 77), (65, 78), (65, 79), (65,
    80), (65, 81), (65, 82), (65, 83), (65, 84), (65, 85), (65, 86), (65, 87), (65, 88), (65,
    89), (65, 90), (65, 91), (65, 92), (65, 93), (65, 94), (65, 95)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3072 of the chunked certificate array. -/
def page3072 : RepresentativePage block root flagsPresent where
  representatives := Representatives3072.representativesPart
  coordinates := #[(65, 96), (65, 97), (65, 98), (65, 99), (65, 100), (65, 101), (65, 102), (65,
    103), (65, 104), (65, 105), (65, 106), (65, 107), (65, 108), (65, 109), (65, 110), (65,
    111), (65, 112), (65, 113), (65, 114), (65, 115), (67, 67), (67, 68), (67, 69), (67, 70),
    (67, 71), (67, 72), (67, 73), (67, 74), (67, 75), (67, 76), (67, 77), (67, 78)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3104 of the chunked certificate array. -/
def page3104 : RepresentativePage block root flagsPresent where
  representatives := Representatives3104.representativesPart
  coordinates := #[(67, 79), (67, 80), (67, 81), (67, 82), (67, 83), (67, 97), (67, 99), (67,
    100), (67, 101), (67, 103), (67, 104), (67, 106), (67, 107), (67, 108), (67, 109), (67,
    111), (67, 112), (67, 114), (67, 115), (68, 68), (68, 69), (68, 70), (68, 71), (68, 72),
    (68, 73), (68, 74), (68, 75), (68, 76), (68, 77), (68, 78), (68, 79), (68, 80)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3136 of the chunked certificate array. -/
def page3136 : RepresentativePage block root flagsPresent where
  representatives := Representatives3136.representativesPart
  coordinates := #[(68, 81), (68, 82), (68, 83), (68, 97), (68, 99), (68, 100), (68, 101), (68,
    103), (68, 104), (68, 106), (68, 107), (68, 108), (68, 109), (68, 111), (68, 112), (68,
    114), (68, 115), (69, 69), (69, 70), (69, 71), (69, 72), (69, 73), (69, 74), (69, 75), (69,
    76), (69, 77), (69, 78), (69, 79), (69, 80), (69, 81), (69, 82), (69, 83)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3168 of the chunked certificate array. -/
def page3168 : RepresentativePage block root flagsPresent where
  representatives := Representatives3168.representativesPart
  coordinates := #[(69, 97), (69, 99), (69, 100), (69, 101), (69, 103), (69, 104), (69, 106),
    (69, 107), (69, 108), (69, 109), (69, 111), (69, 112), (69, 114), (69, 115), (70, 70), (70,
    71), (70, 72), (70, 73), (70, 74), (70, 75), (70, 76), (70, 77), (70, 78), (70, 79), (70,
    80), (70, 81), (70, 82), (70, 83), (70, 97), (70, 99), (70, 100), (70, 101)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3200 of the chunked certificate array. -/
def page3200 : RepresentativePage block root flagsPresent where
  representatives := Representatives3200.representativesPart
  coordinates := #[(70, 103), (70, 104), (70, 106), (70, 107), (70, 108), (70, 109), (70, 111),
    (70, 112), (70, 114), (70, 115), (71, 71), (71, 72), (71, 73), (71, 74), (71, 75), (71, 76),
    (71, 77), (71, 78), (71, 79), (71, 80), (71, 81), (71, 82), (71, 83), (71, 84), (71, 85),
    (71, 86), (71, 87), (71, 88), (71, 89), (71, 90), (71, 91), (71, 92)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3232 of the chunked certificate array. -/
def page3232 : RepresentativePage block root flagsPresent where
  representatives := Representatives3232.representativesPart
  coordinates := #[(71, 93), (71, 94), (71, 95), (71, 96), (71, 97), (71, 98), (71, 99), (71,
    100), (71, 101), (71, 102), (71, 103), (71, 104), (71, 105), (71, 106), (71, 107), (71,
    108), (71, 109), (71, 110), (71, 111), (71, 112), (71, 113), (71, 114), (71, 115), (72, 72),
    (72, 73), (72, 74), (72, 75), (72, 76), (72, 77), (72, 78), (72, 79), (72, 80)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3264 of the chunked certificate array. -/
def page3264 : RepresentativePage block root flagsPresent where
  representatives := Representatives3264.representativesPart
  coordinates := #[(72, 81), (72, 82), (72, 83), (72, 84), (72, 85), (72, 86), (72, 87), (72,
    88), (72, 89), (72, 90), (72, 91), (72, 92), (72, 93), (72, 94), (72, 95), (72, 96), (72,
    97), (72, 98), (72, 99), (72, 100), (72, 101), (72, 102), (72, 103), (72, 104), (72, 105),
    (72, 106), (72, 107), (72, 108), (72, 109), (72, 110), (72, 111), (72, 112)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3296 of the chunked certificate array. -/
def page3296 : RepresentativePage block root flagsPresent where
  representatives := Representatives3296.representativesPart
  coordinates := #[(72, 113), (72, 114), (72, 115), (73, 73), (73, 74), (73, 75), (73, 76), (73,
    77), (73, 78), (73, 79), (73, 80), (73, 81), (73, 82), (73, 83), (73, 84), (73, 85), (73,
    86), (73, 87), (73, 88), (73, 89), (73, 90), (73, 91), (73, 92), (73, 93), (73, 94), (73,
    95), (73, 96), (73, 97), (73, 98), (73, 99), (73, 100), (73, 101)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3328 of the chunked certificate array. -/
def page3328 : RepresentativePage block root flagsPresent where
  representatives := Representatives3328.representativesPart
  coordinates := #[(73, 102), (73, 103), (73, 104), (73, 105), (73, 106), (73, 107), (73, 108),
    (73, 109), (73, 110), (73, 111), (73, 112), (73, 113), (73, 114), (73, 115), (74, 74), (74,
    75), (74, 76), (74, 77), (74, 78), (74, 79), (74, 80), (74, 81), (74, 82), (74, 83), (74,
    84), (74, 85), (74, 86), (74, 87), (74, 88), (74, 89), (74, 90), (74, 91)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3360 of the chunked certificate array. -/
def page3360 : RepresentativePage block root flagsPresent where
  representatives := Representatives3360.representativesPart
  coordinates := #[(74, 92), (74, 93), (74, 94), (74, 95), (74, 96), (74, 97), (74, 98), (74,
    99), (74, 100), (74, 101), (74, 102), (74, 103), (74, 104), (74, 105), (74, 106), (74, 107),
    (74, 108), (74, 109), (74, 110), (74, 111), (74, 112), (74, 113), (74, 114), (74, 115), (75,
    75), (75, 76), (75, 77), (75, 78), (75, 79), (75, 80), (75, 81), (75, 82)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3392 of the chunked certificate array. -/
def page3392 : RepresentativePage block root flagsPresent where
  representatives := Representatives3392.representativesPart
  coordinates := #[(75, 83), (75, 84), (75, 85), (75, 86), (75, 87), (75, 88), (75, 89), (75,
    90), (75, 91), (75, 92), (75, 93), (75, 94), (75, 95), (75, 96), (75, 97), (75, 98), (75,
    99), (75, 100), (75, 101), (75, 102), (75, 103), (75, 104), (75, 105), (75, 106), (75, 107),
    (75, 108), (75, 109), (75, 110), (75, 111), (75, 112), (75, 113), (75, 114)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3424 of the chunked certificate array. -/
def page3424 : RepresentativePage block root flagsPresent where
  representatives := Representatives3424.representativesPart
  coordinates := #[(75, 115), (76, 76), (76, 77), (76, 78), (76, 79), (76, 80), (76, 81), (76,
    82), (76, 83), (76, 84), (76, 85), (76, 86), (76, 87), (76, 88), (76, 89), (76, 90), (76,
    91), (76, 92), (76, 93), (76, 94), (76, 95), (76, 96), (76, 97), (76, 98), (76, 99), (76,
    100), (76, 101), (76, 102), (76, 103), (76, 104), (76, 105), (76, 106)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3456 of the chunked certificate array. -/
def page3456 : RepresentativePage block root flagsPresent where
  representatives := Representatives3456.representativesPart
  coordinates := #[(76, 107), (76, 108), (76, 109), (76, 110), (76, 111), (76, 112), (76, 113),
    (76, 114), (76, 115), (77, 77), (77, 78), (77, 79), (77, 80), (77, 81), (77, 82), (77, 83),
    (77, 84), (77, 85), (77, 86), (77, 87), (77, 88), (77, 89), (77, 90), (77, 91), (77, 92),
    (77, 93), (77, 94), (77, 95), (77, 96), (77, 97), (77, 98), (77, 99)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3488 of the chunked certificate array. -/
def page3488 : RepresentativePage block root flagsPresent where
  representatives := Representatives3488.representativesPart
  coordinates := #[(77, 100), (77, 101), (77, 102), (77, 103), (77, 104), (77, 105), (77, 106),
    (77, 107), (77, 108), (77, 109), (77, 110), (77, 111), (77, 112), (77, 113), (77, 114), (77,
    115), (78, 78), (78, 79), (78, 80), (78, 81), (78, 82), (78, 83), (78, 84), (78, 85), (78,
    86), (78, 87), (78, 88), (78, 89), (78, 90), (78, 91), (78, 92), (78, 93)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3520 of the chunked certificate array. -/
def page3520 : RepresentativePage block root flagsPresent where
  representatives := Representatives3520.representativesPart
  coordinates := #[(78, 94), (78, 95), (78, 96), (78, 97), (78, 98), (78, 99), (78, 100), (78,
    101), (78, 102), (78, 103), (78, 104), (78, 105), (78, 106), (78, 107), (78, 108), (78,
    109), (78, 110), (78, 111), (78, 112), (78, 113), (78, 114), (78, 115), (79, 79), (79, 80),
    (79, 81), (79, 82), (79, 83), (79, 84), (79, 85), (79, 86), (79, 87), (79, 88)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3552 of the chunked certificate array. -/
def page3552 : RepresentativePage block root flagsPresent where
  representatives := Representatives3552.representativesPart
  coordinates := #[(79, 89), (79, 90), (79, 91), (79, 92), (79, 93), (79, 94), (79, 95), (79,
    96), (79, 97), (79, 98), (79, 99), (79, 100), (79, 101), (79, 102), (79, 103), (79, 104),
    (79, 105), (79, 106), (79, 107), (79, 108), (79, 109), (79, 110), (79, 111), (79, 112), (79,
    113), (79, 114), (79, 115), (80, 80), (80, 81), (80, 82), (80, 83), (80, 84)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3584 of the chunked certificate array. -/
def page3584 : RepresentativePage block root flagsPresent where
  representatives := Representatives3584.representativesPart
  coordinates := #[(80, 85), (80, 86), (80, 87), (80, 88), (80, 89), (80, 90), (80, 91), (80,
    92), (80, 93), (80, 94), (80, 95), (80, 96), (80, 97), (80, 98), (80, 99), (80, 100), (80,
    101), (80, 102), (80, 103), (80, 104), (80, 105), (80, 106), (80, 107), (80, 108), (80,
    109), (80, 110), (80, 111), (80, 112), (80, 113), (80, 114), (80, 115), (81, 81)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3616 of the chunked certificate array. -/
def page3616 : RepresentativePage block root flagsPresent where
  representatives := Representatives3616.representativesPart
  coordinates := #[(81, 82), (81, 83), (81, 84), (81, 85), (81, 86), (81, 87), (81, 88), (81,
    89), (81, 90), (81, 91), (81, 92), (81, 93), (81, 94), (81, 95), (81, 96), (81, 97), (81,
    98), (81, 99), (81, 100), (81, 101), (81, 102), (81, 103), (81, 104), (81, 105), (81, 106),
    (81, 107), (81, 108), (81, 109), (81, 110), (81, 111), (81, 112), (81, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3648 of the chunked certificate array. -/
def page3648 : RepresentativePage block root flagsPresent where
  representatives := Representatives3648.representativesPart
  coordinates := #[(81, 114), (81, 115), (82, 82), (82, 83), (82, 84), (82, 85), (82, 86), (82,
    87), (82, 88), (82, 89), (82, 90), (82, 91), (82, 92), (82, 93), (82, 94), (82, 95), (82,
    96), (82, 97), (82, 98), (82, 99), (82, 100), (82, 101), (82, 102), (82, 103), (82, 104),
    (82, 105), (82, 106), (82, 107), (82, 108), (82, 109), (82, 110), (82, 111)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3680 of the chunked certificate array. -/
def page3680 : RepresentativePage block root flagsPresent where
  representatives := Representatives3680.representativesPart
  coordinates := #[(82, 112), (82, 113), (82, 114), (82, 115), (83, 83), (83, 84), (83, 85),
    (83, 86), (83, 87), (83, 88), (83, 89), (83, 90), (83, 91), (83, 92), (83, 93), (83, 94),
    (83, 95), (83, 96), (83, 97), (83, 98), (83, 99), (83, 100), (83, 101), (83, 102), (83,
    103), (83, 104), (83, 105), (83, 106), (83, 107), (83, 108), (83, 109), (83, 110)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3712 of the chunked certificate array. -/
def page3712 : RepresentativePage block root flagsPresent where
  representatives := Representatives3712.representativesPart
  coordinates := #[(83, 111), (83, 112), (83, 113), (83, 114), (83, 115), (84, 85), (90, 91),
    (97, 97), (97, 98), (97, 99), (97, 100), (97, 101), (97, 102), (97, 103), (97, 104), (97,
    105), (97, 106), (97, 107), (97, 108), (97, 109), (97, 110), (97, 111), (97, 112), (97,
    113), (97, 114), (97, 115), (99, 99), (99, 100), (99, 101), (99, 103), (99, 104), (99, 106)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3744 of the chunked certificate array. -/
def page3744 : RepresentativePage block root flagsPresent where
  representatives := Representatives3744.representativesPart
  coordinates := #[(99, 107), (99, 108), (99, 109), (99, 111), (99, 112), (99, 114), (99, 115),
    (100, 100), (100, 101), (100, 103), (100, 104), (100, 106), (100, 107), (100, 108), (100,
    109), (100, 111), (100, 112), (100, 114), (100, 115), (101, 101), (101, 102), (101, 103),
    (101, 104), (101, 105), (101, 106), (101, 107), (101, 108), (101, 109), (101, 110), (101,
    111), (101, 112), (101, 113)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3776 of the chunked certificate array. -/
def page3776 : RepresentativePage block root flagsPresent where
  representatives := Representatives3776.representativesPart
  coordinates := #[(101, 114), (101, 115), (103, 103), (103, 104), (103, 106), (103, 107), (103,
    108), (103, 109), (103, 111), (103, 112), (103, 114), (103, 115), (104, 104), (104, 105),
    (104, 106), (104, 107), (104, 108), (104, 109), (104, 110), (104, 111), (104, 112), (104,
    113), (104, 114), (104, 115), (106, 106), (106, 107), (106, 108), (106, 109), (106, 111),
    (106, 112), (106, 114), (106, 115)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 3808 of the chunked certificate array. -/
def page3808 : RepresentativePage block root flagsPresent where
  representatives := Representatives3808.representativesPart
  coordinates := #[(107, 107), (107, 108), (107, 109), (107, 111), (107, 112), (107, 114), (107,
    115), (108, 108), (108, 109), (108, 111), (108, 112), (108, 114), (108, 115), (109, 109),
    (109, 110), (109, 111), (109, 112), (109, 113), (109, 114), (109, 115), (111, 111), (111,
    112), (111, 114), (111, 115), (112, 112), (112, 113), (112, 114), (112, 115), (114, 114),
    (114, 115), (115, 115)]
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
    page3744, page3776, page3808]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 1 → ℕ := ![
    (certificateNumeral% "247298017386854199523978357207218808209375956419917058364735206796741\
    4558849260417977170606288993877057695168596345811301955341931097529195985653746361314805\
    8097557996725252931651133806788530845534095586210967676994612878983133239035044479139841")]

theorem packedImages_eq : ∀ (g : Fin 1) (i : Fin 116),
    packedImage 7 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block315
end
end

/- EN.Certificate.ReplayFlagActions.Block315.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 1) := singleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:;12:;13:;\
    14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37\
    :;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;48:;49:;50:;51:;52:;53:;54:;55:;56:;57:;58:;59:;60:;\
    61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:;76:;77:;78:;79:;80:;81:;82:;83:;84\
    :;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:;98:;99:;100:;101:;102:;103:;104:;105:;10\
    6:;107:;108:;109:;110:;111:;112:;113:;114:;115:"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 116) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 116, RouteRow000Check j :=
  Scan000325.checkRow (w := 116) RouteRow000 (fun j route =>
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
def RouteRow001 : Array (Route 1) := singleRoutes% "0:0;2:0;3:0;6:0;7:0;4:0;5:0;8:0;9:0;10:0;1\
    1:0;12:0;30:0;31:0;28:0;29:0;32:0;33:0;34:0;35:0;36:0;38:0;37:0;39:0;40:0;41:0;42:0;15:0;1\
    6:0;13:0;14:0;17:0;18:0;19:0;20:0;21:0;23:0;22:0;24:0;25:0;26:0;27:0;44:0;43:0;45:0;46:0;4\
    8:0;47:0;50:0;49:0;51:0;52:0;53:0;55:0;54:0;58:0;59:0;56:0;57:0;60:0;61:0;62:0;63:0;64:0;6\
    6:0;65:0;67:0;68:0;69:0;70:0;85:0;84:0;86:0;87:0;88:0;89:0;91:0;90:0;92:0;93:0;94:0;95:0;9\
    6:0;72:0;71:0;73:0;74:0;75:0;76:0;78:0;77:0;79:0;80:0;81:0;82:0;83:0;98:0;97:0;99:0;100:0;\
    102:0;101:0;103:0;105:0;104:0;106:0;107:0;108:0;110:0;109:0;111:0;113:0;112:0;114:0;115:0"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 115) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 115, RouteRow001Check j :=
  Scan000325.checkRow (w := 115) RouteRow001 (fun j route =>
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
def RouteRow002 : Array (Route 1) := singleRoutes% "116:;117:;118:;119:;118:0;119:0;120:;121:;\
    122:;123:;124:;125:;126:;127:;128:;129:;130:;131:;132:;133:;134:;135:;136:;137:;138:;139:;\
    127:0;128:0;125:0;126:0;129:0;130:0;131:0;132:0;133:0;135:0;134:0;136:0;137:0;138:0;139:0;\
    140:;140:0;141:;142:;143:;143:0;144:;144:0;145:;146:;147:;148:;148:0;149:;150:;149:0;150:0\
    \x3b151:;152:;153:;154:;155:;156:;156:0;157:;158:;159:;160:;161:;162:;163:;164:;165:;166:;\
    167:;168:;169:;170:;171:;172:;173:;162:0;161:0;163:0;164:0;165:0;166:0;168:0;167:0;169:0;1\
    70:0;171:0;172:0;173:0;174:;174:0;175:;176:;177:;177:0;178:;179:;179:0;180:;181:;182:;183:\
    \x3b183:0;184:;185:;185:0;186:;187:"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 114) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 114, RouteRow002Check j :=
  Scan000325.checkRow (w := 114) RouteRow002 (fun j route =>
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
def RouteRow003 : Array (Route 1) := singleRoutes% "188:;189:;190:;189:0;190:0;191:;192:;193:;\
    194:;195:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;209:;210:;198:0\
    \x3b199:0;196:0;197:0;200:0;201:0;202:0;203:0;204:0;206:0;205:0;207:0;208:0;209:0;210:0;21\
    1:;211:0;212:;213:;214:;214:0;215:;215:0;216:;217:;218:;219:;219:0;220:;221:;220:0;221:0;2\
    22:;223:;224:;225:;226:;227:;227:0;228:;229:;230:;231:;232:;233:;234:;235:;236:;237:;238:;\
    239:;240:;241:;242:;243:;244:;233:0;232:0;234:0;235:0;236:0;237:0;239:0;238:0;240:0;241:0;\
    242:0;243:0;244:0;245:;245:0;246:;247:;248:;248:0;249:;250:;250:0;251:;252:;253:;254:;254:\
    0;255:;256:;256:0;257:;258:"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 113) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 113, RouteRow003Check j :=
  Scan000325.checkRow (w := 113) RouteRow003 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 1) := singleRoutes% "259:;260:;261:;262:;263:;264:;265:;266:;26\
    7:;268:;269:;270:;271:;272:;273:;274:;275:;276:;277:;278:;279:;280:;281:;282:;283:;284:;28\
    5:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;300:;301:;302:;30\
    3:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;318:;319:;320:;32\
    1:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;336:;337:;338:;33\
    9:;340:;341:;342:;343:;344:;345:;346:;347:;348:;349:;350:;351:;352:;353:;354:;355:;356:;35\
    7:;358:;359:;360:;361:;362:;363:;364:;365:;366:;367:;368:;369:;370:"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 112) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 112, RouteRow004Check j :=
  Scan000325.checkRow (w := 112) RouteRow004 (fun j route =>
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
def RouteRow005 : Array (Route 1) := singleRoutes% "371:;372:;373:;374:;375:;376:;377:;378:;37\
    9:;380:;381:;382:;383:;384:;385:;386:;387:;388:;389:;390:;391:;392:;393:;394:;395:;396:;39\
    7:;398:;399:;400:;401:;402:;403:;404:;405:;406:;407:;408:;409:;410:;411:;412:;413:;414:;41\
    5:;416:;417:;418:;419:;420:;421:;422:;423:;424:;425:;426:;427:;428:;429:;430:;431:;432:;43\
    3:;434:;435:;436:;437:;438:;439:;440:;441:;442:;443:;444:;445:;446:;447:;448:;449:;450:;45\
    1:;452:;453:;454:;455:;456:;457:;458:;459:;460:;461:;462:;463:;464:;465:;466:;467:;468:;46\
    9:;470:;471:;472:;473:;474:;475:;476:;477:;478:;479:;480:;481:"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 111) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 111, RouteRow005Check j :=
  Scan000325.checkRow (w := 111) RouteRow005 (fun j route =>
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
def RouteRow006 : Array (Route 1) := singleRoutes% "259:0;260:0;263:0;264:0;265:0;266:0;267:0;285:\
    0;286:0;283:0;284:0;287:0;288:0;289:0;290:0;291:0;293:0;292:0;294:0;295:0;296:0;297:0;270:0;27\
    1:0;268:0;269:0;272:0;273:0;274:0;275:0;276:0;278:0;277:0;279:0;280:0;281:0;282:0;299:0;298:0;\
    300:0;301:0;303:0;302:0;305:0;304:0;306:0;307:0;308:0;310:0;309:0;313:0;314:0;311:0;312:0;315:\
    0;316:0;317:0;318:0;319:0;321:0;320:0;322:0;323:0;324:0;325:0;340:0;339:0;341:0;342:0;343:0;34\
    4:0;346:0;345:0;347:0;348:0;349:0;350:0;351:0;327:0;326:0;328:0;329:0;330:0;331:0;333:0;332:0;\
    334:0;335:0;336:0;337:0;338:0;353:0;352:0;354:0;355:0;357:0;356:0;358:0;360:0;359:0;361:0;362:\
    0;363:0;365:0;364:0;366:0;368:0;367:0;369:0;370:0"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 110) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 110, RouteRow006Check j :=
  Scan000325.checkRow (w := 110) RouteRow006 (fun j route =>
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
def RouteRow007 : Array (Route 1) := singleRoutes% "371:0;374:0;375:0;376:0;377:0;378:0;396:0;397:\
    0;394:0;395:0;398:0;399:0;400:0;401:0;402:0;404:0;403:0;405:0;406:0;407:0;408:0;381:0;382:0;37\
    9:0;380:0;383:0;384:0;385:0;386:0;387:0;389:0;388:0;390:0;391:0;392:0;393:0;410:0;409:0;411:0;\
    412:0;414:0;413:0;416:0;415:0;417:0;418:0;419:0;421:0;420:0;424:0;425:0;422:0;423:0;426:0;427:\
    0;428:0;429:0;430:0;432:0;431:0;433:0;434:0;435:0;436:0;451:0;450:0;452:0;453:0;454:0;455:0;45\
    7:0;456:0;458:0;459:0;460:0;461:0;462:0;438:0;437:0;439:0;440:0;441:0;442:0;444:0;443:0;445:0;\
    446:0;447:0;448:0;449:0;464:0;463:0;465:0;466:0;468:0;467:0;469:0;471:0;470:0;472:0;473:0;474:\
    0;476:0;475:0;477:0;479:0;478:0;480:0;481:0"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 109) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 109, RouteRow007Check j :=
  Scan000325.checkRow (w := 109) RouteRow007 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 1) := singleRoutes% "482:;483:;484:;485:;486:;487:;488:;489:;49\
    0:;491:;492:;493:;494:;495:;496:;497:;498:;499:;500:;501:;489:0;490:0;487:0;488:0;491:0;49\
    2:0;493:0;494:0;495:0;497:0;496:0;498:0;499:0;500:0;501:0;502:;502:0;503:;504:;505:;505:0;\
    506:;506:0;507:;508:;509:;510:;510:0;511:;512:;511:0;512:0;513:;514:;515:;516:;517:;518:;5\
    18:0;519:;520:;521:;522:;523:;524:;525:;526:;527:;528:;529:;530:;531:;532:;533:;534:;535:;\
    524:0;523:0;525:0;526:0;527:0;528:0;530:0;529:0;531:0;532:0;533:0;534:0;535:0;536:;536:0;5\
    37:;538:;539:;539:0;540:;541:;541:0;542:;543:;544:;545:;545:0;546:;547:;547:0;548:;549:"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 108) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 108, RouteRow008Check j :=
  Scan000325.checkRow (w := 108) RouteRow008 (fun j route =>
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
def RouteRow009 : Array (Route 1) := singleRoutes% "550:;551:;552:;553:;554:;555:;556:;557:;55\
    8:;559:;560:;561:;562:;563:;564:;565:;566:;567:;568:;556:0;557:0;554:0;555:0;558:0;559:0;5\
    60:0;561:0;562:0;564:0;563:0;565:0;566:0;567:0;568:0;569:;569:0;570:;571:;572:;572:0;573:;\
    573:0;574:;575:;576:;577:;577:0;578:;579:;578:0;579:0;580:;581:;582:;583:;584:;585:;585:0;\
    586:;587:;588:;589:;590:;591:;592:;593:;594:;595:;596:;597:;598:;599:;600:;601:;602:;591:0\
    \x3b590:0;592:0;593:0;594:0;595:0;597:0;596:0;598:0;599:0;600:0;601:0;602:0;603:;603:0;604\
    :;605:;606:;606:0;607:;608:;608:0;609:;610:;611:;612:;612:0;613:;614:;614:0;615:;616:"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 107) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 107, RouteRow009Check j :=
  Scan000325.checkRow (w := 107) RouteRow009 (fun j route =>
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
def RouteRow010 : Array (Route 1) := singleRoutes% "617:;618:;619:;620:;621:;622:;623:;624:;625:;6\
    26:;627:;628:;629:;630:;631:;632:;633:;634:;622:0;623:0;620:0;621:0;624:0;625:0;626:0;627:0;62\
    8:0;630:0;629:0;631:0;632:0;633:0;634:0;635:;635:0;636:;637:;638:;638:0;639:;639:0;640:;641:;6\
    42:;643:;643:0;644:;645:;644:0;645:0;646:;647:;648:;649:;650:;651:;651:0;652:;653:;654:;655:;6\
    56:;657:;658:;659:;660:;661:;662:;663:;664:;665:;666:;667:;668:;657:0;656:0;658:0;659:0;660:0;\
    661:0;663:0;662:0;664:0;665:0;666:0;667:0;668:0;669:;669:0;670:;671:;672:;672:0;673:;674:;674:\
    0;675:;676:;677:;678:;678:0;679:;680:;680:0;681:;682:"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 106) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 106, RouteRow010Check j :=
  Scan000325.checkRow (w := 106) RouteRow010 (fun j route =>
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
def RouteRow011 : Array (Route 1) := singleRoutes% "683:;684:;685:;686:;687:;688:;689:;690:;69\
    1:;692:;693:;694:;695:;696:;697:;698:;699:;687:0;688:0;685:0;686:0;689:0;690:0;691:0;692:0\
    \x3b693:0;695:0;694:0;696:0;697:0;698:0;699:0;700:;700:0;701:;702:;703:;703:0;704:;704:0;7\
    05:;706:;707:;708:;708:0;709:;710:;709:0;710:0;711:;712:;713:;714:;715:;716:;716:0;717:;71\
    8:;719:;720:;721:;722:;723:;724:;725:;726:;727:;728:;729:;730:;731:;732:;733:;722:0;721:0;\
    723:0;724:0;725:0;726:0;728:0;727:0;729:0;730:0;731:0;732:0;733:0;734:;734:0;735:;736:;737\
    :;737:0;738:;739:;739:0;740:;741:;742:;743:;743:0;744:;745:;745:0;746:;747:"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 105) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 105, RouteRow011Check j :=
  Scan000325.checkRow (w := 105) RouteRow011 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 1) := singleRoutes% "748:;749:;750:;751:;752:;753:;754:;755:;756:;7\
    57:;758:;759:;760:;761:;762:;763:;751:0;752:0;749:0;750:0;753:0;754:0;755:0;756:0;757:0;759:0;\
    758:0;760:0;761:0;762:0;763:0;764:;764:0;765:;766:;767:;767:0;768:;768:0;769:;770:;771:;772:;7\
    72:0;773:;774:;773:0;774:0;775:;776:;777:;778:;779:;780:;780:0;781:;782:;783:;784:;785:;786:;7\
    87:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;786:0;785:0;787:0;788:0;789:0;790:0;792:\
    0;791:0;793:0;794:0;795:0;796:0;797:0;798:;798:0;799:;800:;801:;801:0;802:;803:;803:0;804:;805\
    :;806:;807:;807:0;808:;809:;809:0;810:;811:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 104) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 104, RouteRow012Check j :=
  Scan000325.checkRow (w := 104) RouteRow012 (fun j route =>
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
def RouteRow013 : Array (Route 1) := singleRoutes% "812:;813:;814:;815:;816:;817:;818:;819:;82\
    0:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;834:;835:;836:;837:;83\
    8:;839:;840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;852:;853:;854:;855:;85\
    6:;857:;858:;859:;860:;861:;862:;863:;864:;865:;866:;867:;868:;869:;870:;871:;872:;873:;87\
    4:;875:;876:;877:;878:;879:;880:;881:;882:;883:;884:;885:;886:;887:;888:;889:;890:;891:;89\
    2:;893:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;904:;905:;906:;907:;908:;909:;91\
    0:;911:;912:;913:;914:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 103) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 103, RouteRow013Check j :=
  Scan000325.checkRow (w := 103) RouteRow013 (fun j route =>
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
def RouteRow014 : Array (Route 1) := singleRoutes% "915:;916:;917:;918:;919:;920:;921:;922:;92\
    3:;924:;925:;926:;927:;928:;929:;930:;931:;932:;933:;934:;935:;936:;937:;938:;939:;940:;94\
    1:;942:;943:;944:;945:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;956:;957:;958:;95\
    9:;960:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;971:;972:;973:;974:;975:;976:;97\
    7:;978:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;991:;992:;993:;994:;99\
    5:;996:;997:;998:;999:;1000:;1001:;1002:;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1\
    011:;1012:;1013:;1014:;1015:;1016:"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 102) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 102, RouteRow014Check j :=
  Scan000325.checkRow (w := 102) RouteRow014 (fun j route =>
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
def RouteRow015 : Array (Route 1) := singleRoutes% "1017:;1018:;1019:;1020:;1021:;1022:;1023:;1024\
    :;1025:;1026:;1027:;1028:;1029:;1030:;1031:;1032:;1033:;1034:;1035:;1036:;1037:;1038:;1039:;10\
    40:;1041:;1042:;1043:;1044:;1045:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;\
    1056:;1057:;1058:;1059:;1060:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071\
    :;1072:;1073:;1074:;1075:;1076:;1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;10\
    87:;1088:;1089:;1090:;1091:;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102:;\
    1103:;1104:;1105:;1106:;1107:;1108:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;1117:"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 101) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 101, RouteRow015Check j :=
  Scan000325.checkRow (w := 101) RouteRow015 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 1) := singleRoutes% "1118:;1119:;1120:;1121:;1122:;1123:;1124:;1125\
    :;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;1135:;1136:;1137:;1138:;1139:;1140:;11\
    41:;1142:;1143:;1144:;1145:;1146:;1147:;1148:;1149:;1150:;1151:;1152:;1153:;1154:;1155:;1156:;\
    1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;1165:;1166:;1167:;1168:;1169:;1170:;1171:;1172\
    :;1173:;1174:;1175:;1176:;1177:;1178:;1179:;1180:;1181:;1182:;1183:;1184:;1185:;1186:;1187:;11\
    88:;1189:;1190:;1191:;1192:;1193:;1194:;1195:;1196:;1197:;1198:;1199:;1200:;1201:;1202:;1203:;\
    1204:;1205:;1206:;1207:;1208:;1209:;1210:;1211:;1212:;1213:;1214:;1215:;1216:;1217:"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 100) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 100, RouteRow016Check j :=
  Scan000325.checkRow (w := 100) RouteRow016 (fun j route =>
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
def RouteRow017 : Array (Route 1) := singleRoutes% "1218:;1219:;1220:;1221:;1222:;1223:;1224:;1225\
    :;1226:;1227:;1228:;1229:;1230:;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;1240:;12\
    41:;1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;1255:;1256:;\
    1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;1270:;1271:;1272\
    :;1273:;1274:;1275:;1276:;1277:;1278:;1279:;1280:;1281:;1282:;1283:;1284:;1285:;1286:;1287:;12\
    88:;1289:;1290:;1291:;1292:;1293:;1294:;1295:;1296:;1297:;1298:;1299:;1300:;1301:;1302:;1303:;\
    1304:;1305:;1306:;1307:;1308:;1309:;1310:;1311:;1312:;1313:;1314:;1315:;1316:"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 99) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 99, RouteRow017Check j :=
  Scan000325.checkRow (w := 99) RouteRow017 (fun j route =>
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
def RouteRow018 : Array (Route 1) := singleRoutes% "1317:;1318:;1319:;1320:;1321:;1322:;1323:;1324\
    :;1325:;1326:;1327:;1328:;1329:;1330:;1331:;1332:;1333:;1334:;1335:;1336:;1337:;1338:;1339:;13\
    40:;1341:;1342:;1343:;1344:;1345:;1346:;1347:;1348:;1349:;1350:;1351:;1352:;1353:;1354:;1355:;\
    1356:;1357:;1358:;1359:;1360:;1361:;1362:;1363:;1364:;1365:;1366:;1367:;1368:;1369:;1370:;1371\
    :;1372:;1373:;1374:;1375:;1376:;1377:;1378:;1379:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;13\
    87:;1388:;1389:;1390:;1391:;1392:;1393:;1394:;1395:;1396:;1397:;1398:;1399:;1400:;1401:;1402:;\
    1403:;1404:;1405:;1406:;1407:;1408:;1409:;1410:;1411:;1412:;1413:;1414:"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 98) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 98, RouteRow018Check j :=
  Scan000325.checkRow (w := 98) RouteRow018 (fun j route =>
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
def RouteRow019 : Array (Route 1) := singleRoutes% "1415:;1416:;1417:;1418:;1419:;1420:;1421:;1422\
    :;1423:;1424:;1425:;1426:;1427:;1428:;1429:;1430:;1431:;1432:;1433:;1434:;1435:;1436:;1437:;14\
    38:;1439:;1440:;1441:;1442:;1443:;1444:;1445:;1446:;1447:;1448:;1449:;1450:;1451:;1452:;1453:;\
    1454:;1455:;1456:;1457:;1458:;1459:;1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467:;1468:;1469\
    :;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477:;1478:;1479:;1480:;1481:;1482:;1483:;1484:;14\
    85:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;1493:;1494:;1495:;1496:;1497:;1498:;1499:;1500:;\
    1501:;1502:;1503:;1504:;1505:;1506:;1507:;1508:;1509:;1510:;1511:"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 97) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 97, RouteRow019Check j :=
  Scan000325.checkRow (w := 97) RouteRow019 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 1) := singleRoutes% "1512:;1513:;1514:;1515:;1516:;1517:;1518:;1519\
    :;1520:;1521:;1522:;1523:;1524:;1525:;1526:;1527:;1528:;1529:;1530:;1531:;1532:;1533:;1534:;15\
    35:;1536:;1537:;1538:;1539:;1540:;1541:;1542:;1543:;1544:;1545:;1546:;1547:;1548:;1549:;1550:;\
    1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;1563:;1564:;1565:;1566\
    :;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1579:;1580:;1581:;15\
    82:;1583:;1584:;1585:;1586:;1587:;1588:;1589:;1590:;1591:;1592:;1593:;1594:;1595:;1596:;1597:;\
    1598:;1599:;1600:;1601:;1602:;1603:;1604:;1605:;1606:;1607:"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 96) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 96, RouteRow020Check j :=
  Scan000325.checkRow (w := 96) RouteRow020 (fun j route =>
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
def RouteRow021 : Array (Route 1) := singleRoutes% "1608:;1609:;1610:;1611:;1612:;1613:;1614:;1615\
    :;1616:;1617:;1618:;1619:;1620:;1621:;1622:;1623:;1624:;1625:;1626:;1627:;1628:;1629:;1630:;16\
    31:;1632:;1633:;1634:;1635:;1636:;1637:;1638:;1639:;1640:;1641:;1642:;1643:;1644:;1645:;1646:;\
    1647:;1648:;1649:;1650:;1651:;1652:;1653:;1654:;1655:;1656:;1657:;1658:;1659:;1660:;1661:;1662\
    :;1663:;1664:;1665:;1666:;1667:;1668:;1669:;1670:;1671:;1672:;1673:;1674:;1675:;1676:;1677:;16\
    78:;1679:;1680:;1681:;1682:;1683:;1684:;1685:;1686:;1687:;1688:;1689:;1690:;1691:;1692:;1693:;\
    1694:;1695:;1696:;1697:;1698:;1699:;1700:;1701:;1702:"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 95) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 95, RouteRow021Check j :=
  Scan000325.checkRow (w := 95) RouteRow021 (fun j route =>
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
def RouteRow022 : Array (Route 1) := singleRoutes% "1703:;1704:;1705:;1706:;1707:;1708:;1709:;1710\
    :;1711:;1712:;1713:;1714:;1715:;1716:;1717:;1718:;1719:;1720:;1721:;1722:;1723:;1724:;1725:;17\
    26:;1727:;1728:;1729:;1730:;1731:;1732:;1733:;1734:;1735:;1736:;1737:;1738:;1739:;1740:;1741:;\
    1742:;1743:;1744:;1745:;1746:;1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754:;1755:;1756:;1757\
    :;1758:;1759:;1760:;1761:;1762:;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;1771:;1772:;17\
    73:;1774:;1775:;1776:;1777:;1778:;1779:;1780:;1781:;1782:;1783:;1784:;1785:;1786:;1787:;1788:;\
    1789:;1790:;1791:;1792:;1793:;1794:;1795:;1796:"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 94) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 94, RouteRow022Check j :=
  Scan000325.checkRow (w := 94) RouteRow022 (fun j route =>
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
def RouteRow023 : Array (Route 1) := singleRoutes% "1797:;1798:;1799:;1800:;1801:;1802:;1803:;1804\
    :;1805:;1806:;1807:;1808:;1809:;1810:;1811:;1812:;1813:;1814:;1815:;1816:;1817:;1818:;1819:;18\
    20:;1821:;1822:;1823:;1824:;1825:;1826:;1827:;1828:;1829:;1830:;1831:;1832:;1833:;1834:;1835:;\
    1836:;1837:;1838:;1839:;1840:;1841:;1842:;1843:;1844:;1845:;1846:;1847:;1848:;1849:;1850:;1851\
    :;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;1864:;1865:;1866:;18\
    67:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;1879:;1880:;1881:;1882:;\
    1883:;1884:;1885:;1886:;1887:;1888:;1889:"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 93) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 93, RouteRow023Check j :=
  Scan000325.checkRow (w := 93) RouteRow023 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 1) := singleRoutes% "1890:;1891:;1892:;1893:;1894:;1895:;1896:;1897\
    :;1898:;1899:;1900:;1901:;1902:;1903:;1904:;1905:;1906:;1907:;1908:;1909:;1910:;1911:;1912:;19\
    13:;1914:;1915:;1916:;1917:;1918:;1919:;1920:;1921:;1922:;1923:;1924:;1925:;1926:;1927:;1928:;\
    1929:;1930:;1931:;1932:;1933:;1934:;1935:;1936:;1937:;1938:;1939:;1940:;1941:;1942:;1943:;1944\
    :;1945:;1946:;1947:;1948:;1949:;1950:;1951:;1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959:;19\
    60:;1961:;1962:;1963:;1964:;1965:;1966:;1967:;1968:;1969:;1970:;1971:;1972:;1973:;1974:;1975:;\
    1976:;1977:;1978:;1979:;1980:;1981:"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 92) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 92, RouteRow024Check j :=
  Scan000325.checkRow (w := 92) RouteRow024 (fun j route =>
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
def RouteRow025 : Array (Route 1) := singleRoutes% "1982:;1983:;1984:;1985:;1986:;1987:;1988:;1989\
    :;1990:;1991:;1992:;1993:;1994:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;20\
    05:;2006:;2007:;2008:;2009:;2010:;2011:;2012:;2013:;2014:;2015:;2016:;2017:;2018:;2019:;2020:;\
    2021:;2022:;2023:;2024:;2025:;2026:;2027:;2028:;2029:;2030:;2031:;2032:;2033:;2034:;2035:;2036\
    :;2037:;2038:;2039:;2040:;2041:;2042:;2043:;2044:;2045:;2046:;2047:;2048:;2049:;2050:;2051:;20\
    52:;2053:;2054:;2055:;2056:;2057:;2058:;2059:;2060:;2061:;2062:;2063:;2064:;2065:;2066:;2067:;\
    2068:;2069:;2070:;2071:;2072:"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 91) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 91, RouteRow025Check j :=
  Scan000325.checkRow (w := 91) RouteRow025 (fun j route =>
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
def RouteRow026 : Array (Route 1) := singleRoutes% "2073:;2074:;2075:;2076:;2077:;2078:;2079:;2080\
    :;2081:;2082:;2083:;2084:;2085:;2086:;2087:;2088:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;20\
    96:;2097:;2098:;2099:;2100:;2101:;2102:;2103:;2104:;2105:;2106:;2107:;2108:;2109:;2110:;2111:;\
    2112:;2113:;2114:;2115:;2116:;2117:;2118:;2119:;2120:;2121:;2122:;2123:;2124:;2125:;2126:;2127\
    :;2128:;2129:;2130:;2131:;2132:;2133:;2134:;2135:;2136:;2137:;2138:;2139:;2140:;2141:;2142:;21\
    43:;2144:;2145:;2146:;2147:;2148:;2149:;2150:;2151:;2152:;2153:;2154:;2155:;2156:;2157:;2158:;\
    2159:;2160:;2161:;2162:"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 90) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 90, RouteRow026Check j :=
  Scan000325.checkRow (w := 90) RouteRow026 (fun j route =>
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
def RouteRow027 : Array (Route 1) := singleRoutes% "2163:;2164:;2165:;2166:;2167:;2168:;2169:;2170\
    :;2171:;2172:;2173:;2174:;2175:;2176:;2177:;2178:;2179:;2180:;2181:;2182:;2183:;2184:;2185:;21\
    86:;2187:;2188:;2189:;2190:;2191:;2192:;2193:;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;\
    2202:;2203:;2204:;2205:;2206:;2207:;2208:;2209:;2210:;2211:;2212:;2213:;2214:;2215:;2216:;2217\
    :;2218:;2219:;2220:;2221:;2222:;2223:;2224:;2225:;2226:;2227:;2228:;2229:;2230:;2231:;2232:;22\
    33:;2234:;2235:;2236:;2237:;2238:;2239:;2240:;2241:;2242:;2243:;2244:;2245:;2246:;2247:;2248:;\
    2249:;2250:;2251:"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 89) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 89, RouteRow027Check j :=
  Scan000325.checkRow (w := 89) RouteRow027 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 1) := singleRoutes% "1017:0;1018:0;2252:;2253:;1019:0;1020:0;10\
    21:0;1022:0;1023:0;1025:0;1024:0;1026:0;1027:0;1028:0;1029:0;1046:0;1045:0;1047:0;1048:0;1\
    050:0;1049:0;1052:0;1051:0;1053:0;1054:0;1055:0;1057:0;1056:0;1060:0;1061:0;1058:0;1059:0;\
    1062:0;1063:0;1064:0;1065:0;1066:0;1068:0;1067:0;1069:0;1070:0;1071:0;1072:0;1087:0;1086:0\
    \x3b1088:0;1089:0;1090:0;1091:0;1093:0;1092:0;1094:0;1095:0;1096:0;1097:0;1098:0;1074:0;10\
    73:0;1075:0;1076:0;1077:0;1078:0;1080:0;1079:0;1081:0;1082:0;1083:0;1084:0;1085:0;1100:0;1\
    099:0;1101:0;1102:0;1104:0;1103:0;1105:0;1107:0;1106:0;1108:0;1109:0;1110:0;1112:0;1111:0;\
    1113:0;1115:0;1114:0;1116:0;1117:0"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 88) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 88, RouteRow028Check j :=
  Scan000325.checkRow (w := 88) RouteRow028 (fun j route =>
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
def RouteRow029 : Array (Route 1) := singleRoutes% "1118:0;2254:;2255:;1119:0;1120:0;1121:0;11\
    22:0;1123:0;1125:0;1124:0;1126:0;1127:0;1128:0;1129:0;1146:0;1145:0;1147:0;1148:0;1150:0;1\
    149:0;1152:0;1151:0;1153:0;1154:0;1155:0;1157:0;1156:0;1160:0;1161:0;1158:0;1159:0;1162:0;\
    1163:0;1164:0;1165:0;1166:0;1168:0;1167:0;1169:0;1170:0;1171:0;1172:0;1187:0;1186:0;1188:0\
    \x3b1189:0;1190:0;1191:0;1193:0;1192:0;1194:0;1195:0;1196:0;1197:0;1198:0;1174:0;1173:0;11\
    75:0;1176:0;1177:0;1178:0;1180:0;1179:0;1181:0;1182:0;1183:0;1184:0;1185:0;1200:0;1199:0;1\
    201:0;1202:0;1204:0;1203:0;1205:0;1207:0;1206:0;1208:0;1209:0;1210:0;1212:0;1211:0;1213:0;\
    1215:0;1214:0;1216:0;1217:0"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 87) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 87, RouteRow029Check j :=
  Scan000325.checkRow (w := 87) RouteRow029 (fun j route =>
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
def RouteRow030 : Array (Route 1) := singleRoutes% "812:0;813:0;816:0;817:0;818:0;819:0;820:0;822:\
    0;821:0;823:0;824:0;825:0;826:0;843:0;842:0;844:0;845:0;847:0;846:0;849:0;848:0;850:0;851:0;85\
    2:0;854:0;853:0;857:0;858:0;855:0;856:0;859:0;860:0;861:0;862:0;863:0;865:0;864:0;866:0;867:0;\
    868:0;869:0;884:0;883:0;885:0;886:0;887:0;888:0;890:0;889:0;891:0;892:0;893:0;894:0;895:0;871:\
    0;870:0;872:0;873:0;874:0;875:0;877:0;876:0;878:0;879:0;880:0;881:0;882:0;897:0;896:0;898:0;89\
    9:0;901:0;900:0;902:0;904:0;903:0;905:0;906:0;907:0;909:0;908:0;910:0;912:0;911:0;913:0;914:0"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 86) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 86, RouteRow030Check j :=
  Scan000325.checkRow (w := 86) RouteRow030 (fun j route =>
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
def RouteRow031 : Array (Route 1) := singleRoutes% "915:0;918:0;919:0;920:0;921:0;922:0;924:0;923:\
    0;925:0;926:0;927:0;928:0;945:0;944:0;946:0;947:0;949:0;948:0;951:0;950:0;952:0;953:0;954:0;95\
    6:0;955:0;959:0;960:0;957:0;958:0;961:0;962:0;963:0;964:0;965:0;967:0;966:0;968:0;969:0;970:0;\
    971:0;986:0;985:0;987:0;988:0;989:0;990:0;992:0;991:0;993:0;994:0;995:0;996:0;997:0;973:0;972:\
    0;974:0;975:0;976:0;977:0;979:0;978:0;980:0;981:0;982:0;983:0;984:0;999:0;998:0;1000:0;1001:0;\
    1003:0;1002:0;1004:0;1006:0;1005:0;1007:0;1008:0;1009:0;1011:0;1010:0;1012:0;1014:0;1013:0;101\
    5:0;1016:0"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 85) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 85, RouteRow031Check j :=
  Scan000325.checkRow (w := 85) RouteRow031 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 1) := singleRoutes% "1218:0;1219:0;1220:0;1221:0;1222:0;1224:0;\
    1223:0;1225:0;1226:0;1227:0;1228:0;1245:0;1244:0;1246:0;1247:0;1249:0;1248:0;1251:0;1250:0\
    \x3b1252:0;1253:0;1254:0;1256:0;1255:0;1259:0;1260:0;1257:0;1258:0;1261:0;1262:0;1263:0;12\
    64:0;1265:0;1267:0;1266:0;1268:0;1269:0;1270:0;1271:0;1286:0;1285:0;1287:0;1288:0;1289:0;1\
    290:0;1292:0;1291:0;1293:0;1294:0;1295:0;1296:0;1297:0;1273:0;1272:0;1274:0;1275:0;1276:0;\
    1277:0;1279:0;1278:0;1280:0;1281:0;1282:0;1283:0;1284:0;1299:0;1298:0;1300:0;1301:0;1303:0\
    \x3b1302:0;1304:0;1306:0;1305:0;1307:0;1308:0;1309:0;1311:0;1310:0;1312:0;1314:0;1313:0;13\
    15:0;1316:0"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 84) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 84, RouteRow032Check j :=
  Scan000325.checkRow (w := 84) RouteRow032 (fun j route =>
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
def RouteRow033 : Array (Route 1) := singleRoutes% "1317:0;1318:0;1319:0;1320:0;1322:0;1321:0;\
    1323:0;1324:0;1325:0;1326:0;1343:0;1342:0;1344:0;1345:0;1347:0;1346:0;1349:0;1348:0;1350:0\
    \x3b1351:0;1352:0;1354:0;1353:0;1357:0;1358:0;1355:0;1356:0;1359:0;1360:0;1361:0;1362:0;13\
    63:0;1365:0;1364:0;1366:0;1367:0;1368:0;1369:0;1384:0;1383:0;1385:0;1386:0;1387:0;1388:0;1\
    390:0;1389:0;1391:0;1392:0;1393:0;1394:0;1395:0;1371:0;1370:0;1372:0;1373:0;1374:0;1375:0;\
    1377:0;1376:0;1378:0;1379:0;1380:0;1381:0;1382:0;1397:0;1396:0;1398:0;1399:0;1401:0;1400:0\
    \x3b1402:0;1404:0;1403:0;1405:0;1406:0;1407:0;1409:0;1408:0;1410:0;1412:0;1411:0;1413:0;14\
    14:0"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 83) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 83, RouteRow033Check j :=
  Scan000325.checkRow (w := 83) RouteRow033 (fun j route =>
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
def RouteRow034 : Array (Route 1) := singleRoutes% "1415:0;1416:0;1417:0;1419:0;1418:0;1420:0;\
    1421:0;1422:0;1423:0;1440:0;1439:0;1441:0;1442:0;1444:0;1443:0;1446:0;1445:0;1447:0;1448:0\
    \x3b1449:0;1451:0;1450:0;1454:0;1455:0;1452:0;1453:0;1456:0;1457:0;1458:0;1459:0;1460:0;14\
    62:0;1461:0;1463:0;1464:0;1465:0;1466:0;1481:0;1480:0;1482:0;1483:0;1484:0;1485:0;1487:0;1\
    486:0;1488:0;1489:0;1490:0;1491:0;1492:0;1468:0;1467:0;1469:0;1470:0;1471:0;1472:0;1474:0;\
    1473:0;1475:0;1476:0;1477:0;1478:0;1479:0;1494:0;1493:0;1495:0;1496:0;1498:0;1497:0;1499:0\
    \x3b1501:0;1500:0;1502:0;1503:0;1504:0;1506:0;1505:0;1507:0;1509:0;1508:0;1510:0;1511:0"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 82) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 82, RouteRow034Check j :=
  Scan000325.checkRow (w := 82) RouteRow034 (fun j route =>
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
def RouteRow035 : Array (Route 1) := singleRoutes% "1512:0;1513:0;1515:0;1514:0;1516:0;1517:0;\
    1518:0;1519:0;1536:0;1535:0;1537:0;1538:0;1540:0;1539:0;1542:0;1541:0;1543:0;1544:0;1545:0\
    \x3b1547:0;1546:0;1550:0;1551:0;1548:0;1549:0;1552:0;1553:0;1554:0;1555:0;1556:0;1558:0;15\
    57:0;1559:0;1560:0;1561:0;1562:0;1577:0;1576:0;1578:0;1579:0;1580:0;1581:0;1583:0;1582:0;1\
    584:0;1585:0;1586:0;1587:0;1588:0;1564:0;1563:0;1565:0;1566:0;1567:0;1568:0;1570:0;1569:0;\
    1571:0;1572:0;1573:0;1574:0;1575:0;1590:0;1589:0;1591:0;1592:0;1594:0;1593:0;1595:0;1597:0\
    \x3b1596:0;1598:0;1599:0;1600:0;1602:0;1601:0;1603:0;1605:0;1604:0;1606:0;1607:0"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 81) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 81, RouteRow035Check j :=
  Scan000325.checkRow (w := 81) RouteRow035 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 1) := singleRoutes% "1608:0;1610:0;1609:0;1611:0;1612:0;1613:0;\
    1614:0;1631:0;1630:0;1632:0;1633:0;1635:0;1634:0;1637:0;1636:0;1638:0;1639:0;1640:0;1642:0\
    \x3b1641:0;1645:0;1646:0;1643:0;1644:0;1647:0;1648:0;1649:0;1650:0;1651:0;1653:0;1652:0;16\
    54:0;1655:0;1656:0;1657:0;1672:0;1671:0;1673:0;1674:0;1675:0;1676:0;1678:0;1677:0;1679:0;1\
    680:0;1681:0;1682:0;1683:0;1659:0;1658:0;1660:0;1661:0;1662:0;1663:0;1665:0;1664:0;1666:0;\
    1667:0;1668:0;1669:0;1670:0;1685:0;1684:0;1686:0;1687:0;1689:0;1688:0;1690:0;1692:0;1691:0\
    \x3b1693:0;1694:0;1695:0;1697:0;1696:0;1698:0;1700:0;1699:0;1701:0;1702:0"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 80) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 80, RouteRow036Check j :=
  Scan000325.checkRow (w := 80) RouteRow036 (fun j route =>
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
def RouteRow037 : Array (Route 1) := singleRoutes% "1797:0;2256:;1798:0;1799:0;1800:0;1801:0;1\
    818:0;1817:0;1819:0;1820:0;1822:0;1821:0;1824:0;1823:0;1825:0;1826:0;1827:0;1829:0;1828:0;\
    1832:0;1833:0;1830:0;1831:0;1834:0;1835:0;1836:0;1837:0;1838:0;1840:0;1839:0;1841:0;1842:0\
    \x3b1843:0;1844:0;1859:0;1858:0;1860:0;1861:0;1862:0;1863:0;1865:0;1864:0;1866:0;1867:0;18\
    68:0;1869:0;1870:0;1846:0;1845:0;1847:0;1848:0;1849:0;1850:0;1852:0;1851:0;1853:0;1854:0;1\
    855:0;1856:0;1857:0;1872:0;1871:0;1873:0;1874:0;1876:0;1875:0;1877:0;1879:0;1878:0;1880:0;\
    1881:0;1882:0;1884:0;1883:0;1885:0;1887:0;1886:0;1888:0;1889:0"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 79) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 79, RouteRow037Check j :=
  Scan000325.checkRow (w := 79) RouteRow037 (fun j route =>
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
def RouteRow038 : Array (Route 1) := singleRoutes% "1703:0;1705:0;1706:0;1707:0;1708:0;1725:0;\
    1724:0;1726:0;1727:0;1729:0;1728:0;1731:0;1730:0;1732:0;1733:0;1734:0;1736:0;1735:0;1739:0\
    \x3b1740:0;1737:0;1738:0;1741:0;1742:0;1743:0;1744:0;1745:0;1747:0;1746:0;1748:0;1749:0;17\
    50:0;1751:0;1766:0;1765:0;1767:0;1768:0;1769:0;1770:0;1772:0;1771:0;1773:0;1774:0;1775:0;1\
    776:0;1777:0;1753:0;1752:0;1754:0;1755:0;1756:0;1757:0;1759:0;1758:0;1760:0;1761:0;1762:0;\
    1763:0;1764:0;1779:0;1778:0;1780:0;1781:0;1783:0;1782:0;1784:0;1786:0;1785:0;1787:0;1788:0\
    \x3b1789:0;1791:0;1790:0;1792:0;1794:0;1793:0;1795:0;1796:0"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 78) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 78, RouteRow038Check j :=
  Scan000325.checkRow (w := 78) RouteRow038 (fun j route =>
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
def RouteRow039 : Array (Route 1) := singleRoutes% "1890:0;1891:0;1892:0;1893:0;1910:0;1909:0;\
    1911:0;1912:0;1914:0;1913:0;1916:0;1915:0;1917:0;1918:0;1919:0;1921:0;1920:0;1924:0;1925:0\
    \x3b1922:0;1923:0;1926:0;1927:0;1928:0;1929:0;1930:0;1932:0;1931:0;1933:0;1934:0;1935:0;19\
    36:0;1951:0;1950:0;1952:0;1953:0;1954:0;1955:0;1957:0;1956:0;1958:0;1959:0;1960:0;1961:0;1\
    962:0;1938:0;1937:0;1939:0;1940:0;1941:0;1942:0;1944:0;1943:0;1945:0;1946:0;1947:0;1948:0;\
    1949:0;1964:0;1963:0;1965:0;1966:0;1968:0;1967:0;1969:0;1971:0;1970:0;1972:0;1973:0;1974:0\
    \x3b1976:0;1975:0;1977:0;1979:0;1978:0;1980:0;1981:0"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 77) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 77, RouteRow039Check j :=
  Scan000325.checkRow (w := 77) RouteRow039 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 1) := singleRoutes% "1982:0;1983:0;1984:0;2001:0;2000:0;2002:0;\
    2003:0;2005:0;2004:0;2007:0;2006:0;2008:0;2009:0;2010:0;2012:0;2011:0;2015:0;2016:0;2013:0\
    \x3b2014:0;2017:0;2018:0;2019:0;2020:0;2021:0;2023:0;2022:0;2024:0;2025:0;2026:0;2027:0;20\
    42:0;2041:0;2043:0;2044:0;2045:0;2046:0;2048:0;2047:0;2049:0;2050:0;2051:0;2052:0;2053:0;2\
    029:0;2028:0;2030:0;2031:0;2032:0;2033:0;2035:0;2034:0;2036:0;2037:0;2038:0;2039:0;2040:0;\
    2055:0;2054:0;2056:0;2057:0;2059:0;2058:0;2060:0;2062:0;2061:0;2063:0;2064:0;2065:0;2067:0\
    \x3b2066:0;2068:0;2070:0;2069:0;2071:0;2072:0"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 76) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 76, RouteRow040Check j :=
  Scan000325.checkRow (w := 76) RouteRow040 (fun j route =>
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
def RouteRow041 : Array (Route 1) := singleRoutes% "2073:0;2074:0;2091:0;2090:0;2092:0;2093:0;\
    2095:0;2094:0;2097:0;2096:0;2098:0;2099:0;2100:0;2102:0;2101:0;2105:0;2106:0;2103:0;2104:0\
    \x3b2107:0;2108:0;2109:0;2110:0;2111:0;2113:0;2112:0;2114:0;2115:0;2116:0;2117:0;2132:0;21\
    31:0;2133:0;2134:0;2135:0;2136:0;2138:0;2137:0;2139:0;2140:0;2141:0;2142:0;2143:0;2119:0;2\
    118:0;2120:0;2121:0;2122:0;2123:0;2125:0;2124:0;2126:0;2127:0;2128:0;2129:0;2130:0;2145:0;\
    2144:0;2146:0;2147:0;2149:0;2148:0;2150:0;2152:0;2151:0;2153:0;2154:0;2155:0;2157:0;2156:0\
    \x3b2158:0;2160:0;2159:0;2161:0;2162:0"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 75) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 75, RouteRow041Check j :=
  Scan000325.checkRow (w := 75) RouteRow041 (fun j route =>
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
def RouteRow042 : Array (Route 1) := singleRoutes% "2163:0;2180:0;2179:0;2181:0;2182:0;2184:0;\
    2183:0;2186:0;2185:0;2187:0;2188:0;2189:0;2191:0;2190:0;2194:0;2195:0;2192:0;2193:0;2196:0\
    \x3b2197:0;2198:0;2199:0;2200:0;2202:0;2201:0;2203:0;2204:0;2205:0;2206:0;2221:0;2220:0;22\
    22:0;2223:0;2224:0;2225:0;2227:0;2226:0;2228:0;2229:0;2230:0;2231:0;2232:0;2208:0;2207:0;2\
    209:0;2210:0;2211:0;2212:0;2214:0;2213:0;2215:0;2216:0;2217:0;2218:0;2219:0;2234:0;2233:0;\
    2235:0;2236:0;2238:0;2237:0;2239:0;2241:0;2240:0;2242:0;2243:0;2244:0;2246:0;2245:0;2247:0\
    \x3b2249:0;2248:0;2250:0;2251:0"

/-- The route validity condition for a column of row 042. -/
abbrev RouteRow042Check (j : Fin 74) : Prop :=
  let route := (RouteRow042[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (42, 42 + j.val) = true

theorem RouteRow042OK : ∀ j : Fin 74, RouteRow042Check j :=
  Scan000325.checkRow (w := 74) RouteRow042 (fun j route =>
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
def RouteRow043 : Array (Route 1) := singleRoutes% "2257:;2258:;2259:;2260:;2261:;2262:;2263:;2264\
    :;2265:;2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2277:;2278:;2279:;22\
    80:;2281:;2282:;2283:;2284:;2285:;2286:;2287:;2288:;2289:;2290:;2291:;2292:;2293:;2294:;2295:;\
    2296:;2297:;2298:;2299:;2300:;2301:;2302:;2303:;2304:;2305:;2306:;2307:;2308:;2309:;2310:;2311\
    :;2312:;2313:;2314:;2315:;2316:;2317:;2318:;2319:;2320:;2321:;2322:;2323:;2324:;2325:;2326:;23\
    27:;2328:;2329:"

/-- The route validity condition for a column of row 043. -/
abbrev RouteRow043Check (j : Fin 73) : Prop :=
  let route := (RouteRow043[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (43, 43 + j.val) = true

theorem RouteRow043OK : ∀ j : Fin 73, RouteRow043Check j :=
  Scan000325.checkRow (w := 73) RouteRow043 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 044. -/
def RouteRow044 : Array (Route 1) := singleRoutes% "2257:0;2259:0;2260:0;2262:0;2261:0;2264:0;\
    2263:0;2265:0;2266:0;2267:0;2269:0;2268:0;2272:0;2273:0;2270:0;2271:0;2274:0;2275:0;2276:0\
    \x3b2277:0;2278:0;2280:0;2279:0;2281:0;2282:0;2283:0;2284:0;2299:0;2298:0;2300:0;2301:0;23\
    02:0;2303:0;2305:0;2304:0;2306:0;2307:0;2308:0;2309:0;2310:0;2286:0;2285:0;2287:0;2288:0;2\
    289:0;2290:0;2292:0;2291:0;2293:0;2294:0;2295:0;2296:0;2297:0;2312:0;2311:0;2313:0;2314:0;\
    2316:0;2315:0;2317:0;2319:0;2318:0;2320:0;2321:0;2322:0;2324:0;2323:0;2325:0;2327:0;2326:0\
    \x3b2328:0;2329:0"

/-- The route validity condition for a column of row 044. -/
abbrev RouteRow044Check (j : Fin 72) : Prop :=
  let route := (RouteRow044[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (44, 44 + j.val) = true

theorem RouteRow044OK : ∀ j : Fin 72, RouteRow044Check j :=
  Scan000325.checkRow (w := 72) RouteRow044 (fun j route =>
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
def RouteRow045 : Array (Route 1) := singleRoutes% "2330:;2331:;2332:;2332:0;2333:;2333:0;2334:;23\
    35:;2336:;2337:;2337:0;2338:;2339:;2338:0;2339:0;2340:;2341:;2342:;2343:;2344:;2345:;2345:0;23\
    46:;2347:;2348:;2349:;2350:;2351:;2352:;2353:;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;\
    2362:;2351:0;2350:0;2352:0;2353:0;2354:0;2355:0;2357:0;2356:0;2358:0;2359:0;2360:0;2361:0;2362\
    :0;2363:;2363:0;2364:;2365:;2366:;2366:0;2367:;2368:;2368:0;2369:;2370:;2371:;2372:;2372:0;237\
    3:;2374:;2374:0;2375:;2376:"

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 71) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 71, RouteRow045Check j :=
  Scan000325.checkRow (w := 71) RouteRow045 (fun j route =>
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
def RouteRow046 : Array (Route 1) := singleRoutes% "2377:;2378:;2378:0;2379:;2379:0;2380:;2381:;23\
    82:;2383:;2383:0;2384:;2385:;2384:0;2385:0;2386:;2387:;2388:;2389:;2390:;2391:;2391:0;2392:;23\
    93:;2394:;2395:;2396:;2397:;2398:;2399:;2400:;2401:;2402:;2403:;2404:;2405:;2406:;2407:;2408:;\
    2397:0;2396:0;2398:0;2399:0;2400:0;2401:0;2403:0;2402:0;2404:0;2405:0;2406:0;2407:0;2408:0;240\
    9:;2409:0;2410:;2411:;2412:;2412:0;2413:;2414:;2414:0;2415:;2416:;2417:;2418:;2418:0;2419:;242\
    0:;2420:0;2421:;2422:"

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 70) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 70, RouteRow046Check j :=
  Scan000325.checkRow (w := 70) RouteRow046 (fun j route =>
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
def RouteRow047 : Array (Route 1) := singleRoutes% "2423:;2424:;2425:;2426:;2427:;2428:;2429:;2430\
    :;2431:;2432:;2433:;2434:;2435:;2436:;2437:;2438:;2439:;2440:;2441:;2442:;2443:;2444:;2445:;24\
    46:;2447:;2448:;2449:;2450:;2451:;2452:;2453:;2454:;2455:;2456:;2457:;2458:;2459:;2460:;2461:;\
    2462:;2463:;2464:;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473:;2474:;2475:;2476:;2477\
    :;2478:;2479:;2480:;2481:;2482:;2483:;2484:;2485:;2486:;2487:;2488:;2489:;2490:;2491:"

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 69) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 69, RouteRow047Check j :=
  Scan000325.checkRow (w := 69) RouteRow047 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 1) := singleRoutes% "2423:0;2426:0;2425:0;2427:0;2428:0;2429:0;\
    2431:0;2430:0;2434:0;2435:0;2432:0;2433:0;2436:0;2437:0;2438:0;2439:0;2440:0;2442:0;2441:0\
    \x3b2443:0;2444:0;2445:0;2446:0;2461:0;2460:0;2462:0;2463:0;2464:0;2465:0;2467:0;2466:0;24\
    68:0;2469:0;2470:0;2471:0;2472:0;2448:0;2447:0;2449:0;2450:0;2451:0;2452:0;2454:0;2453:0;2\
    455:0;2456:0;2457:0;2458:0;2459:0;2474:0;2473:0;2475:0;2476:0;2478:0;2477:0;2479:0;2481:0;\
    2480:0;2482:0;2483:0;2484:0;2486:0;2485:0;2487:0;2489:0;2488:0;2490:0;2491:0"

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 68) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 68, RouteRow048Check j :=
  Scan000325.checkRow (w := 68) RouteRow048 (fun j route =>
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
def RouteRow049 : Array (Route 1) := singleRoutes% "2492:;2493:;2494:;2495:;2496:;2497:;2498:;2499\
    :;2500:;2501:;2502:;2503:;2504:;2505:;2506:;2507:;2508:;2509:;2510:;2511:;2512:;2513:;2514:;25\
    15:;2516:;2517:;2518:;2519:;2520:;2521:;2522:;2523:;2524:;2525:;2526:;2527:;2528:;2529:;2530:;\
    2531:;2532:;2533:;2534:;2535:;2536:;2537:;2538:;2539:;2540:;2541:;2542:;2543:;2544:;2545:;2546\
    :;2547:;2548:;2549:;2550:;2551:;2552:;2553:;2554:;2555:;2556:;2557:;2558:"

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 67) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 67, RouteRow049Check j :=
  Scan000325.checkRow (w := 67) RouteRow049 (fun j route =>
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
def RouteRow050 : Array (Route 1) := singleRoutes% "2492:0;2494:0;2495:0;2496:0;2498:0;2497:0;\
    2501:0;2502:0;2499:0;2500:0;2503:0;2504:0;2505:0;2506:0;2507:0;2509:0;2508:0;2510:0;2511:0\
    \x3b2512:0;2513:0;2528:0;2527:0;2529:0;2530:0;2531:0;2532:0;2534:0;2533:0;2535:0;2536:0;25\
    37:0;2538:0;2539:0;2515:0;2514:0;2516:0;2517:0;2518:0;2519:0;2521:0;2520:0;2522:0;2523:0;2\
    524:0;2525:0;2526:0;2541:0;2540:0;2542:0;2543:0;2545:0;2544:0;2546:0;2548:0;2547:0;2549:0;\
    2550:0;2551:0;2553:0;2552:0;2554:0;2556:0;2555:0;2557:0;2558:0"

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 66) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 66, RouteRow050Check j :=
  Scan000325.checkRow (w := 66) RouteRow050 (fun j route =>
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
def RouteRow051 : Array (Route 1) := singleRoutes% "2559:;2560:;2561:;2562:;2562:0;2563:;2564:;256\
    3:0;2564:0;2565:;2566:;2567:;2568:;2569:;2570:;2570:0;2571:;2572:;2573:;2574:;2575:;2576:;2577\
    :;2578:;2579:;2580:;2581:;2582:;2583:;2584:;2585:;2586:;2587:;2576:0;2575:0;2577:0;2578:0;2579\
    :0;2580:0;2582:0;2581:0;2583:0;2584:0;2585:0;2586:0;2587:0;2588:;2588:0;2589:;2590:;2591:;2591\
    :0;2592:;2593:;2593:0;2594:;2595:;2596:;2597:;2597:0;2598:;2599:;2599:0;2600:;2601:"

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 65) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 65, RouteRow051Check j :=
  Scan000325.checkRow (w := 65) RouteRow051 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 052. -/
def RouteRow052 : Array (Route 1) := singleRoutes% "2602:;2603:;2604:;2604:0;2605:;2606:;2605:0;26\
    06:0;2607:;2608:;2609:;2610:;2611:;2612:;2612:0;2613:;2614:;2615:;2616:;2617:;2618:;2619:;2620\
    :;2621:;2622:;2623:;2624:;2625:;2626:;2627:;2628:;2629:;2618:0;2617:0;2619:0;2620:0;2621:0;262\
    2:0;2624:0;2623:0;2625:0;2626:0;2627:0;2628:0;2629:0;2630:;2630:0;2631:;2632:;2633:;2633:0;263\
    4:;2635:;2635:0;2636:;2637:;2638:;2639:;2639:0;2640:;2641:;2641:0;2642:;2643:"

/-- The route validity condition for a column of row 052. -/
abbrev RouteRow052Check (j : Fin 64) : Prop :=
  let route := (RouteRow052[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (52, 52 + j.val) = true

theorem RouteRow052OK : ∀ j : Fin 64, RouteRow052Check j :=
  Scan000325.checkRow (w := 64) RouteRow052 (fun j route =>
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
def RouteRow053 : Array (Route 1) := singleRoutes% "2644:;2645:;2645:0;2646:;2647:;2646:0;2647:0;2\
    648:;2649:;2650:;2651:;2652:;2653:;2653:0;2654:;2655:;2656:;2657:;2658:;2659:;2660:;2661:;2662\
    :;2663:;2664:;2665:;2666:;2667:;2668:;2669:;2670:;2659:0;2658:0;2660:0;2661:0;2662:0;2663:0;26\
    65:0;2664:0;2666:0;2667:0;2668:0;2669:0;2670:0;2671:;2671:0;2672:;2673:;2674:;2674:0;2675:;267\
    6:;2676:0;2677:;2678:;2679:;2680:;2680:0;2681:;2682:;2682:0;2683:;2684:"

/-- The route validity condition for a column of row 053. -/
abbrev RouteRow053Check (j : Fin 63) : Prop :=
  let route := (RouteRow053[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (53, 53 + j.val) = true

theorem RouteRow053OK : ∀ j : Fin 63, RouteRow053Check j :=
  Scan000325.checkRow (w := 63) RouteRow053 (fun j route =>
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
def RouteRow054 : Array (Route 1) := singleRoutes% "2685:;2686:;2687:;2688:;2689:;2690:;2691:;2692\
    :;2693:;2694:;2695:;2696:;2697:;2698:;2699:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707:;27\
    08:;2709:;2710:;2711:;2712:;2713:;2714:;2715:;2716:;2717:;2718:;2719:;2720:;2721:;2722:;2723:;\
    2724:;2725:;2726:;2727:;2728:;2729:;2730:;2731:;2732:;2733:;2734:;2735:;2736:;2737:;2738:;2739\
    :;2740:;2741:;2742:;2743:;2744:;2745:;2746:"

/-- The route validity condition for a column of row 054. -/
abbrev RouteRow054Check (j : Fin 62) : Prop :=
  let route := (RouteRow054[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (54, 54 + j.val) = true

theorem RouteRow054OK : ∀ j : Fin 62, RouteRow054Check j :=
  Scan000325.checkRow (w := 62) RouteRow054 (fun j route =>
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
def RouteRow055 : Array (Route 1) := singleRoutes% "2685:0;2689:0;2690:0;2687:0;2688:0;2691:0;\
    2692:0;2693:0;2694:0;2695:0;2697:0;2696:0;2698:0;2699:0;2700:0;2701:0;2716:0;2715:0;2717:0\
    \x3b2718:0;2719:0;2720:0;2722:0;2721:0;2723:0;2724:0;2725:0;2726:0;2727:0;2703:0;2702:0;27\
    04:0;2705:0;2706:0;2707:0;2709:0;2708:0;2710:0;2711:0;2712:0;2713:0;2714:0;2729:0;2728:0;2\
    730:0;2731:0;2733:0;2732:0;2734:0;2736:0;2735:0;2737:0;2738:0;2739:0;2741:0;2740:0;2742:0;\
    2744:0;2743:0;2745:0;2746:0"

/-- The route validity condition for a column of row 055. -/
abbrev RouteRow055Check (j : Fin 61) : Prop :=
  let route := (RouteRow055[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (55, 55 + j.val) = true

theorem RouteRow055OK : ∀ j : Fin 61, RouteRow055Check j :=
  Scan000325.checkRow (w := 61) RouteRow055 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 056. -/
def RouteRow056 : Array (Route 1) := singleRoutes% "2747:;2748:;2749:;2750:;2751:;2752:;2753:;2754\
    :;2755:;2756:;2757:;2758:;2759:;2760:;2761:;2762:;2763:;2764:;2765:;2766:;2767:;2768:;2769:;27\
    70:;2771:;2772:;2773:;2774:;2775:;2776:;2777:;2778:;2779:;2780:;2781:;2782:;2783:;2784:;2785:;\
    2786:;2787:;2788:;2789:;2790:;2791:;2792:;2793:;2794:;2795:;2796:;2797:;2798:;2799:;2800:;2801\
    :;2802:;2803:;2804:;2805:;2806:"

/-- The route validity condition for a column of row 056. -/
abbrev RouteRow056Check (j : Fin 60) : Prop :=
  let route := (RouteRow056[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (56, 56 + j.val) = true

theorem RouteRow056OK : ∀ j : Fin 60, RouteRow056Check j :=
  Scan000325.checkRow (w := 60) RouteRow056 (fun j route =>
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
def RouteRow057 : Array (Route 1) := singleRoutes% "2807:;2808:;2809:;2810:;2811:;2812:;2813:;2814\
    :;2815:;2816:;2817:;2818:;2819:;2820:;2821:;2822:;2823:;2824:;2825:;2826:;2827:;2828:;2829:;28\
    30:;2831:;2832:;2833:;2834:;2835:;2836:;2837:;2838:;2839:;2840:;2841:;2842:;2843:;2844:;2845:;\
    2846:;2847:;2848:;2849:;2850:;2851:;2852:;2853:;2854:;2855:;2856:;2857:;2858:;2859:;2860:;2861\
    :;2862:;2863:;2864:;2865:"

/-- The route validity condition for a column of row 057. -/
abbrev RouteRow057Check (j : Fin 59) : Prop :=
  let route := (RouteRow057[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (57, 57 + j.val) = true

theorem RouteRow057OK : ∀ j : Fin 59, RouteRow057Check j :=
  Scan000325.checkRow (w := 59) RouteRow057 (fun j route =>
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
def RouteRow058 : Array (Route 1) := singleRoutes% "2747:0;2748:0;2751:0;2752:0;2753:0;2754:0;\
    2755:0;2757:0;2756:0;2758:0;2759:0;2760:0;2761:0;2776:0;2775:0;2777:0;2778:0;2779:0;2780:0\
    \x3b2782:0;2781:0;2783:0;2784:0;2785:0;2786:0;2787:0;2763:0;2762:0;2764:0;2765:0;2766:0;27\
    67:0;2769:0;2768:0;2770:0;2771:0;2772:0;2773:0;2774:0;2789:0;2788:0;2790:0;2791:0;2793:0;2\
    792:0;2794:0;2796:0;2795:0;2797:0;2798:0;2799:0;2801:0;2800:0;2802:0;2804:0;2803:0;2805:0;\
    2806:0"

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 58) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 58, RouteRow058Check j :=
  Scan000325.checkRow (w := 58) RouteRow058 (fun j route =>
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
def RouteRow059 : Array (Route 1) := singleRoutes% "2807:0;2810:0;2811:0;2812:0;2813:0;2814:0;\
    2816:0;2815:0;2817:0;2818:0;2819:0;2820:0;2835:0;2834:0;2836:0;2837:0;2838:0;2839:0;2841:0\
    \x3b2840:0;2842:0;2843:0;2844:0;2845:0;2846:0;2822:0;2821:0;2823:0;2824:0;2825:0;2826:0;28\
    28:0;2827:0;2829:0;2830:0;2831:0;2832:0;2833:0;2848:0;2847:0;2849:0;2850:0;2852:0;2851:0;2\
    853:0;2855:0;2854:0;2856:0;2857:0;2858:0;2860:0;2859:0;2861:0;2863:0;2862:0;2864:0;2865:0"

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 57) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 57, RouteRow059Check j :=
  Scan000325.checkRow (w := 57) RouteRow059 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 1) := singleRoutes% "2866:;2867:;2868:;2869:;2870:;2871:;2871:0;287\
    2:;2873:;2874:;2875:;2876:;2877:;2878:;2879:;2880:;2881:;2882:;2883:;2884:;2885:;2886:;2887:;2\
    888:;2877:0;2876:0;2878:0;2879:0;2880:0;2881:0;2883:0;2882:0;2884:0;2885:0;2886:0;2887:0;2888:\
    0;2889:;2889:0;2890:;2891:;2892:;2892:0;2893:;2894:;2894:0;2895:;2896:;2897:;2898:;2898:0;2899\
    :;2900:;2900:0;2901:;2902:"

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 56) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 56, RouteRow060Check j :=
  Scan000325.checkRow (w := 56) RouteRow060 (fun j route =>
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
def RouteRow061 : Array (Route 1) := singleRoutes% "2903:;2904:;2905:;2906:;2907:;2907:0;2908:;290\
    9:;2910:;2911:;2912:;2913:;2914:;2915:;2916:;2917:;2918:;2919:;2920:;2921:;2922:;2923:;2924:;2\
    913:0;2912:0;2914:0;2915:0;2916:0;2917:0;2919:0;2918:0;2920:0;2921:0;2922:0;2923:0;2924:0;2925\
    :;2925:0;2926:;2927:;2928:;2928:0;2929:;2930:;2930:0;2931:;2932:;2933:;2934:;2934:0;2935:;2936\
    :;2936:0;2937:;2938:"

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 55) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 55, RouteRow061Check j :=
  Scan000325.checkRow (w := 55) RouteRow061 (fun j route =>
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
def RouteRow062 : Array (Route 1) := singleRoutes% "2939:;2940:;2941:;2942:;2942:0;2943:;2944:;294\
    5:;2946:;2947:;2948:;2949:;2950:;2951:;2952:;2953:;2954:;2955:;2956:;2957:;2958:;2959:;2948:0;\
    2947:0;2949:0;2950:0;2951:0;2952:0;2954:0;2953:0;2955:0;2956:0;2957:0;2958:0;2959:0;2960:;2960\
    :0;2961:;2962:;2963:;2963:0;2964:;2965:;2965:0;2966:;2967:;2968:;2969:;2969:0;2970:;2971:;2971\
    :0;2972:;2973:"

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 54) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 54, RouteRow062Check j :=
  Scan000325.checkRow (w := 54) RouteRow062 (fun j route =>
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
def RouteRow063 : Array (Route 1) := singleRoutes% "2974:;2975:;2976:;2976:0;2977:;2978:;2979:\
    \x3b2980:;2981:;2982:;2983:;2984:;2985:;2986:;2987:;2988:;2989:;2990:;2991:;2992:;2993:;29\
    82:0;2981:0;2983:0;2984:0;2985:0;2986:0;2988:0;2987:0;2989:0;2990:0;2991:0;2992:0;2993:0;2\
    994:;2994:0;2995:;2996:;2997:;2997:0;2998:;2999:;2999:0;3000:;3001:;3002:;3003:;3003:0;300\
    4:;3005:;3005:0;3006:;3007:"

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 53) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 53, RouteRow063Check j :=
  Scan000325.checkRow (w := 53) RouteRow063 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 1) := singleRoutes% "3008:;3009:;3009:0;3010:;3011:;3012:;3013:;301\
    4:;3015:;3016:;3017:;3018:;3019:;3020:;3021:;3022:;3023:;3024:;3025:;3026:;3015:0;3014:0;3016:\
    0;3017:0;3018:0;3019:0;3021:0;3020:0;3022:0;3023:0;3024:0;3025:0;3026:0;3027:;3027:0;3028:;302\
    9:;3030:;3030:0;3031:;3032:;3032:0;3033:;3034:;3035:;3036:;3036:0;3037:;3038:;3038:0;3039:;304\
    0:"

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 52) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 52, RouteRow064Check j :=
  Scan000325.checkRow (w := 52) RouteRow064 (fun j route =>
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
def RouteRow065 : Array (Route 1) := singleRoutes% "3041:;3042:;3043:;3044:;3045:;3046:;3047:;3048\
    :;3049:;3050:;3051:;3052:;3053:;3054:;3055:;3056:;3057:;3058:;3059:;3060:;3061:;3062:;3063:;30\
    64:;3065:;3066:;3067:;3068:;3069:;3070:;3071:;3072:;3073:;3074:;3075:;3076:;3077:;3078:;3079:;\
    3080:;3081:;3082:;3083:;3084:;3085:;3086:;3087:;3088:;3089:;3090:;3091:"

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 51) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 51, RouteRow065Check j :=
  Scan000325.checkRow (w := 51) RouteRow065 (fun j route =>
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
def RouteRow066 : Array (Route 1) := singleRoutes% "3041:0;3043:0;3044:0;3045:0;3046:0;3061:0;\
    3060:0;3062:0;3063:0;3064:0;3065:0;3067:0;3066:0;3068:0;3069:0;3070:0;3071:0;3072:0;3048:0\
    \x3b3047:0;3049:0;3050:0;3051:0;3052:0;3054:0;3053:0;3055:0;3056:0;3057:0;3058:0;3059:0;30\
    74:0;3073:0;3075:0;3076:0;3078:0;3077:0;3079:0;3081:0;3080:0;3082:0;3083:0;3084:0;3086:0;3\
    085:0;3087:0;3089:0;3088:0;3090:0;3091:0"

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 50) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 50, RouteRow066Check j :=
  Scan000325.checkRow (w := 50) RouteRow066 (fun j route =>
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
def RouteRow067 : Array (Route 1) := singleRoutes% "3092:;3093:;3094:;3095:;3096:;3097:;3098:;3099\
    :;3100:;3101:;3102:;3103:;3104:;3105:;3106:;3107:;3108:;3097:0;3096:0;3098:0;3099:0;3100:0;310\
    1:0;3103:0;3102:0;3104:0;3105:0;3106:0;3107:0;3108:0;3109:;3109:0;3110:;3111:;3112:;3112:0;311\
    3:;3114:;3114:0;3115:;3116:;3117:;3118:;3118:0;3119:;3120:;3120:0;3121:;3122:"

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 49) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 49, RouteRow067Check j :=
  Scan000325.checkRow (w := 49) RouteRow067 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 1) := singleRoutes% "3123:;3124:;3125:;3126:;3127:;3128:;3129:;3130\
    :;3131:;3132:;3133:;3134:;3135:;3136:;3137:;3138:;3127:0;3126:0;3128:0;3129:0;3130:0;3131:0;31\
    33:0;3132:0;3134:0;3135:0;3136:0;3137:0;3138:0;3139:;3139:0;3140:;3141:;3142:;3142:0;3143:;314\
    4:;3144:0;3145:;3146:;3147:;3148:;3148:0;3149:;3150:;3150:0;3151:;3152:"

/-- The route validity condition for a column of row 068. -/
abbrev RouteRow068Check (j : Fin 48) : Prop :=
  let route := (RouteRow068[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (68, 68 + j.val) = true

theorem RouteRow068OK : ∀ j : Fin 48, RouteRow068Check j :=
  Scan000325.checkRow (w := 48) RouteRow068 (fun j route =>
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
def RouteRow069 : Array (Route 1) := singleRoutes% "3153:;3154:;3155:;3156:;3157:;3158:;3159:;3160\
    :;3161:;3162:;3163:;3164:;3165:;3166:;3167:;3156:0;3155:0;3157:0;3158:0;3159:0;3160:0;3162:0;3\
    161:0;3163:0;3164:0;3165:0;3166:0;3167:0;3168:;3168:0;3169:;3170:;3171:;3171:0;3172:;3173:;317\
    3:0;3174:;3175:;3176:;3177:;3177:0;3178:;3179:;3179:0;3180:;3181:"

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 47) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 47, RouteRow069Check j :=
  Scan000325.checkRow (w := 47) RouteRow069 (fun j route =>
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
def RouteRow070 : Array (Route 1) := singleRoutes% "3182:;3183:;3184:;3185:;3186:;3187:;3188:;3189\
    :;3190:;3191:;3192:;3193:;3194:;3195:;3184:0;3183:0;3185:0;3186:0;3187:0;3188:0;3190:0;3189:0;\
    3191:0;3192:0;3193:0;3194:0;3195:0;3196:;3196:0;3197:;3198:;3199:;3199:0;3200:;3201:;3201:0;32\
    02:;3203:;3204:;3205:;3205:0;3206:;3207:;3207:0;3208:;3209:"

/-- The route validity condition for a column of row 070. -/
abbrev RouteRow070Check (j : Fin 46) : Prop :=
  let route := (RouteRow070[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (70, 70 + j.val) = true

theorem RouteRow070OK : ∀ j : Fin 46, RouteRow070Check j :=
  Scan000325.checkRow (w := 46) RouteRow070 (fun j route =>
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
def RouteRow071 : Array (Route 1) := singleRoutes% "3210:;3211:;3212:;3213:;3214:;3215:;3216:;3217\
    :;3218:;3219:;3220:;3221:;3222:;3223:;3224:;3225:;3226:;3227:;3228:;3229:;3230:;3231:;3232:;32\
    33:;3234:;3235:;3236:;3237:;3238:;3239:;3240:;3241:;3242:;3243:;3244:;3245:;3246:;3247:;3248:;\
    3249:;3250:;3251:;3252:;3253:;3254:"

/-- The route validity condition for a column of row 071. -/
abbrev RouteRow071Check (j : Fin 45) : Prop :=
  let route := (RouteRow071[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (71, 71 + j.val) = true

theorem RouteRow071OK : ∀ j : Fin 45, RouteRow071Check j :=
  Scan000325.checkRow (w := 45) RouteRow071 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 072. -/
def RouteRow072 : Array (Route 1) := singleRoutes% "3255:;3256:;3257:;3258:;3259:;3260:;3261:;3262\
    :;3263:;3264:;3265:;3266:;3267:;3268:;3269:;3270:;3271:;3272:;3273:;3274:;3275:;3276:;3277:;32\
    78:;3279:;3280:;3281:;3282:;3283:;3284:;3285:;3286:;3287:;3288:;3289:;3290:;3291:;3292:;3293:;\
    3294:;3295:;3296:;3297:;3298:"

/-- The route validity condition for a column of row 072. -/
abbrev RouteRow072Check (j : Fin 44) : Prop :=
  let route := (RouteRow072[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (72, 72 + j.val) = true

theorem RouteRow072OK : ∀ j : Fin 44, RouteRow072Check j :=
  Scan000325.checkRow (w := 44) RouteRow072 (fun j route =>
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
def RouteRow073 : Array (Route 1) := singleRoutes% "3299:;3300:;3301:;3302:;3303:;3304:;3305:;3306\
    :;3307:;3308:;3309:;3310:;3311:;3312:;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;3321:;33\
    22:;3323:;3324:;3325:;3326:;3327:;3328:;3329:;3330:;3331:;3332:;3333:;3334:;3335:;3336:;3337:;\
    3338:;3339:;3340:;3341:"

/-- The route validity condition for a column of row 073. -/
abbrev RouteRow073Check (j : Fin 43) : Prop :=
  let route := (RouteRow073[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (73, 73 + j.val) = true

theorem RouteRow073OK : ∀ j : Fin 43, RouteRow073Check j :=
  Scan000325.checkRow (w := 43) RouteRow073 (fun j route =>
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
def RouteRow074 : Array (Route 1) := singleRoutes% "3342:;3343:;3344:;3345:;3346:;3347:;3348:;3349\
    :;3350:;3351:;3352:;3353:;3354:;3355:;3356:;3357:;3358:;3359:;3360:;3361:;3362:;3363:;3364:;33\
    65:;3366:;3367:;3368:;3369:;3370:;3371:;3372:;3373:;3374:;3375:;3376:;3377:;3378:;3379:;3380:;\
    3381:;3382:;3383:"

/-- The route validity condition for a column of row 074. -/
abbrev RouteRow074Check (j : Fin 42) : Prop :=
  let route := (RouteRow074[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (74, 74 + j.val) = true

theorem RouteRow074OK : ∀ j : Fin 42, RouteRow074Check j :=
  Scan000325.checkRow (w := 42) RouteRow074 (fun j route =>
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
def RouteRow075 : Array (Route 1) := singleRoutes% "3384:;3385:;3386:;3387:;3388:;3389:;3390:;3391\
    :;3392:;3393:;3394:;3395:;3396:;3397:;3398:;3399:;3400:;3401:;3402:;3403:;3404:;3405:;3406:;34\
    07:;3408:;3409:;3410:;3411:;3412:;3413:;3414:;3415:;3416:;3417:;3418:;3419:;3420:;3421:;3422:;\
    3423:;3424:"

/-- The route validity condition for a column of row 075. -/
abbrev RouteRow075Check (j : Fin 41) : Prop :=
  let route := (RouteRow075[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (75, 75 + j.val) = true

theorem RouteRow075OK : ∀ j : Fin 41, RouteRow075Check j :=
  Scan000325.checkRow (w := 41) RouteRow075 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 076. -/
def RouteRow076 : Array (Route 1) := singleRoutes% "3425:;3426:;3427:;3428:;3429:;3430:;3431:;3432\
    :;3433:;3434:;3435:;3436:;3437:;3438:;3439:;3440:;3441:;3442:;3443:;3444:;3445:;3446:;3447:;34\
    48:;3449:;3450:;3451:;3452:;3453:;3454:;3455:;3456:;3457:;3458:;3459:;3460:;3461:;3462:;3463:;\
    3464:"

/-- The route validity condition for a column of row 076. -/
abbrev RouteRow076Check (j : Fin 40) : Prop :=
  let route := (RouteRow076[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (76, 76 + j.val) = true

theorem RouteRow076OK : ∀ j : Fin 40, RouteRow076Check j :=
  Scan000325.checkRow (w := 40) RouteRow076 (fun j route =>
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
def RouteRow077 : Array (Route 1) := singleRoutes% "3465:;3466:;3467:;3468:;3469:;3470:;3471:;3472\
    :;3473:;3474:;3475:;3476:;3477:;3478:;3479:;3480:;3481:;3482:;3483:;3484:;3485:;3486:;3487:;34\
    88:;3489:;3490:;3491:;3492:;3493:;3494:;3495:;3496:;3497:;3498:;3499:;3500:;3501:;3502:;3503:"

/-- The route validity condition for a column of row 077. -/
abbrev RouteRow077Check (j : Fin 39) : Prop :=
  let route := (RouteRow077[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (77, 77 + j.val) = true

theorem RouteRow077OK : ∀ j : Fin 39, RouteRow077Check j :=
  Scan000325.checkRow (w := 39) RouteRow077 (fun j route =>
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
def RouteRow078 : Array (Route 1) := singleRoutes% "3504:;3505:;3506:;3507:;3508:;3509:;3510:;3511\
    :;3512:;3513:;3514:;3515:;3516:;3517:;3518:;3519:;3520:;3521:;3522:;3523:;3524:;3525:;3526:;35\
    27:;3528:;3529:;3530:;3531:;3532:;3533:;3534:;3535:;3536:;3537:;3538:;3539:;3540:;3541:"

/-- The route validity condition for a column of row 078. -/
abbrev RouteRow078Check (j : Fin 38) : Prop :=
  let route := (RouteRow078[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (78, 78 + j.val) = true

theorem RouteRow078OK : ∀ j : Fin 38, RouteRow078Check j :=
  Scan000325.checkRow (w := 38) RouteRow078 (fun j route =>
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
def RouteRow079 : Array (Route 1) := singleRoutes% "3542:;3543:;3544:;3545:;3546:;3547:;3548:;3549\
    :;3550:;3551:;3552:;3553:;3554:;3555:;3556:;3557:;3558:;3559:;3560:;3561:;3562:;3563:;3564:;35\
    65:;3566:;3567:;3568:;3569:;3570:;3571:;3572:;3573:;3574:;3575:;3576:;3577:;3578:"

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 37) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 37, RouteRow079Check j :=
  Scan000325.checkRow (w := 37) RouteRow079 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 1) := singleRoutes% "3579:;3580:;3581:;3582:;3583:;3584:;3585:;3586\
    :;3587:;3588:;3589:;3590:;3591:;3592:;3593:;3594:;3595:;3596:;3597:;3598:;3599:;3600:;3601:;36\
    02:;3603:;3604:;3605:;3606:;3607:;3608:;3609:;3610:;3611:;3612:;3613:;3614:"

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 36) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 36, RouteRow080Check j :=
  Scan000325.checkRow (w := 36) RouteRow080 (fun j route =>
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
def RouteRow081 : Array (Route 1) := singleRoutes% "3615:;3616:;3617:;3618:;3619:;3620:;3621:;3622\
    :;3623:;3624:;3625:;3626:;3627:;3628:;3629:;3630:;3631:;3632:;3633:;3634:;3635:;3636:;3637:;36\
    38:;3639:;3640:;3641:;3642:;3643:;3644:;3645:;3646:;3647:;3648:;3649:"

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 35) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 35, RouteRow081Check j :=
  Scan000325.checkRow (w := 35) RouteRow081 (fun j route =>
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
def RouteRow082 : Array (Route 1) := singleRoutes% "3650:;3651:;3652:;3653:;3654:;3655:;3656:;3657\
    :;3658:;3659:;3660:;3661:;3662:;3663:;3664:;3665:;3666:;3667:;3668:;3669:;3670:;3671:;3672:;36\
    73:;3674:;3675:;3676:;3677:;3678:;3679:;3680:;3681:;3682:;3683:"

/-- The route validity condition for a column of row 082. -/
abbrev RouteRow082Check (j : Fin 34) : Prop :=
  let route := (RouteRow082[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (82, 82 + j.val) = true

theorem RouteRow082OK : ∀ j : Fin 34, RouteRow082Check j :=
  Scan000325.checkRow (w := 34) RouteRow082 (fun j route =>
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
def RouteRow083 : Array (Route 1) := singleRoutes% "3684:;3685:;3686:;3687:;3688:;3689:;3690:;3691\
    :;3692:;3693:;3694:;3695:;3696:;3697:;3698:;3699:;3700:;3701:;3702:;3703:;3704:;3705:;3706:;37\
    07:;3708:;3709:;3710:;3711:;3712:;3713:;3714:;3715:;3716:"

/-- The route validity condition for a column of row 083. -/
abbrev RouteRow083Check (j : Fin 33) : Prop :=
  let route := (RouteRow083[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (83, 83 + j.val) = true

theorem RouteRow083OK : ∀ j : Fin 33, RouteRow083Check j :=
  Scan000325.checkRow (w := 33) RouteRow083 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 084. -/
def RouteRow084 : Array (Route 1) := singleRoutes% "3255:0;3717:;3256:0;3257:0;3258:0;3259:0;3261:\
    0;3260:0;3262:0;3263:0;3264:0;3265:0;3266:0;3281:0;3280:0;3282:0;3283:0;3285:0;3284:0;3286:0;3\
    288:0;3287:0;3289:0;3290:0;3291:0;3293:0;3292:0;3294:0;3296:0;3295:0;3297:0;3298:0"

/-- The route validity condition for a column of row 084. -/
abbrev RouteRow084Check (j : Fin 32) : Prop :=
  let route := (RouteRow084[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (84, 84 + j.val) = true

theorem RouteRow084OK : ∀ j : Fin 32, RouteRow084Check j :=
  Scan000325.checkRow (w := 32) RouteRow084 (fun j route =>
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
def RouteRow085 : Array (Route 1) := singleRoutes% "3210:0;3212:0;3213:0;3214:0;3215:0;3217:0;3216\
    :0;3218:0;3219:0;3220:0;3221:0;3222:0;3237:0;3236:0;3238:0;3239:0;3241:0;3240:0;3242:0;3244:0;\
    3243:0;3245:0;3246:0;3247:0;3249:0;3248:0;3250:0;3252:0;3251:0;3253:0;3254:0"

/-- The route validity condition for a column of row 085. -/
abbrev RouteRow085Check (j : Fin 31) : Prop :=
  let route := (RouteRow085[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (85, 85 + j.val) = true

theorem RouteRow085OK : ∀ j : Fin 31, RouteRow085Check j :=
  Scan000325.checkRow (w := 31) RouteRow085 (fun j route =>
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
def RouteRow086 : Array (Route 1) := singleRoutes% "3299:0;3300:0;3301:0;3302:0;3304:0;3303:0;3305\
    :0;3306:0;3307:0;3308:0;3309:0;3324:0;3323:0;3325:0;3326:0;3328:0;3327:0;3329:0;3331:0;3330:0;\
    3332:0;3333:0;3334:0;3336:0;3335:0;3337:0;3339:0;3338:0;3340:0;3341:0"

/-- The route validity condition for a column of row 086. -/
abbrev RouteRow086Check (j : Fin 30) : Prop :=
  let route := (RouteRow086[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (86, 86 + j.val) = true

theorem RouteRow086OK : ∀ j : Fin 30, RouteRow086Check j :=
  Scan000325.checkRow (w := 30) RouteRow086 (fun j route =>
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
def RouteRow087 : Array (Route 1) := singleRoutes% "3342:0;3343:0;3344:0;3346:0;3345:0;3347:0;3348\
    :0;3349:0;3350:0;3351:0;3366:0;3365:0;3367:0;3368:0;3370:0;3369:0;3371:0;3373:0;3372:0;3374:0;\
    3375:0;3376:0;3378:0;3377:0;3379:0;3381:0;3380:0;3382:0;3383:0"

/-- The route validity condition for a column of row 087. -/
abbrev RouteRow087Check (j : Fin 29) : Prop :=
  let route := (RouteRow087[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (87, 87 + j.val) = true

theorem RouteRow087OK : ∀ j : Fin 29, RouteRow087Check j :=
  Scan000325.checkRow (w := 29) RouteRow087 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 1) := singleRoutes% "3384:0;3385:0;3387:0;3386:0;3388:0;3389:0;3390\
    :0;3391:0;3392:0;3407:0;3406:0;3408:0;3409:0;3411:0;3410:0;3412:0;3414:0;3413:0;3415:0;3416:0;\
    3417:0;3419:0;3418:0;3420:0;3422:0;3421:0;3423:0;3424:0"

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 28) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 28, RouteRow088Check j :=
  Scan000325.checkRow (w := 28) RouteRow088 (fun j route =>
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
def RouteRow089 : Array (Route 1) := singleRoutes% "3425:0;3427:0;3426:0;3428:0;3429:0;3430:0;3431\
    :0;3432:0;3447:0;3446:0;3448:0;3449:0;3451:0;3450:0;3452:0;3454:0;3453:0;3455:0;3456:0;3457:0;\
    3459:0;3458:0;3460:0;3462:0;3461:0;3463:0;3464:0"

/-- The route validity condition for a column of row 089. -/
abbrev RouteRow089Check (j : Fin 27) : Prop :=
  let route := (RouteRow089[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (89, 89 + j.val) = true

theorem RouteRow089OK : ∀ j : Fin 27, RouteRow089Check j :=
  Scan000325.checkRow (w := 27) RouteRow089 (fun j route =>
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
def RouteRow090 : Array (Route 1) := singleRoutes% "3504:0;3718:;3505:0;3506:0;3507:0;3508:0;3509:\
    0;3524:0;3523:0;3525:0;3526:0;3528:0;3527:0;3529:0;3531:0;3530:0;3532:0;3533:0;3534:0;3536:0;3\
    535:0;3537:0;3539:0;3538:0;3540:0;3541:0"

/-- The route validity condition for a column of row 090. -/
abbrev RouteRow090Check (j : Fin 26) : Prop :=
  let route := (RouteRow090[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (90, 90 + j.val) = true

theorem RouteRow090OK : ∀ j : Fin 26, RouteRow090Check j :=
  Scan000325.checkRow (w := 26) RouteRow090 (fun j route =>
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
def RouteRow091 : Array (Route 1) := singleRoutes% "3465:0;3467:0;3468:0;3469:0;3470:0;3471:0;3486\
    :0;3485:0;3487:0;3488:0;3490:0;3489:0;3491:0;3493:0;3492:0;3494:0;3495:0;3496:0;3498:0;3497:0;\
    3499:0;3501:0;3500:0;3502:0;3503:0"

/-- The route validity condition for a column of row 091. -/
abbrev RouteRow091Check (j : Fin 25) : Prop :=
  let route := (RouteRow091[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (91, 91 + j.val) = true

theorem RouteRow091OK : ∀ j : Fin 25, RouteRow091Check j :=
  Scan000325.checkRow (w := 25) RouteRow091 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 092. -/
def RouteRow092 : Array (Route 1) := singleRoutes% "3542:0;3543:0;3544:0;3545:0;3546:0;3561:0;3560\
    :0;3562:0;3563:0;3565:0;3564:0;3566:0;3568:0;3567:0;3569:0;3570:0;3571:0;3573:0;3572:0;3574:0;\
    3576:0;3575:0;3577:0;3578:0"

/-- The route validity condition for a column of row 092. -/
abbrev RouteRow092Check (j : Fin 24) : Prop :=
  let route := (RouteRow092[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (92, 92 + j.val) = true

theorem RouteRow092OK : ∀ j : Fin 24, RouteRow092Check j :=
  Scan000325.checkRow (w := 24) RouteRow092 (fun j route =>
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
def RouteRow093 : Array (Route 1) := singleRoutes% "3579:0;3580:0;3581:0;3582:0;3597:0;3596:0;3598\
    :0;3599:0;3601:0;3600:0;3602:0;3604:0;3603:0;3605:0;3606:0;3607:0;3609:0;3608:0;3610:0;3612:0;\
    3611:0;3613:0;3614:0"

/-- The route validity condition for a column of row 093. -/
abbrev RouteRow093Check (j : Fin 23) : Prop :=
  let route := (RouteRow093[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (93, 93 + j.val) = true

theorem RouteRow093OK : ∀ j : Fin 23, RouteRow093Check j :=
  Scan000325.checkRow (w := 23) RouteRow093 (fun j route =>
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
def RouteRow094 : Array (Route 1) := singleRoutes% "3615:0;3616:0;3617:0;3632:0;3631:0;3633:0;3634\
    :0;3636:0;3635:0;3637:0;3639:0;3638:0;3640:0;3641:0;3642:0;3644:0;3643:0;3645:0;3647:0;3646:0;\
    3648:0;3649:0"

/-- The route validity condition for a column of row 094. -/
abbrev RouteRow094Check (j : Fin 22) : Prop :=
  let route := (RouteRow094[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (94, 94 + j.val) = true

theorem RouteRow094OK : ∀ j : Fin 22, RouteRow094Check j :=
  Scan000325.checkRow (w := 22) RouteRow094 (fun j route =>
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
def RouteRow095 : Array (Route 1) := singleRoutes% "3650:0;3651:0;3666:0;3665:0;3667:0;3668:0;3670\
    :0;3669:0;3671:0;3673:0;3672:0;3674:0;3675:0;3676:0;3678:0;3677:0;3679:0;3681:0;3680:0;3682:0;\
    3683:0"

/-- The route validity condition for a column of row 095. -/
abbrev RouteRow095Check (j : Fin 21) : Prop :=
  let route := (RouteRow095[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (95, 95 + j.val) = true

theorem RouteRow095OK : ∀ j : Fin 21, RouteRow095Check j :=
  Scan000325.checkRow (w := 21) RouteRow095 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 096. -/
def RouteRow096 : Array (Route 1) := singleRoutes% "3684:0;3699:0;3698:0;3700:0;3701:0;3703:0;3702\
    :0;3704:0;3706:0;3705:0;3707:0;3708:0;3709:0;3711:0;3710:0;3712:0;3714:0;3713:0;3715:0;3716:0"

/-- The route validity condition for a column of row 096. -/
abbrev RouteRow096Check (j : Fin 20) : Prop :=
  let route := (RouteRow096[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (96, 96 + j.val) = true

theorem RouteRow096OK : ∀ j : Fin 20, RouteRow096Check j :=
  Scan000325.checkRow (w := 20) RouteRow096 (fun j route =>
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
def RouteRow097 : Array (Route 1) := singleRoutes% "3719:;3720:;3721:;3722:;3723:;3724:;3725:;3726\
    :;3727:;3728:;3729:;3730:;3731:;3732:;3733:;3734:;3735:;3736:;3737:"

/-- The route validity condition for a column of row 097. -/
abbrev RouteRow097Check (j : Fin 19) : Prop :=
  let route := (RouteRow097[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (97, 97 + j.val) = true

theorem RouteRow097OK : ∀ j : Fin 19, RouteRow097Check j :=
  Scan000325.checkRow (w := 19) RouteRow097 (fun j route =>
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
def RouteRow098 : Array (Route 1) := singleRoutes% "3719:0;3721:0;3722:0;3724:0;3723:0;3725:0;3727\
    :0;3726:0;3728:0;3729:0;3730:0;3732:0;3731:0;3733:0;3735:0;3734:0;3736:0;3737:0"

/-- The route validity condition for a column of row 098. -/
abbrev RouteRow098Check (j : Fin 18) : Prop :=
  let route := (RouteRow098[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (98, 98 + j.val) = true

theorem RouteRow098OK : ∀ j : Fin 18, RouteRow098Check j :=
  Scan000325.checkRow (w := 18) RouteRow098 (fun j route =>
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
def RouteRow099 : Array (Route 1) := singleRoutes% "3738:;3739:;3740:;3740:0;3741:;3742:;3742:0;37\
    43:;3744:;3745:;3746:;3746:0;3747:;3748:;3748:0;3749:;3750:"

/-- The route validity condition for a column of row 099. -/
abbrev RouteRow099Check (j : Fin 17) : Prop :=
  let route := (RouteRow099[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (99, 99 + j.val) = true

theorem RouteRow099OK : ∀ j : Fin 17, RouteRow099Check j :=
  Scan000325.checkRow (w := 17) RouteRow099 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 100. -/
def RouteRow100 : Array (Route 1) := singleRoutes% "3751:;3752:;3752:0;3753:;3754:;3754:0;3755:;37\
    56:;3757:;3758:;3758:0;3759:;3760:;3760:0;3761:;3762:"

/-- The route validity condition for a column of row 100. -/
abbrev RouteRow100Check (j : Fin 16) : Prop :=
  let route := (RouteRow100[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (100, 100 + j.val) = true

theorem RouteRow100OK : ∀ j : Fin 16, RouteRow100Check j :=
  Scan000325.checkRow (w := 16) RouteRow100 (fun j route =>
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
def RouteRow101 : Array (Route 1) := singleRoutes% "3763:;3764:;3765:;3766:;3767:;3768:;3769:;3770\
    :;3771:;3772:;3773:;3774:;3775:;3776:;3777:"

/-- The route validity condition for a column of row 101. -/
abbrev RouteRow101Check (j : Fin 15) : Prop :=
  let route := (RouteRow101[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (101, 101 + j.val) = true

theorem RouteRow101OK : ∀ j : Fin 15, RouteRow101Check j :=
  Scan000325.checkRow (w := 15) RouteRow101 (fun j route =>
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
def RouteRow102 : Array (Route 1) := singleRoutes% "3763:0;3765:0;3767:0;3766:0;3768:0;3769:0;3770\
    :0;3772:0;3771:0;3773:0;3775:0;3774:0;3776:0;3777:0"

/-- The route validity condition for a column of row 102. -/
abbrev RouteRow102Check (j : Fin 14) : Prop :=
  let route := (RouteRow102[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (102, 102 + j.val) = true

theorem RouteRow102OK : ∀ j : Fin 14, RouteRow102Check j :=
  Scan000325.checkRow (w := 14) RouteRow102 (fun j route =>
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
def RouteRow103 : Array (Route 1) := singleRoutes% "3778:;3779:;3779:0;3780:;3781:;3782:;3783:;378\
    3:0;3784:;3785:;3785:0;3786:;3787:"

/-- The route validity condition for a column of row 103. -/
abbrev RouteRow103Check (j : Fin 13) : Prop :=
  let route := (RouteRow103[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (103, 103 + j.val) = true

theorem RouteRow103OK : ∀ j : Fin 13, RouteRow103Check j :=
  Scan000325.checkRow (w := 13) RouteRow103 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 104. -/
def RouteRow104 : Array (Route 1) := singleRoutes% "3788:;3789:;3790:;3791:;3792:;3793:;3794:;3795\
    :;3796:;3797:;3798:;3799:"

/-- The route validity condition for a column of row 104. -/
abbrev RouteRow104Check (j : Fin 12) : Prop :=
  let route := (RouteRow104[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (104, 104 + j.val) = true

theorem RouteRow104OK : ∀ j : Fin 12, RouteRow104Check j :=
  Scan000325.checkRow (w := 12) RouteRow104 (fun j route =>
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
def RouteRow105 : Array (Route 1) := singleRoutes% "3788:0;3790:0;3791:0;3792:0;3794:0;3793:0;3795\
    :0;3797:0;3796:0;3798:0;3799:0"

/-- The route validity condition for a column of row 105. -/
abbrev RouteRow105Check (j : Fin 11) : Prop :=
  let route := (RouteRow105[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (105, 105 + j.val) = true

theorem RouteRow105OK : ∀ j : Fin 11, RouteRow105Check j :=
  Scan000325.checkRow (w := 11) RouteRow105 (fun j route =>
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
def RouteRow106 : Array (Route 1) := singleRoutes% "3800:;3801:;3802:;3803:;3803:0;3804:;3805:;380\
    5:0;3806:;3807:"

/-- The route validity condition for a column of row 106. -/
abbrev RouteRow106Check (j : Fin 10) : Prop :=
  let route := (RouteRow106[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (106, 106 + j.val) = true

theorem RouteRow106OK : ∀ j : Fin 10, RouteRow106Check j :=
  Scan000325.checkRow (w := 10) RouteRow106 (fun j route =>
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
def RouteRow107 : Array (Route 1) := singleRoutes% "3808:;3809:;3810:;3810:0;3811:;3812:;3812:0;38\
    13:;3814:"

/-- The route validity condition for a column of row 107. -/
abbrev RouteRow107Check (j : Fin 9) : Prop :=
  let route := (RouteRow107[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (107, 107 + j.val) = true

theorem RouteRow107OK : ∀ j : Fin 9, RouteRow107Check j :=
  Scan000325.checkRow (w := 9) RouteRow107 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 108. -/
def RouteRow108 : Array (Route 1) := singleRoutes% "3815:;3816:;3816:0;3817:;3818:;3818:0;3819:;38\
    20:"

/-- The route validity condition for a column of row 108. -/
abbrev RouteRow108Check (j : Fin 8) : Prop :=
  let route := (RouteRow108[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (108, 108 + j.val) = true

theorem RouteRow108OK : ∀ j : Fin 8, RouteRow108Check j :=
  Scan000325.checkRow (w := 8) RouteRow108 (fun j route =>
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
def RouteRow109 : Array (Route 1) := singleRoutes% "3821:;3822:;3823:;3824:;3825:;3826:;3827:"

/-- The route validity condition for a column of row 109. -/
abbrev RouteRow109Check (j : Fin 7) : Prop :=
  let route := (RouteRow109[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (109, 109 + j.val) = true

theorem RouteRow109OK : ∀ j : Fin 7, RouteRow109Check j :=
  Scan000325.checkRow (w := 7) RouteRow109 (fun j route =>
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
def RouteRow110 : Array (Route 1) := singleRoutes% "3821:0;3823:0;3825:0;3824:0;3826:0;3827:0"

/-- The route validity condition for a column of row 110. -/
abbrev RouteRow110Check (j : Fin 6) : Prop :=
  let route := (RouteRow110[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (110, 110 + j.val) = true

theorem RouteRow110OK : ∀ j : Fin 6, RouteRow110Check j :=
  Scan000325.checkRow (w := 6) RouteRow110 (fun j route =>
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
def RouteRow111 : Array (Route 1) := singleRoutes% "3828:;3829:;3829:0;3830:;3831:"

/-- The route validity condition for a column of row 111. -/
abbrev RouteRow111Check (j : Fin 5) : Prop :=
  let route := (RouteRow111[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (111, 111 + j.val) = true

theorem RouteRow111OK : ∀ j : Fin 5, RouteRow111Check j :=
  Scan000325.checkRow (w := 5) RouteRow111 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315


open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction

/-- The flag-action routes for row index 112. -/
def RouteRow112 : Array (Route 1) := singleRoutes% "3832:;3833:;3834:;3835:"

/-- The route validity condition for a column of row 112. -/
abbrev RouteRow112Check (j : Fin 4) : Prop :=
  let route := (RouteRow112[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (112, 112 + j.val) = true

theorem RouteRow112OK : ∀ j : Fin 4, RouteRow112Check j :=
  Scan000325.checkRow (w := 4) RouteRow112 (fun j route =>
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
def RouteRow113 : Array (Route 1) := singleRoutes% "3832:0;3834:0;3835:0"

/-- The route validity condition for a column of row 113. -/
abbrev RouteRow113Check (j : Fin 3) : Prop :=
  let route := (RouteRow113[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (113, 113 + j.val) = true

theorem RouteRow113OK : ∀ j : Fin 3, RouteRow113Check j :=
  Scan000325.checkRow (w := 3) RouteRow113 (fun j route =>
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
def RouteRow114 : Array (Route 1) := singleRoutes% "3836:;3837:"

/-- The route validity condition for a column of row 114. -/
abbrev RouteRow114Check (j : Fin 2) : Prop :=
  let route := (RouteRow114[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (114, 114 + j.val) = true

theorem RouteRow114OK : ∀ j : Fin 2, RouteRow114Check j :=
  Scan000325.checkRow (w := 2) RouteRow114 (fun j route =>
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
def RouteRow115 : Array (Route 1) := singleRoutes% "3838:"

/-- The route validity condition for a column of row 115. -/
abbrev RouteRow115Check (j : Fin 1) : Prop :=
  let route := (RouteRow115[j.val]?).getD default
  packedRouteOK 116 7 32 packedImages representativePages fallbackCoordinates route
    (115, 115 + j.val) = true

theorem RouteRow115OK : ∀ j : Fin 1, RouteRow115Check j :=
  Scan000325.checkRow (w := 1) RouteRow115 (fun j route =>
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

end EN.Certificate.ReplayFlagActions.Block315
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block315 -/
section
/- EN.Certificate.ReplayFlagActions.Block315.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block315



open EN.Certificate.ReplayGluingRows.Block315 VerifiedFlagAction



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

end EN.Certificate.ReplayFlagActions.Block315
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block315 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block315



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block315.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block315.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block315.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block315.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block315.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block315.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block315.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block315.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block315.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block315
end
end
end
