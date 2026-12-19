/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock254.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block232.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block099Matrix

/-! Check gluing witnesses and assemble the verified table for block 254. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block254.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block254.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block254.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254



open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (#[Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block254
end
end

/- EN.Certificate.ReplayFlagActions.Block254.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[2, 3, 1, 0], #[3, 2, 0, 1]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[6, 7, 4, 5, 19, 20, 17, 18, 33, 34, 35, 31, 32, 2, 3, 0, 1, 15,
    16, 13, 14, 28, 29, 30, 26, 27, 11, 12, 8, 10, 9, 24, 25, 21, 23, 22, 39, 40, 41, 36, 38, 37
    ]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 42, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2

/-- The stored relabeling for action 1 on the root vertices. -/
def action1Witness : ReplayPermutation :=
  ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩

/-- The permutation of root vertices induced by action 1. -/
def action1Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action1Witness (by decide +kernel)

/-- The flag-position images stored for generating action 1. -/
def action1Images : Array ℕ := #[13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 27, 28, 30, 29, 31, 32, 33, 35, 34, 36, 37, 38, 39, 41, 40
    ]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((42 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 42, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block254
end

/- EN.Certificate.ReplayFlagActions.Block254.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254



open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction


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
    40), (0, 41), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1,
    10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1,
    20), (1, 21), (1, 22)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1,
    31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (1, 39), (1, 40), (1,
    41), (8, 8), (8, 9), (8, 11), (8, 12), (8, 13), (8, 14), (8, 15), (8, 16), (8, 21), (8, 22),
    (8, 24), (8, 25), (8, 26)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(8, 27), (8, 28), (8, 29), (8, 30), (8, 36), (8, 37), (8, 39), (8, 40), (8,
    41), (9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9,
    18), (9, 19), (9, 20), (9, 21), (9, 22), (9, 23), (9, 24), (9, 25), (9, 26), (9, 27), (9,
    28), (9, 29), (9, 30), (9, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(9, 32), (9, 33), (9, 34), (9, 35), (9, 36), (9, 37), (9, 38), (9, 39), (9,
    40), (9, 41), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 21), (11,
    22), (11, 24), (11, 25), (11, 26), (11, 27), (11, 28), (11, 29), (11, 30), (11, 36), (11,
    37), (11, 39), (11, 40), (11, 41), (12, 12), (12, 13)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(12, 14), (12, 15), (12, 16), (12, 21), (12, 22), (12, 24), (12, 25), (12,
    26), (12, 27), (12, 28), (12, 29), (12, 30), (12, 36), (12, 37), (12, 39), (12, 40), (12,
    41), (26, 28), (26, 29), (27, 28), (27, 29), (36, 36), (36, 37), (36, 39), (36, 40), (37,
    37), (37, 38), (37, 39), (37, 40)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "425204584879919128474421563421465425412490911224584217234696473098284\
    7234502")
    ,
    (certificateNumeral% "459666253279386026944293782704413220231002836366335793360995032322383\
    0786957")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 42),
    packedImage 6 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block254
end
end
end

/- EN.Certificate.ReplayFlagActions.Block254.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:;12:;13:;\
    14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37\
    :;38:;39:;40:;41:"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 42) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 42, RouteRow000Check j :=
  Scan000325.checkRow (w := 42) RouteRow000 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 42) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 42 := @Nat.sub_lt_sub_right j.val 42 0 h j.isLt
  let k : Fin 42 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "42:;43:;44:;45:;46:;47:;48:;49:;50:;51:;52:;53\
    :;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:;76:;\
    77:;78:;79:;80:;81:;82:"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 41) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 41, RouteRow001Check j :=
  Scan000325.checkRow (w := 41) RouteRow001 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 42) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 41 := @Nat.sub_lt_sub_right j.val 42 1 h j.isLt
  let k : Fin 41 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 2) := doubleRoutes% "0:10;1:10;15:10;16:10;13:10;14:10;28:10;29:10;\
    30:10;26:10;27:10;6:10;7:10;4:10;5:10;19:10;20:10;17:10;18:10;33:10;34:10;35:10;31:10;32:10;11\
    :10;12:10;8:10;9:10;10:10;24:10;25:10;21:10;22:10;23:10;39:10;40:10;41:10;36:10;37:10;38:10"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 40) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 40, RouteRow002Check j :=
  Scan000325.checkRow (w := 40) RouteRow002 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 42) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 40 := @Nat.sub_lt_sub_right j.val 42 2 h j.isLt
  let k : Fin 40 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "42:10;56:10;57:10;54:10;55:10;69:10;70:10;71:1\
    0;67:10;68:10;47:10;48:10;45:10;46:10;60:10;61:10;58:10;59:10;74:10;75:10;76:10;72:10;73:10;52\
    :10;53:10;49:10;50:10;51:10;65:10;66:10;62:10;63:10;64:10;80:10;81:10;82:10;77:10;78:10;79:10"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 39) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 39, RouteRow003Check j :=
  Scan000325.checkRow (w := 39) RouteRow003 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 42) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 39 := @Nat.sub_lt_sub_right j.val 42 3 h j.isLt
  let k : Fin 39 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "0:100;1:100;2:100;3:100;8:100;10:100;9:100\
    \x3b11:100;12:100;17:100;18:100;19:100;20:100;13:100;14:100;15:100;16:100;21:100;23:100;22\
    :100;24:100;25:100;31:100;32:100;33:100;34:100;35:100;26:100;27:100;28:100;29:100;30:100;3\
    6:100;38:100;37:100;39:100;40:100;41:100"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 38) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 38, RouteRow004Check j :=
  Scan000325.checkRow (w := 38) RouteRow004 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 42) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 38 := @Nat.sub_lt_sub_right j.val 42 4 h j.isLt
  let k : Fin 38 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "42:100;43:100;44:100;49:100;51:100;50:100;52:1\
    00;53:100;58:100;59:100;60:100;61:100;54:100;55:100;56:100;57:100;62:100;64:100;63:100;65:100;\
    66:100;72:100;73:100;74:100;75:100;76:100;67:100;68:100;69:100;70:100;71:100;77:100;79:100;78:\
    100;80:100;81:100;82:100"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 37) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 37, RouteRow005Check j :=
  Scan000325.checkRow (w := 37) RouteRow005 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 42) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 37 := @Nat.sub_lt_sub_right j.val 42 5 h j.isLt
  let k : Fin 37 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "0:000;1:000;28:000;30:000;29:000;26:000;27\
    :000;19:000;20:000;17:000;18:000;6:000;7:000;4:000;5:000;33:000;35:000;34:000;31:000;32:00\
    0;24:000;25:000;21:000;22:000;23:000;11:000;12:000;8:000;9:000;10:000;39:000;41:000;40:000\
    \x3b36:000;37:000;38:000"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 36) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 36, RouteRow006Check j :=
  Scan000325.checkRow (w := 36) RouteRow006 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 42) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 36 := @Nat.sub_lt_sub_right j.val 42 6 h j.isLt
  let k : Fin 36 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "42:000;69:000;71:000;70:000;67:000;68:000;60:0\
    00;61:000;58:000;59:000;47:000;48:000;45:000;46:000;74:000;76:000;75:000;72:000;73:000;65:000;\
    66:000;62:000;63:000;64:000;52:000;53:000;49:000;50:000;51:000;80:000;82:000;81:000;77:000;78:\
    000;79:000"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 35) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 35, RouteRow007Check j :=
  Scan000325.checkRow (w := 35) RouteRow007 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 42) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 35 := @Nat.sub_lt_sub_right j.val 42 7 h j.isLt
  let k : Fin 35 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "83:;84:;84:100;85:;86:;87:;88:;89:;90:;87:100;\
    88:100;89:100;90:100;91:;92:;92:100;93:;94:;95:;96:;97:;98:;99:;95:100;96:100;97:100;98:100;99\
    :100;100:;101:;101:100;102:;103:;104:"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 34) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 34, RouteRow008Check j :=
  Scan000325.checkRow (w := 34) RouteRow008 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 42) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 34 := @Nat.sub_lt_sub_right j.val 42 8 h j.isLt
  let k : Fin 34 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "105:;106:;107:;108:;109:;110:;111:;112:;113:;1\
    14:;115:;116:;117:;118:;119:;120:;121:;122:;123:;124:;125:;126:;127:;128:;129:;130:;131:;132:;\
    133:;134:;135:;136:;137:"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 33) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 33, RouteRow009Check j :=
  Scan000325.checkRow (w := 33) RouteRow009 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 42) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 33 := @Nat.sub_lt_sub_right j.val 42 9 h j.isLt
  let k : Fin 33 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "105:100;107:100;108:100;113:100;114:100;115:10\
    0;116:100;109:100;110:100;111:100;112:100;117:100;119:100;118:100;120:100;121:100;127:100;128:\
    100;129:100;130:100;131:100;122:100;123:100;124:100;125:100;126:100;132:100;134:100;133:100;13\
    5:100;136:100;137:100"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 32) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 32, RouteRow010Check j :=
  Scan000325.checkRow (w := 32) RouteRow010 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 42) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 32 := @Nat.sub_lt_sub_right j.val 42 10 h j.isLt
  let k : Fin 32 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "138:;139:;140:;141:;142:;143:;140:100;141:100;\
    142:100;143:100;144:;145:;145:100;146:;147:;148:;149:;150:;151:;152:;148:100;149:100;150:100;1\
    51:100;152:100;153:;154:;154:100;155:;156:;157:"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 31) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 31, RouteRow011Check j :=
  Scan000325.checkRow (w := 31) RouteRow011 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 42) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 31 := @Nat.sub_lt_sub_right j.val 42 11 h j.isLt
  let k : Fin 31 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "158:;159:;160:;161:;162:;159:100;160:100;161:1\
    00;162:100;163:;164:;164:100;165:;166:;167:;168:;169:;170:;171:;167:100;168:100;169:100;170:10\
    0;171:100;172:;173:;173:100;174:;175:;176:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 30) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 30, RouteRow012Check j :=
  Scan000325.checkRow (w := 30) RouteRow012 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 42) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 30 := @Nat.sub_lt_sub_right j.val 42 12 h j.isLt
  let k : Fin 30 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "0:1;1:1;2:1;3:1;4:1;5:1;6:1;7:1;8:1;9:1;10:1;1\
    1:1;12:1;26:1;27:1;28:1;30:1;29:1;31:1;32:1;33:1;35:1;34:1;36:1;37:1;38:1;39:1;41:1;40:1"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 29) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 29, RouteRow013Check j :=
  Scan000325.checkRow (w := 29) RouteRow013 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 42) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 29 := @Nat.sub_lt_sub_right j.val 42 13 h j.isLt
  let k : Fin 29 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "42:1;43:1;44:1;45:1;46:1;47:1;48:1;49:1;50:1;5\
    1:1;52:1;53:1;67:1;68:1;69:1;71:1;70:1;72:1;73:1;74:1;76:1;75:1;77:1;78:1;79:1;80:1;82:1;81:1"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 28) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 28, RouteRow014Check j :=
  Scan000325.checkRow (w := 28) RouteRow014 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 42) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 28 := @Nat.sub_lt_sub_right j.val 42 14 h j.isLt
  let k : Fin 28 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "0:0;1:0;15:0;16:0;13:0;14:0;28:0;29:0;30:0;26:\
    0;27:0;11:0;12:0;8:0;10:0;9:0;24:0;25:0;21:0;23:0;22:0;39:0;40:0;41:0;36:0;38:0;37:0"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 27) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 27, RouteRow015Check j :=
  Scan000325.checkRow (w := 27) RouteRow015 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 42) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 27 := @Nat.sub_lt_sub_right j.val 42 15 h j.isLt
  let k : Fin 27 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "42:0;56:0;57:0;54:0;55:0;69:0;70:0;71:0;67:0;6\
    8:0;52:0;53:0;49:0;51:0;50:0;65:0;66:0;62:0;64:0;63:0;80:0;81:0;82:0;77:0;79:0;78:0"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 26) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 26, RouteRow016Check j :=
  Scan000325.checkRow (w := 26) RouteRow016 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 42) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 26 := @Nat.sub_lt_sub_right j.val 42 16 h j.isLt
  let k : Fin 26 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "0:00;1:00;2:00;3:00;8:00;10:00;9:00;11:00;12:0\
    0;31:00;32:00;33:00;35:00;34:00;26:00;27:00;28:00;30:00;29:00;36:00;38:00;37:00;39:00;41:00;40\
    :00"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 25) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 25, RouteRow017Check j :=
  Scan000325.checkRow (w := 25) RouteRow017 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 42) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 25 := @Nat.sub_lt_sub_right j.val 42 17 h j.isLt
  let k : Fin 25 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "42:00;43:00;44:00;49:00;51:00;50:00;52:00;53:0\
    0;72:00;73:00;74:00;76:00;75:00;67:00;68:00;69:00;71:00;70:00;77:00;79:00;78:00;80:00;82:00;81\
    :00"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 24) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 24, RouteRow018Check j :=
  Scan000325.checkRow (w := 24) RouteRow018 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 42) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 24 := @Nat.sub_lt_sub_right j.val 42 18 h j.isLt
  let k : Fin 24 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "0:01;1:01;28:01;30:01;29:01;26:01;27:01;24:01;\
    25:01;21:01;23:01;22:01;11:01;12:01;8:01;10:01;9:01;39:01;41:01;40:01;36:01;38:01;37:01"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 23) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 23, RouteRow019Check j :=
  Scan000325.checkRow (w := 23) RouteRow019 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 42) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 23 := @Nat.sub_lt_sub_right j.val 42 19 h j.isLt
  let k : Fin 23 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "42:01;69:01;71:01;70:01;67:01;68:01;65:01;66:0\
    1;62:01;64:01;63:01;52:01;53:01;49:01;51:01;50:01;80:01;82:01;81:01;77:01;79:01;78:01"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 22) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 22, RouteRow020Check j :=
  Scan000325.checkRow (w := 22) RouteRow020 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 42) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 22 := @Nat.sub_lt_sub_right j.val 42 20 h j.isLt
  let k : Fin 22 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "83:1;84:1;84:00;85:1;86:1;95:1;96:1;97:1;99:1;\
    98:1;95:00;96:00;97:00;99:00;98:00;100:1;101:1;101:00;102:1;104:1;103:1"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 21) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 21, RouteRow021Check j :=
  Scan000325.checkRow (w := 21) RouteRow021 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 42) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 21 := @Nat.sub_lt_sub_right j.val 42 21 h j.isLt
  let k : Fin 21 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "105:1;106:1;107:1;108:1;122:1;123:1;124:1;126:\
    1;125:1;127:1;128:1;129:1;131:1;130:1;132:1;133:1;134:1;135:1;137:1;136:1"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 20) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 20, RouteRow022Check j :=
  Scan000325.checkRow (w := 20) RouteRow022 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 42) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 20 := @Nat.sub_lt_sub_right j.val 42 22 h j.isLt
  let k : Fin 20 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "105:00;107:00;108:00;127:00;128:00;129:00;131:\
    00;130:00;122:00;123:00;124:00;126:00;125:00;132:00;134:00;133:00;135:00;137:00;136:00"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 19) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 19, RouteRow023Check j :=
  Scan000325.checkRow (w := 19) RouteRow023 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 42) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 19 := @Nat.sub_lt_sub_right j.val 42 23 h j.isLt
  let k : Fin 19 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "138:1;139:1;148:1;149:1;150:1;152:1;151:1;148:\
    00;149:00;150:00;152:00;151:00;153:1;154:1;154:00;155:1;157:1;156:1"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 18) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 18, RouteRow024Check j :=
  Scan000325.checkRow (w := 18) RouteRow024 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 42) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 18 := @Nat.sub_lt_sub_right j.val 42 24 h j.isLt
  let k : Fin 18 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "158:1;167:1;168:1;169:1;171:1;170:1;167:00;168\
    :00;169:00;171:00;170:00;172:1;173:1;173:00;174:1;176:1;175:1"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 17) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 17, RouteRow025Check j :=
  Scan000325.checkRow (w := 17) RouteRow025 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 42) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 17 := @Nat.sub_lt_sub_right j.val 42 25 h j.isLt
  let k : Fin 17 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "138:0;139:0;177:;178:;178:1;146:0;147:0;144:0;\
    145:10;145:0;155:0;156:0;157:0;153:0;154:10;154:0"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 16) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 16, RouteRow026Check j :=
  Scan000325.checkRow (w := 16) RouteRow026 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 42) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 16 := @Nat.sub_lt_sub_right j.val 42 26 h j.isLt
  let k : Fin 16 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "158:0;179:;180:;180:1;165:0;166:0;163:0;16\
    4:10;164:0;174:0;175:0;176:0;172:0;173:10;173:0"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 15) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 15, RouteRow027Check j :=
  Scan000325.checkRow (w := 15) RouteRow027 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 42) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 15 := @Nat.sub_lt_sub_right j.val 42 27 h j.isLt
  let k : Fin 15 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "83:0;84:10;84:0;93:0;94:0;91:0;92:10;92:0;102:\
    0;103:0;104:0;100:0;101:10;101:0"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 14) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 14, RouteRow028Check j :=
  Scan000325.checkRow (w := 14) RouteRow028 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 42) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 14 := @Nat.sub_lt_sub_right j.val 42 28 h j.isLt
  let k : Fin 14 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "105:10;106:10;120:10;121:10;117:10;118:10;119:\
    10;135:10;136:10;137:10;132:10;133:10;134:10"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 13) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 13, RouteRow029Check j :=
  Scan000325.checkRow (w := 13) RouteRow029 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 42) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 13 := @Nat.sub_lt_sub_right j.val 42 29 h j.isLt
  let k : Fin 13 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "105:0;120:0;121:0;117:0;119:0;118:0;135:0;136:\
    0;137:0;132:0;134:0;133:0"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 12) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 12, RouteRow030Check j :=
  Scan000325.checkRow (w := 12) RouteRow030 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 42) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 12 := @Nat.sub_lt_sub_right j.val 42 30 h j.isLt
  let k : Fin 12 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "138:01;139:01;177:00;178:100;178:00;155:01;157\
    :01;156:01;153:01;154:000;154:01"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 11) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 11, RouteRow031Check j :=
  Scan000325.checkRow (w := 11) RouteRow031 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 42) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 11 := @Nat.sub_lt_sub_right j.val 42 31 h j.isLt
  let k : Fin 11 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "158:01;179:00;180:100;180:00;174:01;176:01;175\
    :01;172:01;173:000;173:01"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 10) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 10, RouteRow032Check j :=
  Scan000325.checkRow (w := 10) RouteRow032 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 42) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 10 := @Nat.sub_lt_sub_right j.val 42 32 h j.isLt
  let k : Fin 10 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "83:01;84:000;84:01;102:01;104:01;103:01;10\
    0:01;101:000;101:01"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 9) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 9, RouteRow033Check j :=
  Scan000325.checkRow (w := 9) RouteRow033 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 42) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 9 := @Nat.sub_lt_sub_right j.val 42 33 h j.isLt
  let k : Fin 9 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "105:000;106:000;135:000;137:000;136:000;132:00\
    0;133:000;134:000"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 8) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 8, RouteRow034Check j :=
  Scan000325.checkRow (w := 8) RouteRow034 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 42) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 8 := @Nat.sub_lt_sub_right j.val 42 34 h j.isLt
  let k : Fin 8 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "105:01;135:01;137:01;136:01;132:01;134:01;133:\
    01"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 7) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 7, RouteRow035Check j :=
  Scan000325.checkRow (w := 7) RouteRow035 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 42) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 7 := @Nat.sub_lt_sub_right j.val 42 35 h j.isLt
  let k : Fin 7 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "181:;182:;182:00;183:;184:;184:1"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 6) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 6, RouteRow036Check j :=
  Scan000325.checkRow (w := 6) RouteRow036 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 42) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 6 := @Nat.sub_lt_sub_right j.val 42 36 h j.isLt
  let k : Fin 6 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "185:;186:;187:;188:;188:1"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 5) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 5, RouteRow037Check j :=
  Scan000325.checkRow (w := 5) RouteRow037 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 42) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 5 := @Nat.sub_lt_sub_right j.val 42 37 h j.isLt
  let k : Fin 5 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "185:00;187:00;188:100;188:00"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 4) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 4, RouteRow038Check j :=
  Scan000325.checkRow (w := 4) RouteRow038 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 42) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 4 := @Nat.sub_lt_sub_right j.val 42 38 h j.isLt
  let k : Fin 4 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "181:0;182:10;182:0"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 3) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 3, RouteRow039Check j :=
  Scan000325.checkRow (w := 3) RouteRow039 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 42) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 3 := @Nat.sub_lt_sub_right j.val 42 39 h j.isLt
  let k : Fin 3 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254


open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "185:10;186:10"

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 2) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 2, RouteRow040Check j :=
  Scan000325.checkRow (w := 2) RouteRow040 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (40, 40 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow040Valid (j : Fin 42) (h : 40 ≤ j.val) :
    let route := (RouteRow040[j.val - 40]?).getD default
    gluing (present := flagsPresent) (blockIndex 40, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 40 < 2 := @Nat.sub_lt_sub_right j.val 42 40 h j.isLt
  let k : Fin 2 := ⟨j.val - 40, hj⟩
  have he : 40 + (j.val - 40) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow040OK k
  unfold RouteRow040Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 40, j) hk

/-- The flag-action routes for row index 041. -/
def RouteRow041 : Array (Route 2) := doubleRoutes% "185:0"

/-- The route validity condition for a column of row 041. -/
abbrev RouteRow041Check (j : Fin 1) : Prop :=
  let route := (RouteRow041[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j.val) = true

theorem RouteRow041OK : ∀ j : Fin 1, RouteRow041Check j :=
  Scan000325.checkRow (w := 1) RouteRow041 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (41, 41 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow041Valid (j : Fin 42) (h : 41 ≤ j.val) :
    let route := (RouteRow041[j.val - 41]?).getD default
    gluing (present := flagsPresent) (blockIndex 41, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 41 < 1 := @Nat.sub_lt_sub_right j.val 42 41 h j.isLt
  let k : Fin 1 := ⟨j.val - 41, hj⟩
  have he : 41 + (j.val - 41) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow041OK k
  unfold RouteRow041Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 41, j) hk

end EN.Certificate.ReplayFlagActions.Block254
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block254 -/
section
/- EN.Certificate.ReplayFlagActions.Block254.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block254



open EN.Certificate.ReplayGluingRows.Block254 VerifiedFlagAction



/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 2)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow014, RouteRow015, RouteRow016,
    RouteRow017, RouteRow018, RouteRow019, RouteRow020, RouteRow021, RouteRow022, RouteRow023,
    RouteRow024, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow034, RouteRow035, RouteRow036, RouteRow037,
    RouteRow038, RouteRow039, RouteRow040, RouteRow041]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 42) : Route 2 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 42) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 42) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))))
    (j : Fin 42) (h : (indexFromSlice (0 : Fin ((42 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) j := by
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
theorem rowsPart1 (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))))
    (j : Fin 42) (h : (indexFromSlice (1 : Fin ((42 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) j := by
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
theorem rowsPart2 (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))))
    (j : Fin 42) (h : (indexFromSlice (2 : Fin ((42 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) j := by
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

theorem routesOK : ∀ i j : Fin 42, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 42) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 42) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block254
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block254 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block254



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block254.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block254.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block254.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block254.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block254.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block254.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block254.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block254.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block254.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block254
end
end
end
