/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock274.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block232.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block274Matrix

/-! Check gluing witnesses and assemble the verified table for block 274. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block274.Routes000 -/
section
/- EN.Certificate.ReplayFlagActions.Block274.RouteCoordinates -/
section
/- EN.Certificate.ReplayFlagActions.Block274.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274



open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) :=
  (#[Representatives0000.representativesPart, Representatives0032.representativesPart,
    Representatives0064.representativesPart, Representatives0096.representativesPart,
    Representatives0128.representativesPart, Representatives0160.representativesPart,
    Representatives0192.representativesPart]).flatten

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block274
end
end

/- EN.Certificate.ReplayFlagActions.Block274.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[2, 1, 3, 0], #[3, 1, 0, 2]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[8, 5, 9, 7, 6, 19, 16, 18, 17, 20, 30, 27, 31, 29, 28, 32, 4,
    0, 3, 1, 2, 14, 10, 15, 13, 11, 12, 25, 21, 24, 22, 26, 23, 37, 33, 38, 36, 34, 39, 35]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 40, action0Check i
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
def action1Images : Array ℕ := #[1, 0, 2, 3, 4, 17, 16, 18, 19, 20, 22, 21, 23, 24, 25, 26, 6,
    5, 7, 8, 9, 11, 10, 12, 13, 14, 15, 28, 27, 29, 30, 32, 31, 34, 33, 35, 36, 37, 39, 38]

/-- The condition identifying the stored images with action 1 at each flag position. -/
abbrev action1Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action1Perm block.flags[i.val]
    block.flags[(replayFinImage action1Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action1Images i)) = true

theorem action1Part0 (i : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16)))) :
    action1Check (indexFromSlice (0 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16))),
      action1Check (indexFromSlice (0 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part1 (i : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16)))) :
    action1Check (indexFromSlice (1 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16))),
      action1Check (indexFromSlice (1 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action1Part2 (i : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16)))) :
    action1Check (indexFromSlice (2 : Fin ((40 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16))),
      action1Check (indexFromSlice (2 : Fin ((40 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 1. -/
def action1 : VerifiedFlagAction block root flagsPresent where
  perm := action1Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action1Images
  valid := by
    change ∀ i : Fin 40, action1Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action1Part0
    · exact action1Part1
    · exact action1Part2

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 2 → VerifiedFlagAction block root flagsPresent := ![action0, action1]

end EN.Certificate.ReplayFlagActions.Block274
end

/- EN.Certificate.ReplayFlagActions.Block274.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274



open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction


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
  coordinates := #[(0, 32), (0, 33), (0, 34), (0, 35), (0, 36), (0, 37), (0, 38), (0, 39), (2,
    2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2,
    13), (2, 14), (2, 15), (2, 27), (2, 29), (2, 30), (2, 31), (2, 33), (2, 35), (2, 36), (2,
    37), (2, 38), (3, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := Representatives0064.representativesPart
  coordinates := #[(3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12),
    (3, 13), (3, 14), (3, 15), (3, 27), (3, 29), (3, 30), (3, 31), (3, 33), (3, 35), (3, 36),
    (3, 37), (3, 38), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12),
    (4, 13), (4, 14)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := Representatives0096.representativesPart
  coordinates := #[(4, 15), (4, 27), (4, 29), (4, 30), (4, 31), (4, 33), (4, 35), (4, 36), (4,
    37), (4, 38), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (10, 10), (10, 11), (10, 12), (10,
    13), (10, 16), (10, 17), (10, 18), (10, 20), (10, 21), (10, 22), (10, 23), (10, 24), (10,
    25), (10, 26), (10, 33), (10, 34), (10, 35)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := Representatives0128.representativesPart
  coordinates := #[(10, 36), (10, 39), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15), (11,
    16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24), (11,
    25), (11, 26), (11, 27), (11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11,
    34), (11, 35), (11, 36), (11, 37), (11, 38), (11, 39), (12, 12)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := Representatives0160.representativesPart
  coordinates := #[(12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12,
    20), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12, 28), (12,
    29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (12,
    38), (12, 39), (13, 13), (13, 14), (13, 15), (13, 16), (13, 17)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := Representatives0192.representativesPart
  coordinates := #[(13, 18), (13, 20), (13, 21), (13, 22), (13, 23), (13, 24), (13, 25), (13,
    26), (13, 33), (13, 34), (13, 35), (13, 36), (13, 39), (21, 22), (29, 30), (33, 33), (33,
    34), (33, 35), (33, 36), (33, 39), (35, 35), (35, 36), (35, 37), (35, 38), (36, 36), (36,
    37), (36, 38)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192]

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "983300509452799378163771876692128606290429818022233932165841629518532\
    936")
    ,
    (certificateNumeral% "106614168063661844877014658798073760923611078994747621465608379074007\
    0401")]

theorem packedImages_eq : ∀ (g : Fin 2) (i : Fin 40),
    packedImage 6 (packedImages g) i.val = (imageTable g)[i.val]! := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block274
end
end
end

/- EN.Certificate.ReplayFlagActions.Block274.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:;12:;13:;\
    14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;31:;32:;33:;34:;35:;36:;37\
    :;38:;39:"

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 40) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 40, RouteRow000Check j :=
  Scan000325.checkRow (w := 40) RouteRow000 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (0, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow000Valid (j : Fin 40) (h : 0 ≤ j.val) :
    let route := (RouteRow000[j.val - 0]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 0 < 40 := @Nat.sub_lt_sub_right j.val 40 0 h j.isLt
  let k : Fin 40 := ⟨j.val - 0, hj⟩
  have he : 0 + (j.val - 0) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow000OK k
  unfold RouteRow000Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "0:1;2:1;3:1;4:1;17:1;16:1;18:1;19:1;20:1;2\
    2:1;21:1;23:1;24:1;25:1;26:1;6:1;5:1;7:1;8:1;9:1;11:1;10:1;12:1;13:1;14:1;15:1;28:1;27:1;2\
    9:1;30:1;32:1;31:1;34:1;33:1;35:1;36:1;37:1;39:1;38:1"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 39) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 39, RouteRow001Check j :=
  Scan000325.checkRow (w := 39) RouteRow001 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (1, 1 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 40) (h : 1 ≤ j.val) :
    let route := (RouteRow001[j.val - 1]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 1 < 39 := @Nat.sub_lt_sub_right j.val 40 1 h j.isLt
  let k : Fin 39 := ⟨j.val - 1, hj⟩
  have he : 1 + (j.val - 1) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow001OK k
  unfold RouteRow001Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 2) := doubleRoutes% "40:;41:;42:;43:;44:;45:;46:;47:;48:;49:;50\
    :;51:;52:;53:;44:1;43:1;45:1;46:1;47:1;49:1;48:1;50:1;51:1;52:1;53:1;54:;54:1;55:;56:;57:;\
    57:1;58:;58:1;59:;60:;61:;62:;62:1"

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 38) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 38, RouteRow002Check j :=
  Scan000325.checkRow (w := 38) RouteRow002 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (2, 2 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow002Valid (j : Fin 40) (h : 2 ≤ j.val) :
    let route := (RouteRow002[j.val - 2]?).getD default
    gluing (present := flagsPresent) (blockIndex 2, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 2 < 38 := @Nat.sub_lt_sub_right j.val 40 2 h j.isLt
  let k : Fin 38 := ⟨j.val - 2, hj⟩
  have he : 2 + (j.val - 2) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow002OK k
  unfold RouteRow002Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 2, j) hk

/-- The flag-action routes for row index 003. -/
def RouteRow003 : Array (Route 2) := doubleRoutes% "63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74\
    :;75:;66:1;65:1;67:1;68:1;69:1;71:1;70:1;72:1;73:1;74:1;75:1;76:;76:1;77:;78:;79:;79:1;80:;80:\
    1;81:;82:;83:;84:;84:1"

/-- The route validity condition for a column of row 003. -/
abbrev RouteRow003Check (j : Fin 37) : Prop :=
  let route := (RouteRow003[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j.val) = true

theorem RouteRow003OK : ∀ j : Fin 37, RouteRow003Check j :=
  Scan000325.checkRow (w := 37) RouteRow003 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (3, 3 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow003Valid (j : Fin 40) (h : 3 ≤ j.val) :
    let route := (RouteRow003[j.val - 3]?).getD default
    gluing (present := flagsPresent) (blockIndex 3, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 3 < 37 := @Nat.sub_lt_sub_right j.val 40 3 h j.isLt
  let k : Fin 37 := ⟨j.val - 3, hj⟩
  have he : 3 + (j.val - 3) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow003OK k
  unfold RouteRow003Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 3, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 004. -/
def RouteRow004 : Array (Route 2) := doubleRoutes% "85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96\
    :;87:1;86:1;88:1;89:1;90:1;92:1;91:1;93:1;94:1;95:1;96:1;97:;97:1;98:;99:;100:;100:1;101:;101:\
    1;102:;103:;104:;105:;105:1"

/-- The route validity condition for a column of row 004. -/
abbrev RouteRow004Check (j : Fin 36) : Prop :=
  let route := (RouteRow004[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j.val) = true

theorem RouteRow004OK : ∀ j : Fin 36, RouteRow004Check j :=
  Scan000325.checkRow (w := 36) RouteRow004 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (4, 4 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow004Valid (j : Fin 40) (h : 4 ≤ j.val) :
    let route := (RouteRow004[j.val - 4]?).getD default
    gluing (present := flagsPresent) (blockIndex 4, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 4 < 36 := @Nat.sub_lt_sub_right j.val 40 4 h j.isLt
  let k : Fin 36 := ⟨j.val - 4, hj⟩
  have he : 4 + (j.val - 4) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow004OK k
  unfold RouteRow004Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 4, j) hk

/-- The flag-action routes for row index 005. -/
def RouteRow005 : Array (Route 2) := doubleRoutes% "0:10;4:10;3:10;1:10;2:10;10:10;14:10;15:10;13:\
    10;11:10;12:10;16:10;19:10;18:10;17:10;20:10;27:10;30:10;31:10;29:10;28:10;32:10;21:10;25:10;2\
    4:10;22:10;23:10;26:10;33:10;37:10;38:10;36:10;34:10;35:10;39:10"

/-- The route validity condition for a column of row 005. -/
abbrev RouteRow005Check (j : Fin 35) : Prop :=
  let route := (RouteRow005[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j.val) = true

theorem RouteRow005OK : ∀ j : Fin 35, RouteRow005Check j :=
  Scan000325.checkRow (w := 35) RouteRow005 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (5, 5 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow005Valid (j : Fin 40) (h : 5 ≤ j.val) :
    let route := (RouteRow005[j.val - 5]?).getD default
    gluing (present := flagsPresent) (blockIndex 5, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 5 < 35 := @Nat.sub_lt_sub_right j.val 40 5 h j.isLt
  let k : Fin 35 := ⟨j.val - 5, hj⟩
  have he : 5 + (j.val - 5) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow005OK k
  unfold RouteRow005Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 5, j) hk

/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "85:00;106:;107:;108:;91:10;95:10;96:10;94:10;9\
    2:10;93:10;87:00;89:00;88:00;86:00;90:00;97:10;99:00;100:10;98:00;97:00;100:00;92:00;95:00;94:\
    00;91:00;93:00;96:00;101:10;104:00;105:10;103:00;101:00;102:00;105:00"

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 34) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 34, RouteRow006Check j :=
  Scan000325.checkRow (w := 34) RouteRow006 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (6, 6 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow006Valid (j : Fin 40) (h : 6 ≤ j.val) :
    let route := (RouteRow006[j.val - 6]?).getD default
    gluing (present := flagsPresent) (blockIndex 6, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 6 < 34 := @Nat.sub_lt_sub_right j.val 40 6 h j.isLt
  let k : Fin 34 := ⟨j.val - 6, hj⟩
  have he : 6 + (j.val - 6) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow006OK k
  unfold RouteRow006Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 6, j) hk

/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "63:00;109:;110:;70:10;74:10;75:10;73:10;71:10;\
    72:10;66:00;68:00;67:00;65:00;69:00;76:10;78:00;79:10;77:00;76:00;79:00;71:00;74:00;73:00;70:0\
    0;72:00;75:00;80:10;83:00;84:10;82:00;80:00;81:00;84:00"

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 33) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 33, RouteRow007Check j :=
  Scan000325.checkRow (w := 33) RouteRow007 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (7, 7 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow007Valid (j : Fin 40) (h : 7 ≤ j.val) :
    let route := (RouteRow007[j.val - 7]?).getD default
    gluing (present := flagsPresent) (blockIndex 7, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 7 < 33 := @Nat.sub_lt_sub_right j.val 40 7 h j.isLt
  let k : Fin 33 := ⟨j.val - 7, hj⟩
  have he : 7 + (j.val - 7) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow007OK k
  unfold RouteRow007Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 7, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "0:00;2:00;22:00;25:00;26:00;24:00;21:00;23:00;\
    6:00;8:00;7:00;5:00;9:00;28:00;30:00;32:00;29:00;27:00;31:00;11:00;14:00;13:00;10:00;12:00;15:\
    00;34:00;37:00;39:00;36:00;33:00;35:00;38:00"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 32) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 32, RouteRow008Check j :=
  Scan000325.checkRow (w := 32) RouteRow008 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (8, 8 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 40) (h : 8 ≤ j.val) :
    let route := (RouteRow008[j.val - 8]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 8 < 32 := @Nat.sub_lt_sub_right j.val 40 8 h j.isLt
  let k : Fin 32 := ⟨j.val - 8, hj⟩
  have he : 8 + (j.val - 8) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow008OK k
  unfold RouteRow008Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "40:00;48:10;52:10;53:10;51:10;49:10;50:10;44:0\
    0;46:00;45:00;43:00;47:00;54:10;56:00;57:10;55:00;54:00;57:00;49:00;52:00;51:00;48:00;50:00;53\
    :00;58:10;61:00;62:10;60:00;58:00;59:00;62:00"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 31) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 31, RouteRow009Check j :=
  Scan000325.checkRow (w := 31) RouteRow009 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (9, 9 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 40) (h : 9 ≤ j.val) :
    let route := (RouteRow009[j.val - 9]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 9 < 31 := @Nat.sub_lt_sub_right j.val 40 9 h j.isLt
  let k : Fin 31 := ⟨j.val - 9, hj⟩
  have he : 9 + (j.val - 9) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow009OK k
  unfold RouteRow009Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "111:;112:;113:;114:;112:10;113:10;115:;116:;11\
    7:;116:10;118:;119:;120:;121:;122:;123:;124:;119:10;123:10;122:10;120:10;121:10;124:10;125:;12\
    6:;127:;128:;126:10;127:10;129:"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 30) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 30, RouteRow010Check j :=
  Scan000325.checkRow (w := 30) RouteRow010 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (10, 10 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 40) (h : 10 ≤ j.val) :
    let route := (RouteRow010[j.val - 10]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 10 < 30 := @Nat.sub_lt_sub_right j.val 40 10 h j.isLt
  let k : Fin 30 := ⟨j.val - 10, hj⟩
  have he : 10 + (j.val - 10) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow010OK k
  unfold RouteRow010Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "130:;131:;132:;133:;134:;135:;136:;137:;138:;1\
    39:;140:;141:;142:;143:;144:;145:;146:;147:;148:;149:;150:;151:;152:;153:;154:;155:;156:;157:;\
    158:"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 29) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 29, RouteRow011Check j :=
  Scan000325.checkRow (w := 29) RouteRow011 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (11, 11 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 40) (h : 11 ≤ j.val) :
    let route := (RouteRow011[j.val - 11]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 11 < 29 := @Nat.sub_lt_sub_right j.val 40 11 h j.isLt
  let k : Fin 29 := ⟨j.val - 11, hj⟩
  have he : 11 + (j.val - 11) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow011OK k
  unfold RouteRow011Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "159:;160:;161:;162:;163:;164:;165:;166:;167:;1\
    68:;169:;170:;171:;172:;173:;174:;175:;176:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:"

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 28) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 28, RouteRow012Check j :=
  Scan000325.checkRow (w := 28) RouteRow012 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (12, 12 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow012Valid (j : Fin 40) (h : 12 ≤ j.val) :
    let route := (RouteRow012[j.val - 12]?).getD default
    gluing (present := flagsPresent) (blockIndex 12, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 12 < 28 := @Nat.sub_lt_sub_right j.val 40 12 h j.isLt
  let k : Fin 28 := ⟨j.val - 12, hj⟩
  have he : 12 + (j.val - 12) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow012OK k
  unfold RouteRow012Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 12, j) hk

/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "187:;188:;189:;190:;191:;192:;191:10;193:;\
    194:;195:;196:;197:;198:;199:;194:10;198:10;197:10;195:10;196:10;199:10;200:;201:;202:;203\
    :;201:10;202:10;204:"

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 27) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 27, RouteRow013Check j :=
  Scan000325.checkRow (w := 27) RouteRow013 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (13, 13 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow013Valid (j : Fin 40) (h : 13 ≤ j.val) :
    let route := (RouteRow013[j.val - 13]?).getD default
    gluing (present := flagsPresent) (blockIndex 13, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 13 < 27 := @Nat.sub_lt_sub_right j.val 40 13 h j.isLt
  let k : Fin 27 := ⟨j.val - 13, hj⟩
  have he : 13 + (j.val - 13) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow013OK k
  unfold RouteRow013Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 13, j) hk

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "130:10;131:10;135:10;138:10;137:10;136:10;139:\
    10;146:10;149:10;150:10;148:10;147:10;151:10;140:10;144:10;143:10;141:10;142:10;145:10;152:10;\
    156:10;157:10;155:10;153:10;154:10;158:10"

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 26) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 26, RouteRow014Check j :=
  Scan000325.checkRow (w := 26) RouteRow014 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (14, 14 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow014Valid (j : Fin 40) (h : 14 ≤ j.val) :
    let route := (RouteRow014[j.val - 14]?).getD default
    gluing (present := flagsPresent) (blockIndex 14, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 14 < 26 := @Nat.sub_lt_sub_right j.val 40 14 h j.isLt
  let k : Fin 26 := ⟨j.val - 14, hj⟩
  have he : 14 + (j.val - 14) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow014OK k
  unfold RouteRow014Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 14, j) hk

/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "159:10;163:10;166:10;165:10;164:10;167:10;174:\
    10;177:10;178:10;176:10;175:10;179:10;168:10;172:10;171:10;169:10;170:10;173:10;180:10;184:10;\
    185:10;183:10;181:10;182:10;186:10"

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 25) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 25, RouteRow015Check j :=
  Scan000325.checkRow (w := 25) RouteRow015 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (15, 15 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow015Valid (j : Fin 40) (h : 15 ≤ j.val) :
    let route := (RouteRow015[j.val - 15]?).getD default
    gluing (present := flagsPresent) (blockIndex 15, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 15 < 25 := @Nat.sub_lt_sub_right j.val 40 15 h j.isLt
  let k : Fin 25 := ⟨j.val - 15, hj⟩
  have he : 15 + (j.val - 15) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow015OK k
  unfold RouteRow015Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 15, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 016. -/
def RouteRow016 : Array (Route 2) := doubleRoutes% "85:0;107:00;106:1;107:1;108:1;95:0;91:0;96:0;9\
    4:0;92:0;93:0;95:01;92:01;94:01;91:01;96:01;93:01;104:0;101:0;105:0;103:0;101:01;105:01;102:0"

/-- The route validity condition for a column of row 016. -/
abbrev RouteRow016Check (j : Fin 24) : Prop :=
  let route := (RouteRow016[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j.val) = true

theorem RouteRow016OK : ∀ j : Fin 24, RouteRow016Check j :=
  Scan000325.checkRow (w := 24) RouteRow016 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (16, 16 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow016Valid (j : Fin 40) (h : 16 ≤ j.val) :
    let route := (RouteRow016[j.val - 16]?).getD default
    gluing (present := flagsPresent) (blockIndex 16, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 16 < 24 := @Nat.sub_lt_sub_right j.val 40 16 h j.isLt
  let k : Fin 24 := ⟨j.val - 16, hj⟩
  have he : 16 + (j.val - 16) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow016OK k
  unfold RouteRow016Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 16, j) hk

/-- The flag-action routes for row index 017. -/
def RouteRow017 : Array (Route 2) := doubleRoutes% "0:0;3:0;1:0;2:0;14:0;10:0;15:0;13:0;11:0;12:0;\
    25:0;21:0;24:0;22:0;26:0;23:0;37:0;33:0;38:0;36:0;34:0;39:0;35:0"

/-- The route validity condition for a column of row 017. -/
abbrev RouteRow017Check (j : Fin 23) : Prop :=
  let route := (RouteRow017[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j.val) = true

theorem RouteRow017OK : ∀ j : Fin 23, RouteRow017Check j :=
  Scan000325.checkRow (w := 23) RouteRow017 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (17, 17 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow017Valid (j : Fin 40) (h : 17 ≤ j.val) :
    let route := (RouteRow017[j.val - 17]?).getD default
    gluing (present := flagsPresent) (blockIndex 17, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 17 < 23 := @Nat.sub_lt_sub_right j.val 40 17 h j.isLt
  let k : Fin 23 := ⟨j.val - 17, hj⟩
  have he : 17 + (j.val - 17) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow017OK k
  unfold RouteRow017Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 17, j) hk

/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "63:0;109:1;110:1;74:0;70:0;75:0;73:0;71:0;\
    72:0;74:01;71:01;73:01;70:01;75:01;72:01;83:0;80:0;84:0;82:0;80:01;84:01;81:0"

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 22) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 22, RouteRow018Check j :=
  Scan000325.checkRow (w := 22) RouteRow018 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (18, 18 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow018Valid (j : Fin 40) (h : 18 ≤ j.val) :
    let route := (RouteRow018[j.val - 18]?).getD default
    gluing (present := flagsPresent) (blockIndex 18, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 18 < 22 := @Nat.sub_lt_sub_right j.val 40 18 h j.isLt
  let k : Fin 22 := ⟨j.val - 18, hj⟩
  have he : 18 + (j.val - 18) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow018OK k
  unfold RouteRow018Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 18, j) hk

/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "0:01;2:01;25:01;22:01;26:01;24:01;21:01;23:01;\
    14:01;11:01;13:01;10:01;15:01;12:01;37:01;34:01;39:01;36:01;33:01;38:01;35:01"

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 21) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 21, RouteRow019Check j :=
  Scan000325.checkRow (w := 21) RouteRow019 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (19, 19 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow019Valid (j : Fin 40) (h : 19 ≤ j.val) :
    let route := (RouteRow019[j.val - 19]?).getD default
    gluing (present := flagsPresent) (blockIndex 19, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 19 < 21 := @Nat.sub_lt_sub_right j.val 40 19 h j.isLt
  let k : Fin 21 := ⟨j.val - 19, hj⟩
  have he : 19 + (j.val - 19) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow019OK k
  unfold RouteRow019Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 19, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "40:0;52:0;48:0;53:0;51:0;49:0;50:0;52:01;4\
    9:01;51:01;48:01;53:01;50:01;61:0;58:0;62:0;60:0;58:01;62:01;59:0"

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 20) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 20, RouteRow020Check j :=
  Scan000325.checkRow (w := 20) RouteRow020 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (20, 20 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow020Valid (j : Fin 40) (h : 20 ≤ j.val) :
    let route := (RouteRow020[j.val - 20]?).getD default
    gluing (present := flagsPresent) (blockIndex 20, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 20 < 20 := @Nat.sub_lt_sub_right j.val 40 20 h j.isLt
  let k : Fin 20 := ⟨j.val - 20, hj⟩
  have he : 20 + (j.val - 20) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow020OK k
  unfold RouteRow020Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 20, j) hk

/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "130:1;205:;131:1;132:1;133:1;134:1;147:1;1\
    46:1;148:1;149:1;151:1;150:1;153:1;152:1;154:1;155:1;156:1;158:1;157:1"

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 19) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 19, RouteRow021Check j :=
  Scan000325.checkRow (w := 19) RouteRow021 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (21, 21 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow021Valid (j : Fin 40) (h : 21 ≤ j.val) :
    let route := (RouteRow021[j.val - 21]?).getD default
    gluing (present := flagsPresent) (blockIndex 21, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 21 < 19 := @Nat.sub_lt_sub_right j.val 40 21 h j.isLt
  let k : Fin 19 := ⟨j.val - 21, hj⟩
  have he : 21 + (j.val - 21) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow021OK k
  unfold RouteRow021Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 21, j) hk

/-- The flag-action routes for row index 022. -/
def RouteRow022 : Array (Route 2) := doubleRoutes% "111:0;113:1;114:0;112:0;113:0;123:0;119:0;122:\
    0;120:0;124:0;121:0;126:1;125:0;127:1;128:0;126:0;129:0;127:0"

/-- The route validity condition for a column of row 022. -/
abbrev RouteRow022Check (j : Fin 18) : Prop :=
  let route := (RouteRow022[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j.val) = true

theorem RouteRow022OK : ∀ j : Fin 18, RouteRow022Check j :=
  Scan000325.checkRow (w := 18) RouteRow022 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (22, 22 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow022Valid (j : Fin 40) (h : 22 ≤ j.val) :
    let route := (RouteRow022[j.val - 22]?).getD default
    gluing (present := flagsPresent) (blockIndex 22, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 22 < 18 := @Nat.sub_lt_sub_right j.val 40 22 h j.isLt
  let k : Fin 18 := ⟨j.val - 22, hj⟩
  have he : 22 + (j.val - 22) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow022OK k
  unfold RouteRow022Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 22, j) hk

/-- The flag-action routes for row index 023. -/
def RouteRow023 : Array (Route 2) := doubleRoutes% "159:1;160:1;161:1;162:1;175:1;174:1;176:1;177:\
    1;179:1;178:1;181:1;180:1;182:1;183:1;184:1;186:1;185:1"

/-- The route validity condition for a column of row 023. -/
abbrev RouteRow023Check (j : Fin 17) : Prop :=
  let route := (RouteRow023[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j.val) = true

theorem RouteRow023OK : ∀ j : Fin 17, RouteRow023Check j :=
  Scan000325.checkRow (w := 17) RouteRow023 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (23, 23 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow023Valid (j : Fin 40) (h : 23 ≤ j.val) :
    let route := (RouteRow023[j.val - 23]?).getD default
    gluing (present := flagsPresent) (blockIndex 23, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 23 < 17 := @Nat.sub_lt_sub_right j.val 40 23 h j.isLt
  let k : Fin 17 := ⟨j.val - 23, hj⟩
  have he : 23 + (j.val - 23) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow023OK k
  unfold RouteRow023Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 23, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end
end

section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 024. -/
def RouteRow024 : Array (Route 2) := doubleRoutes% "187:0;188:1;189:1;198:0;194:0;197:0;195:0;199:\
    0;196:0;201:1;200:0;202:1;203:0;201:0;204:0;202:0"

/-- The route validity condition for a column of row 024. -/
abbrev RouteRow024Check (j : Fin 16) : Prop :=
  let route := (RouteRow024[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j.val) = true

theorem RouteRow024OK : ∀ j : Fin 16, RouteRow024Check j :=
  Scan000325.checkRow (w := 16) RouteRow024 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (24, 24 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow024Valid (j : Fin 40) (h : 24 ≤ j.val) :
    let route := (RouteRow024[j.val - 24]?).getD default
    gluing (present := flagsPresent) (blockIndex 24, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 24 < 16 := @Nat.sub_lt_sub_right j.val 40 24 h j.isLt
  let k : Fin 16 := ⟨j.val - 24, hj⟩
  have he : 24 + (j.val - 24) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow024OK k
  unfold RouteRow024Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 24, j) hk

/-- The flag-action routes for row index 025. -/
def RouteRow025 : Array (Route 2) := doubleRoutes% "130:0;131:0;144:0;140:0;143:0;141:0;145:0;142:\
    0;156:0;152:0;157:0;155:0;153:0;158:0;154:0"

/-- The route validity condition for a column of row 025. -/
abbrev RouteRow025Check (j : Fin 15) : Prop :=
  let route := (RouteRow025[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j.val) = true

theorem RouteRow025OK : ∀ j : Fin 15, RouteRow025Check j :=
  Scan000325.checkRow (w := 15) RouteRow025 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (25, 25 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow025Valid (j : Fin 40) (h : 25 ≤ j.val) :
    let route := (RouteRow025[j.val - 25]?).getD default
    gluing (present := flagsPresent) (blockIndex 25, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 25 < 15 := @Nat.sub_lt_sub_right j.val 40 25 h j.isLt
  let k : Fin 15 := ⟨j.val - 25, hj⟩
  have he : 25 + (j.val - 25) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow025OK k
  unfold RouteRow025Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 25, j) hk

/-- The flag-action routes for row index 026. -/
def RouteRow026 : Array (Route 2) := doubleRoutes% "159:0;172:0;168:0;171:0;169:0;173:0;170:0;184:\
    0;180:0;185:0;183:0;181:0;186:0;182:0"

/-- The route validity condition for a column of row 026. -/
abbrev RouteRow026Check (j : Fin 14) : Prop :=
  let route := (RouteRow026[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j.val) = true

theorem RouteRow026OK : ∀ j : Fin 14, RouteRow026Check j :=
  Scan000325.checkRow (w := 14) RouteRow026 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (26, 26 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow026Valid (j : Fin 40) (h : 26 ≤ j.val) :
    let route := (RouteRow026[j.val - 26]?).getD default
    gluing (present := flagsPresent) (blockIndex 26, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 26 < 14 := @Nat.sub_lt_sub_right j.val 40 26 h j.isLt
  let k : Fin 14 := ⟨j.val - 26, hj⟩
  have he : 26 + (j.val - 26) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow026OK k
  unfold RouteRow026Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 26, j) hk

/-- The flag-action routes for row index 027. -/
def RouteRow027 : Array (Route 2) := doubleRoutes% "130:00;133:00;132:00;205:10;131:00;134:00;153:\
    00;156:00;158:00;155:00;152:00;154:00;157:00"

/-- The route validity condition for a column of row 027. -/
abbrev RouteRow027Check (j : Fin 13) : Prop :=
  let route := (RouteRow027[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j.val) = true

theorem RouteRow027OK : ∀ j : Fin 13, RouteRow027Check j :=
  Scan000325.checkRow (w := 13) RouteRow027 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (27, 27 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow027Valid (j : Fin 40) (h : 27 ≤ j.val) :
    let route := (RouteRow027[j.val - 27]?).getD default
    gluing (present := flagsPresent) (blockIndex 27, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 27 < 13 := @Nat.sub_lt_sub_right j.val 40 27 h j.isLt
  let k : Fin 13 := ⟨j.val - 27, hj⟩
  have he : 27 + (j.val - 27) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow027OK k
  unfold RouteRow027Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 27, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 028. -/
def RouteRow028 : Array (Route 2) := doubleRoutes% "130:01;132:01;205:0;134:01;131:01;156:01;153:0\
    1;158:01;155:01;152:01;157:01;154:01"

/-- The route validity condition for a column of row 028. -/
abbrev RouteRow028Check (j : Fin 12) : Prop :=
  let route := (RouteRow028[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j.val) = true

theorem RouteRow028OK : ∀ j : Fin 12, RouteRow028Check j :=
  Scan000325.checkRow (w := 12) RouteRow028 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (28, 28 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow028Valid (j : Fin 40) (h : 28 ≤ j.val) :
    let route := (RouteRow028[j.val - 28]?).getD default
    gluing (present := flagsPresent) (blockIndex 28, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 28 < 12 := @Nat.sub_lt_sub_right j.val 40 28 h j.isLt
  let k : Fin 12 := ⟨j.val - 28, hj⟩
  have he : 28 + (j.val - 28) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow028OK k
  unfold RouteRow028Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 28, j) hk

/-- The flag-action routes for row index 029. -/
def RouteRow029 : Array (Route 2) := doubleRoutes% "187:00;206:;189:01;189:00;201:00;201:01;20\
    4:00;203:00;200:00;202:00;202:01"

/-- The route validity condition for a column of row 029. -/
abbrev RouteRow029Check (j : Fin 11) : Prop :=
  let route := (RouteRow029[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j.val) = true

theorem RouteRow029OK : ∀ j : Fin 11, RouteRow029Check j :=
  Scan000325.checkRow (w := 11) RouteRow029 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (29, 29 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow029Valid (j : Fin 40) (h : 29 ≤ j.val) :
    let route := (RouteRow029[j.val - 29]?).getD default
    gluing (present := flagsPresent) (blockIndex 29, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 29 < 11 := @Nat.sub_lt_sub_right j.val 40 29 h j.isLt
  let k : Fin 11 := ⟨j.val - 29, hj⟩
  have he : 29 + (j.val - 29) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow029OK k
  unfold RouteRow029Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 29, j) hk

/-- The flag-action routes for row index 030. -/
def RouteRow030 : Array (Route 2) := doubleRoutes% "111:00;113:00;113:01;126:00;126:01;129:00;128:\
    00;125:00;127:00;127:01"

/-- The route validity condition for a column of row 030. -/
abbrev RouteRow030Check (j : Fin 10) : Prop :=
  let route := (RouteRow030[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j.val) = true

theorem RouteRow030OK : ∀ j : Fin 10, RouteRow030Check j :=
  Scan000325.checkRow (w := 10) RouteRow030 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (30, 30 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow030Valid (j : Fin 40) (h : 30 ≤ j.val) :
    let route := (RouteRow030[j.val - 30]?).getD default
    gluing (present := flagsPresent) (blockIndex 30, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 30 < 10 := @Nat.sub_lt_sub_right j.val 40 30 h j.isLt
  let k : Fin 10 := ⟨j.val - 30, hj⟩
  have he : 30 + (j.val - 30) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow030OK k
  unfold RouteRow030Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 30, j) hk

/-- The flag-action routes for row index 031. -/
def RouteRow031 : Array (Route 2) := doubleRoutes% "159:00;162:00;181:00;184:00;186:00;183:00;180:\
    00;182:00;185:00"

/-- The route validity condition for a column of row 031. -/
abbrev RouteRow031Check (j : Fin 9) : Prop :=
  let route := (RouteRow031[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j.val) = true

theorem RouteRow031OK : ∀ j : Fin 9, RouteRow031Check j :=
  Scan000325.checkRow (w := 9) RouteRow031 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (31, 31 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow031Valid (j : Fin 40) (h : 31 ≤ j.val) :
    let route := (RouteRow031[j.val - 31]?).getD default
    gluing (present := flagsPresent) (blockIndex 31, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 31 < 9 := @Nat.sub_lt_sub_right j.val 40 31 h j.isLt
  let k : Fin 9 := ⟨j.val - 31, hj⟩
  have he : 31 + (j.val - 31) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow031OK k
  unfold RouteRow031Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 31, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 032. -/
def RouteRow032 : Array (Route 2) := doubleRoutes% "159:01;184:01;181:01;186:01;183:01;180:01;185:\
    01;182:01"

/-- The route validity condition for a column of row 032. -/
abbrev RouteRow032Check (j : Fin 8) : Prop :=
  let route := (RouteRow032[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j.val) = true

theorem RouteRow032OK : ∀ j : Fin 8, RouteRow032Check j :=
  Scan000325.checkRow (w := 8) RouteRow032 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (32, 32 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow032Valid (j : Fin 40) (h : 32 ≤ j.val) :
    let route := (RouteRow032[j.val - 32]?).getD default
    gluing (present := flagsPresent) (blockIndex 32, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 32 < 8 := @Nat.sub_lt_sub_right j.val 40 32 h j.isLt
  let k : Fin 8 := ⟨j.val - 32, hj⟩
  have he : 32 + (j.val - 32) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow032OK k
  unfold RouteRow032Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 32, j) hk

/-- The flag-action routes for row index 033. -/
def RouteRow033 : Array (Route 2) := doubleRoutes% "207:;208:;209:;210:;208:10;209:10;211:"

/-- The route validity condition for a column of row 033. -/
abbrev RouteRow033Check (j : Fin 7) : Prop :=
  let route := (RouteRow033[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j.val) = true

theorem RouteRow033OK : ∀ j : Fin 7, RouteRow033Check j :=
  Scan000325.checkRow (w := 7) RouteRow033 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (33, 33 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow033Valid (j : Fin 40) (h : 33 ≤ j.val) :
    let route := (RouteRow033[j.val - 33]?).getD default
    gluing (present := flagsPresent) (blockIndex 33, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 33 < 7 := @Nat.sub_lt_sub_right j.val 40 33 h j.isLt
  let k : Fin 7 := ⟨j.val - 33, hj⟩
  have he : 33 + (j.val - 33) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow033OK k
  unfold RouteRow033Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 33, j) hk

/-- The flag-action routes for row index 034. -/
def RouteRow034 : Array (Route 2) := doubleRoutes% "207:0;209:1;210:0;208:0;211:0;209:0"

/-- The route validity condition for a column of row 034. -/
abbrev RouteRow034Check (j : Fin 6) : Prop :=
  let route := (RouteRow034[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j.val) = true

theorem RouteRow034OK : ∀ j : Fin 6, RouteRow034Check j :=
  Scan000325.checkRow (w := 6) RouteRow034 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (34, 34 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow034Valid (j : Fin 40) (h : 34 ≤ j.val) :
    let route := (RouteRow034[j.val - 34]?).getD default
    gluing (present := flagsPresent) (blockIndex 34, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 34 < 6 := @Nat.sub_lt_sub_right j.val 40 34 h j.isLt
  let k : Fin 6 := ⟨j.val - 34, hj⟩
  have he : 34 + (j.val - 34) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow034OK k
  unfold RouteRow034Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 34, j) hk

/-- The flag-action routes for row index 035. -/
def RouteRow035 : Array (Route 2) := doubleRoutes% "212:;213:;214:;215:;215:1"

/-- The route validity condition for a column of row 035. -/
abbrev RouteRow035Check (j : Fin 5) : Prop :=
  let route := (RouteRow035[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j.val) = true

theorem RouteRow035OK : ∀ j : Fin 5, RouteRow035Check j :=
  Scan000325.checkRow (w := 5) RouteRow035 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (35, 35 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow035Valid (j : Fin 40) (h : 35 ≤ j.val) :
    let route := (RouteRow035[j.val - 35]?).getD default
    gluing (present := flagsPresent) (blockIndex 35, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 35 < 5 := @Nat.sub_lt_sub_right j.val 40 35 h j.isLt
  let k : Fin 5 := ⟨j.val - 35, hj⟩
  have he : 35 + (j.val - 35) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow035OK k
  unfold RouteRow035Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 35, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274


open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "216:;217:;218:;218:1"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 4) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 4, RouteRow036Check j :=
  Scan000325.checkRow (w := 4) RouteRow036 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (36, 36 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 40) (h : 36 ≤ j.val) :
    let route := (RouteRow036[j.val - 36]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 36 < 4 := @Nat.sub_lt_sub_right j.val 40 36 h j.isLt
  let k : Fin 4 := ⟨j.val - 36, hj⟩
  have he : 36 + (j.val - 36) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow036OK k
  unfold RouteRow036Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "207:00;209:00;209:01"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 3) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 3, RouteRow037Check j :=
  Scan000325.checkRow (w := 3) RouteRow037 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (37, 37 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 40) (h : 37 ≤ j.val) :
    let route := (RouteRow037[j.val - 37]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 37 < 3 := @Nat.sub_lt_sub_right j.val 40 37 h j.isLt
  let k : Fin 3 := ⟨j.val - 37, hj⟩
  have he : 37 + (j.val - 37) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow037OK k
  unfold RouteRow037Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

/-- The flag-action routes for row index 038. -/
def RouteRow038 : Array (Route 2) := doubleRoutes% "212:00;215:00"

/-- The route validity condition for a column of row 038. -/
abbrev RouteRow038Check (j : Fin 2) : Prop :=
  let route := (RouteRow038[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j.val) = true

theorem RouteRow038OK : ∀ j : Fin 2, RouteRow038Check j :=
  Scan000325.checkRow (w := 2) RouteRow038 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (38, 38 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow038Valid (j : Fin 40) (h : 38 ≤ j.val) :
    let route := (RouteRow038[j.val - 38]?).getD default
    gluing (present := flagsPresent) (blockIndex 38, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 38 < 2 := @Nat.sub_lt_sub_right j.val 40 38 h j.isLt
  let k : Fin 2 := ⟨j.val - 38, hj⟩
  have he : 38 + (j.val - 38) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow038OK k
  unfold RouteRow038Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 38, j) hk

/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "212:0"

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 1) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 1, RouteRow039Check j :=
  Scan000325.checkRow (w := 1) RouteRow039 (fun j route =>
    packedRouteOK 40 6 32 packedImages representativePages fallbackCoordinates route
    (39, 39 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow039Valid (j : Fin 40) (h : 39 ≤ j.val) :
    let route := (RouteRow039[j.val - 39]?).getD default
    gluing (present := flagsPresent) (blockIndex 39, j) = some (pagedRepresentative 32
      representativePages fallbackRepresentative route).keys := by
  have hj : j.val - 39 < 1 := @Nat.sub_lt_sub_right j.val 40 39 h j.isLt
  let k : Fin 1 := ⟨j.val - 39, hj⟩
  have he : 39 + (j.val - 39) = j.val := Nat.add_sub_of_le h
  have hk := RouteRow039OK k
  unfold RouteRow039Check at hk
  dsimp only [k] at hk
  rw [he, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 39, j) hk

end EN.Certificate.ReplayFlagActions.Block274
end
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block274 -/
section
/- EN.Certificate.ReplayFlagActions.Block274.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block274



open EN.Certificate.ReplayGluingRows.Block274 VerifiedFlagAction



/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 2)) := #[RouteRow000, RouteRow001, RouteRow002,
    RouteRow003, RouteRow004, RouteRow005, RouteRow006, RouteRow007, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow012, RouteRow013, RouteRow014, RouteRow015, RouteRow016,
    RouteRow017, RouteRow018, RouteRow019, RouteRow020, RouteRow021, RouteRow022, RouteRow023,
    RouteRow024, RouteRow025, RouteRow026, RouteRow027, RouteRow028, RouteRow029, RouteRow030,
    RouteRow031, RouteRow032, RouteRow033, RouteRow034, RouteRow035, RouteRow036, RouteRow037,
    RouteRow038, RouteRow039]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 40) : Route 2 :=
  ((routesByRow[i.val]?.getD #[])[j.val - i.val]?) |>.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 40) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 40) : Prop :=
  gluing (present := flagsPresent) (i, j) = some (representativeAt i j).keys

theorem rowsPart0 (i : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16))))
    (j : Fin 40) (h : (indexFromSlice (0 : Fin ((40 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (0 : Fin ((40 + 15) / 16)) i) j := by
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
theorem rowsPart1 (i : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16))))
    (j : Fin 40) (h : (indexFromSlice (1 : Fin ((40 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (1 : Fin ((40 + 15) / 16)) i) j := by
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
theorem rowsPart2 (i : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16))))
    (j : Fin 40) (h : (indexFromSlice (2 : Fin ((40 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (2 : Fin ((40 + 15) / 16)) i) j := by
  fin_cases i
  · exact RouteRow032Valid j h
  · exact RouteRow033Valid j h
  · exact RouteRow034Valid j h
  · exact RouteRow035Valid j h
  · exact RouteRow036Valid j h
  · exact RouteRow037Valid j h
  · exact RouteRow038Valid j h
  · exact RouteRow039Valid j h

theorem routesOK : ∀ i j : Fin 40, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 40) : List PatternKey := (representativeAt i j).keys

theorem keys_eq (i j : Fin 40) (h : i ≤ j) :
    VerifiedFlagAction.gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  routesOK i j h

end EN.Certificate.ReplayFlagActions.Block274
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block274 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block274



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block274.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block274.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block274.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block274.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block274.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block274.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block274.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block274.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block274.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block274
end
end
end
