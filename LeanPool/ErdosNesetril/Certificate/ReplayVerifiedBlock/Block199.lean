/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock199.B0000
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericRoutes
public import LeanPool.ErdosNesetril.Certificate.ReplayPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan000325
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitRows
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block198Matrix

/-! Check gluing witnesses and assemble the verified table for block 199. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block199.Representatives -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199



open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

/-- The checked flag-pair orbit representatives in routing order. -/
def representatives : Array (Representative block root flagsPresent) := #[
    Representatives0000.representative0, Representatives0000.representative1,
    Representatives0000.representative2, Representatives0000.representative3,
    Representatives0000.representative4, Representatives0000.representative5,
    Representatives0000.representative6, Representatives0000.representative7,
    Representatives0000.representative8, Representatives0000.representative9,
    Representatives0000.representative10, Representatives0000.representative11,
    Representatives0000.representative12, Representatives0000.representative13,
    Representatives0000.representative14, Representatives0000.representative15,
    Representatives0000.representative16, Representatives0000.representative17,
    Representatives0000.representative18, Representatives0000.representative19,
    Representatives0000.representative20, Representatives0000.representative21,
    Representatives0000.representative22, Representatives0000.representative23,
    Representatives0000.representative24, Representatives0000.representative25,
    Representatives0000.representative26, Representatives0000.representative27,
    Representatives0000.representative28, Representatives0000.representative29,
    Representatives0000.representative30, Representatives0000.representative31,
    Representatives0032.representative32, Representatives0032.representative33,
    Representatives0032.representative34, Representatives0032.representative35,
    Representatives0032.representative36, Representatives0032.representative37,
    Representatives0032.representative38, Representatives0032.representative39,
    Representatives0032.representative40, Representatives0032.representative41,
    Representatives0032.representative42, Representatives0032.representative43,
    Representatives0032.representative44, Representatives0032.representative45,
    Representatives0032.representative46, Representatives0032.representative47,
    Representatives0032.representative48, Representatives0032.representative49,
    Representatives0032.representative50, Representatives0032.representative51,
    Representatives0032.representative52, Representatives0032.representative53,
    Representatives0032.representative54, Representatives0032.representative55,
    Representatives0032.representative56, Representatives0032.representative57,
    Representatives0032.representative58, Representatives0032.representative59,
    Representatives0032.representative60, Representatives0032.representative61,
    Representatives0032.representative62, Representatives0032.representative63,
    Representatives0064.representative64, Representatives0064.representative65,
    Representatives0064.representative66, Representatives0064.representative67,
    Representatives0064.representative68, Representatives0064.representative69,
    Representatives0064.representative70, Representatives0064.representative71,
    Representatives0064.representative72, Representatives0064.representative73,
    Representatives0064.representative74, Representatives0064.representative75,
    Representatives0064.representative76, Representatives0064.representative77,
    Representatives0064.representative78, Representatives0064.representative79,
    Representatives0064.representative80, Representatives0064.representative81,
    Representatives0064.representative82, Representatives0064.representative83,
    Representatives0064.representative84, Representatives0064.representative85,
    Representatives0064.representative86, Representatives0064.representative87,
    Representatives0064.representative88, Representatives0064.representative89,
    Representatives0064.representative90, Representatives0064.representative91,
    Representatives0064.representative92, Representatives0064.representative93,
    Representatives0064.representative94, Representatives0064.representative95,
    Representatives0096.representative96, Representatives0096.representative97,
    Representatives0096.representative98, Representatives0096.representative99,
    Representatives0096.representative100, Representatives0096.representative101,
    Representatives0096.representative102, Representatives0096.representative103,
    Representatives0096.representative104, Representatives0096.representative105,
    Representatives0096.representative106, Representatives0096.representative107,
    Representatives0096.representative108, Representatives0096.representative109,
    Representatives0096.representative110, Representatives0096.representative111,
    Representatives0096.representative112, Representatives0096.representative113,
    Representatives0096.representative114, Representatives0096.representative115,
    Representatives0096.representative116, Representatives0096.representative117,
    Representatives0096.representative118, Representatives0096.representative119,
    Representatives0096.representative120, Representatives0096.representative121,
    Representatives0096.representative122, Representatives0096.representative123,
    Representatives0096.representative124, Representatives0096.representative125,
    Representatives0096.representative126, Representatives0096.representative127,
    Representatives0128.representative128, Representatives0128.representative129,
    Representatives0128.representative130, Representatives0128.representative131,
    Representatives0128.representative132, Representatives0128.representative133,
    Representatives0128.representative134, Representatives0128.representative135,
    Representatives0128.representative136, Representatives0128.representative137,
    Representatives0128.representative138, Representatives0128.representative139,
    Representatives0128.representative140, Representatives0128.representative141,
    Representatives0128.representative142, Representatives0128.representative143,
    Representatives0128.representative144, Representatives0128.representative145,
    Representatives0128.representative146, Representatives0128.representative147,
    Representatives0128.representative148, Representatives0128.representative149,
    Representatives0128.representative150, Representatives0128.representative151,
    Representatives0128.representative152, Representatives0128.representative153,
    Representatives0128.representative154, Representatives0128.representative155,
    Representatives0128.representative156, Representatives0128.representative157,
    Representatives0128.representative158, Representatives0128.representative159,
    Representatives0160.representative160, Representatives0160.representative161,
    Representatives0160.representative162, Representatives0160.representative163,
    Representatives0160.representative164, Representatives0160.representative165,
    Representatives0160.representative166, Representatives0160.representative167,
    Representatives0160.representative168, Representatives0160.representative169,
    Representatives0160.representative170, Representatives0160.representative171,
    Representatives0160.representative172, Representatives0160.representative173,
    Representatives0160.representative174, Representatives0160.representative175,
    Representatives0160.representative176, Representatives0160.representative177,
    Representatives0160.representative178, Representatives0160.representative179,
    Representatives0160.representative180, Representatives0160.representative181,
    Representatives0160.representative182, Representatives0160.representative183,
    Representatives0160.representative184, Representatives0160.representative185,
    Representatives0160.representative186, Representatives0160.representative187,
    Representatives0160.representative188, Representatives0160.representative189,
    Representatives0160.representative190, Representatives0160.representative191,
    Representatives0192.representative192, Representatives0192.representative193,
    Representatives0192.representative194, Representatives0192.representative195,
    Representatives0192.representative196, Representatives0192.representative197,
    Representatives0192.representative198, Representatives0192.representative199,
    Representatives0192.representative200, Representatives0192.representative201,
    Representatives0192.representative202, Representatives0192.representative203,
    Representatives0192.representative204, Representatives0192.representative205,
    Representatives0192.representative206, Representatives0192.representative207,
    Representatives0192.representative208, Representatives0192.representative209,
    Representatives0192.representative210, Representatives0192.representative211,
    Representatives0192.representative212, Representatives0192.representative213,
    Representatives0192.representative214, Representatives0192.representative215,
    Representatives0192.representative216, Representatives0192.representative217,
    Representatives0192.representative218, Representatives0192.representative219,
    Representatives0192.representative220, Representatives0192.representative221,
    Representatives0192.representative222, Representatives0192.representative223,
    Representatives0224.representative224, Representatives0224.representative225,
    Representatives0224.representative226, Representatives0224.representative227,
    Representatives0224.representative228, Representatives0224.representative229,
    Representatives0224.representative230, Representatives0224.representative231,
    Representatives0224.representative232, Representatives0224.representative233,
    Representatives0224.representative234, Representatives0224.representative235,
    Representatives0224.representative236, Representatives0224.representative237,
    Representatives0224.representative238, Representatives0224.representative239,
    Representatives0224.representative240, Representatives0224.representative241,
    Representatives0224.representative242, Representatives0224.representative243,
    Representatives0224.representative244, Representatives0224.representative245]

/-- The representative used as a default outside the stored coordinates. -/
def fallbackRepresentative : Representative block root flagsPresent :=
    Representatives0000.representative0

end EN.Certificate.ReplayFlagActions.Block199
end
end

/- EN.Certificate.ReplayFlagActions.Block199.RouteCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199



open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

/-- The flag-position images indexed by the generating action. -/
def imageTable : Fin 2 → Array ℕ := ![action0Images, action1Images]

theorem imageTable_eq (g : Fin 2) : imageTable g = (actions g).images := by
  fin_cases g <;> rfl

theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

/-- The data at page 0000 of the chunked certificate array. -/
def page0000 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0000.representative0, Representatives0000.representative1,
    Representatives0000.representative2, Representatives0000.representative3,
    Representatives0000.representative4, Representatives0000.representative5,
    Representatives0000.representative6, Representatives0000.representative7,
    Representatives0000.representative8, Representatives0000.representative9,
    Representatives0000.representative10, Representatives0000.representative11,
    Representatives0000.representative12, Representatives0000.representative13,
    Representatives0000.representative14, Representatives0000.representative15,
    Representatives0000.representative16, Representatives0000.representative17,
    Representatives0000.representative18, Representatives0000.representative19,
    Representatives0000.representative20, Representatives0000.representative21,
    Representatives0000.representative22, Representatives0000.representative23,
    Representatives0000.representative24, Representatives0000.representative25,
    Representatives0000.representative26, Representatives0000.representative27,
    Representatives0000.representative28, Representatives0000.representative29,
    Representatives0000.representative30, Representatives0000.representative31]
  coordinates := #[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0,
    9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0,
    19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26), (0, 27), (0, 28), (0,
    29), (0, 30), (0, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0032 of the chunked certificate array. -/
def page0032 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0032.representative32,
    Representatives0032.representative33, Representatives0032.representative34,
    Representatives0032.representative35, Representatives0032.representative36,
    Representatives0032.representative37, Representatives0032.representative38,
    Representatives0032.representative39, Representatives0032.representative40,
    Representatives0032.representative41, Representatives0032.representative42,
    Representatives0032.representative43, Representatives0032.representative44,
    Representatives0032.representative45, Representatives0032.representative46,
    Representatives0032.representative47, Representatives0032.representative48,
    Representatives0032.representative49, Representatives0032.representative50,
    Representatives0032.representative51, Representatives0032.representative52,
    Representatives0032.representative53, Representatives0032.representative54,
    Representatives0032.representative55, Representatives0032.representative56,
    Representatives0032.representative57, Representatives0032.representative58,
    Representatives0032.representative59, Representatives0032.representative60,
    Representatives0032.representative61, Representatives0032.representative62,
    Representatives0032.representative63]
  coordinates := #[(0, 32), (0, 33), (0, 34), (0, 35), (0, 36), (0, 37), (0, 38), (0, 39), (0,
    40), (0, 41), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1,
    9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1,
    19), (1, 20), (1, 21)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0064 of the chunked certificate array. -/
def page0064 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0064.representative64,
    Representatives0064.representative65, Representatives0064.representative66,
    Representatives0064.representative67, Representatives0064.representative68,
    Representatives0064.representative69, Representatives0064.representative70,
    Representatives0064.representative71, Representatives0064.representative72,
    Representatives0064.representative73, Representatives0064.representative74,
    Representatives0064.representative75, Representatives0064.representative76,
    Representatives0064.representative77, Representatives0064.representative78,
    Representatives0064.representative79, Representatives0064.representative80,
    Representatives0064.representative81, Representatives0064.representative82,
    Representatives0064.representative83, Representatives0064.representative84,
    Representatives0064.representative85, Representatives0064.representative86,
    Representatives0064.representative87, Representatives0064.representative88,
    Representatives0064.representative89, Representatives0064.representative90,
    Representatives0064.representative91, Representatives0064.representative92,
    Representatives0064.representative93, Representatives0064.representative94,
    Representatives0064.representative95]
  coordinates := #[(1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1,
    30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (1, 39), (1,
    40), (1, 41), (8, 0), (8, 1), (8, 2), (8, 3), (8, 8), (8, 9), (8, 10), (8, 11), (8, 13), (8,
    14), (8, 15), (8, 16)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0096 of the chunked certificate array. -/
def page0096 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0096.representative96,
    Representatives0096.representative97, Representatives0096.representative98,
    Representatives0096.representative99, Representatives0096.representative100,
    Representatives0096.representative101, Representatives0096.representative102,
    Representatives0096.representative103, Representatives0096.representative104,
    Representatives0096.representative105, Representatives0096.representative106,
    Representatives0096.representative107, Representatives0096.representative108,
    Representatives0096.representative109, Representatives0096.representative110,
    Representatives0096.representative111, Representatives0096.representative112,
    Representatives0096.representative113, Representatives0096.representative114,
    Representatives0096.representative115, Representatives0096.representative116,
    Representatives0096.representative117, Representatives0096.representative118,
    Representatives0096.representative119, Representatives0096.representative120,
    Representatives0096.representative121, Representatives0096.representative122,
    Representatives0096.representative123, Representatives0096.representative124,
    Representatives0096.representative125, Representatives0096.representative126,
    Representatives0096.representative127]
  coordinates := #[(8, 17), (8, 18), (8, 19), (8, 20), (8, 21), (8, 31), (8, 32), (8, 33), (8,
    35), (8, 36), (8, 37), (8, 38), (8, 39), (8, 41), (9, 0), (9, 1), (9, 2), (9, 3), (9, 8),
    (9, 9), (9, 10), (9, 11), (9, 13), (9, 14), (9, 15), (9, 16), (9, 17), (9, 18), (9, 19), (9,
    20), (9, 21), (9, 31)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0128 of the chunked certificate array. -/
def page0128 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0128.representative128,
    Representatives0128.representative129, Representatives0128.representative130,
    Representatives0128.representative131, Representatives0128.representative132,
    Representatives0128.representative133, Representatives0128.representative134,
    Representatives0128.representative135, Representatives0128.representative136,
    Representatives0128.representative137, Representatives0128.representative138,
    Representatives0128.representative139, Representatives0128.representative140,
    Representatives0128.representative141, Representatives0128.representative142,
    Representatives0128.representative143, Representatives0128.representative144,
    Representatives0128.representative145, Representatives0128.representative146,
    Representatives0128.representative147, Representatives0128.representative148,
    Representatives0128.representative149, Representatives0128.representative150,
    Representatives0128.representative151, Representatives0128.representative152,
    Representatives0128.representative153, Representatives0128.representative154,
    Representatives0128.representative155, Representatives0128.representative156,
    Representatives0128.representative157, Representatives0128.representative158,
    Representatives0128.representative159]
  coordinates := #[(9, 32), (9, 33), (9, 35), (9, 36), (9, 37), (9, 38), (9, 39), (9, 41), (10,
    0), (10, 1), (10, 2), (10, 3), (10, 8), (10, 9), (10, 10), (10, 11), (10, 13), (10, 14),
    (10, 15), (10, 16), (10, 17), (10, 18), (10, 19), (10, 20), (10, 21), (10, 31), (10, 32),
    (10, 33), (10, 35), (10, 36), (10, 37), (10, 38)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0160 of the chunked certificate array. -/
def page0160 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0160.representative160,
    Representatives0160.representative161, Representatives0160.representative162,
    Representatives0160.representative163, Representatives0160.representative164,
    Representatives0160.representative165, Representatives0160.representative166,
    Representatives0160.representative167, Representatives0160.representative168,
    Representatives0160.representative169, Representatives0160.representative170,
    Representatives0160.representative171, Representatives0160.representative172,
    Representatives0160.representative173, Representatives0160.representative174,
    Representatives0160.representative175, Representatives0160.representative176,
    Representatives0160.representative177, Representatives0160.representative178,
    Representatives0160.representative179, Representatives0160.representative180,
    Representatives0160.representative181, Representatives0160.representative182,
    Representatives0160.representative183, Representatives0160.representative184,
    Representatives0160.representative185, Representatives0160.representative186,
    Representatives0160.representative187, Representatives0160.representative188,
    Representatives0160.representative189, Representatives0160.representative190,
    Representatives0160.representative191]
  coordinates := #[(10, 39), (10, 41), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5),
    (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (11, 11), (11, 12), (11, 13), (11, 14), (11,
    15), (11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11,
    24), (11, 25), (11, 26), (11, 27), (11, 28), (11, 29)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0192 of the chunked certificate array. -/
def page0192 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0192.representative192,
    Representatives0192.representative193, Representatives0192.representative194,
    Representatives0192.representative195, Representatives0192.representative196,
    Representatives0192.representative197, Representatives0192.representative198,
    Representatives0192.representative199, Representatives0192.representative200,
    Representatives0192.representative201, Representatives0192.representative202,
    Representatives0192.representative203, Representatives0192.representative204,
    Representatives0192.representative205, Representatives0192.representative206,
    Representatives0192.representative207, Representatives0192.representative208,
    Representatives0192.representative209, Representatives0192.representative210,
    Representatives0192.representative211, Representatives0192.representative212,
    Representatives0192.representative213, Representatives0192.representative214,
    Representatives0192.representative215, Representatives0192.representative216,
    Representatives0192.representative217, Representatives0192.representative218,
    Representatives0192.representative219, Representatives0192.representative220,
    Representatives0192.representative221, Representatives0192.representative222,
    Representatives0192.representative223]
  coordinates := #[(11, 30), (11, 31), (11, 32), (11, 33), (11, 34), (11, 35), (11, 36), (11,
    37), (11, 38), (11, 39), (11, 40), (11, 41), (36, 0), (36, 1), (36, 2), (36, 3), (36, 8),
    (36, 9), (36, 10), (36, 11), (36, 17), (36, 18), (36, 19), (36, 20), (36, 36), (36, 37),
    (36, 38), (36, 39), (37, 0), (37, 1), (37, 2), (37, 3)]
  checked := by
    apply coordinatesOfList
    checked_rfl
/-- The data at page 0224 of the chunked certificate array. -/
def page0224 : RepresentativePage block root flagsPresent where
  representatives := #[Representatives0224.representative224,
    Representatives0224.representative225, Representatives0224.representative226,
    Representatives0224.representative227, Representatives0224.representative228,
    Representatives0224.representative229, Representatives0224.representative230,
    Representatives0224.representative231, Representatives0224.representative232,
    Representatives0224.representative233, Representatives0224.representative234,
    Representatives0224.representative235, Representatives0224.representative236,
    Representatives0224.representative237, Representatives0224.representative238,
    Representatives0224.representative239, Representatives0224.representative240,
    Representatives0224.representative241, Representatives0224.representative242,
    Representatives0224.representative243, Representatives0224.representative244,
    Representatives0224.representative245]
  coordinates := #[(37, 8), (37, 9), (37, 10), (37, 11), (37, 13), (37, 14), (37, 15), (37, 16),
    (37, 17), (37, 18), (37, 19), (37, 20), (37, 21), (37, 31), (37, 32), (37, 33), (37, 35),
    (37, 36), (37, 37), (37, 38), (37, 39), (37, 41)]
  checked := by
    apply coordinatesOfList
    checked_rfl

/-- The arrays of checked orbit representatives and their flag coordinates. -/
def representativePages : Array (RepresentativePage block root flagsPresent) :=
  #[page0000, page0032, page0064, page0096, page0128, page0160, page0192, page0224]

/-- The coordinate pair used on an out-of-bounds route lookup. -/
def fallbackCoordinates : ℕ × ℕ := (0, 0)

theorem fallbackCoordinates_eq : fallbackCoordinates = fallbackRepresentative.coordinates := rfl

end EN.Certificate.ReplayFlagActions.Block199
end
end

/- EN.Certificate.ReplayFlagActions.Block199.PackedCoordinates -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199



open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "458964950946939117068364817291050500252867148930870238623134440330066\
    7675598")
    ,
    (certificateNumeral% "470623465779710174439416515672923495019434549419451940578621847620912\
    8104260")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16)))),
      packedImage 6 (packedImages g) (indexFromSlice (0 : Fin ((42 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((42 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16)))),
      packedImage 6 (packedImages g) (indexFromSlice (1 : Fin ((42 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((42 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16)))),
      packedImage 6 (packedImages g) (indexFromSlice (2 : Fin ((42 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((42 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 42,
    packedImage 6 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g

end EN.Certificate.ReplayFlagActions.Block199
end
end

/- EN.Certificate.ReplayFlagActions.Block199.Routes000 -/
section
section
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199


open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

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


theorem RouteRow000Valid (j : Fin 42) :
    let route := (RouteRow000[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 0, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow000OK j
  unfold RouteRow000Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 0, j) hk

/-- The flag-action routes for row index 001. -/
def RouteRow001 : Array (Route 2) := doubleRoutes% "42:;43:;44:;45:;46:;47:;48:;49:;50:;51:;52:;53\
    :;54:;55:;56:;57:;58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:;76:;\
    77:;78:;79:;80:;81:;82:;83:"

/-- The route validity condition for a column of row 001. -/
abbrev RouteRow001Check (j : Fin 42) : Prop :=
  let route := (RouteRow001[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (1, 0 + j.val) = true

theorem RouteRow001OK : ∀ j : Fin 42, RouteRow001Check j :=
  Scan000325.checkRow (w := 42) RouteRow001 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (1, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow001Valid (j : Fin 42) :
    let route := (RouteRow001[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 1, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow001OK j
  unfold RouteRow001Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 1, j) hk

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "84:;85:;86:;87:;84:1;85:1;86:1;87:1;88:;89:;90\
    :;91:;91:1;92:;93:;94:;95:;96:;97:;98:;99:;100:;92:1;93:1;94:1;95:1;96:1;97:1;98:1;99:1;100:1;\
    101:;102:;103:;103:1;104:;105:;106:;107:;108:;108:1;109:"

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 42) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (8, 0 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 42, RouteRow008Check j :=
  Scan000325.checkRow (w := 42) RouteRow008 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (8, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow008Valid (j : Fin 42) :
    let route := (RouteRow008[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 8, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow008OK j
  unfold RouteRow008Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 8, j) hk

/-- The flag-action routes for row index 009. -/
def RouteRow009 : Array (Route 2) := doubleRoutes% "110:;111:;112:;113:;110:1;111:1;112:1;113:1;11\
    4:;115:;116:;117:;117:1;118:;119:;120:;121:;122:;123:;124:;125:;126:;118:1;119:1;120:1;121:1;1\
    22:1;123:1;124:1;125:1;126:1;127:;128:;129:;129:1;130:;131:;132:;133:;134:;134:1;135:"

/-- The route validity condition for a column of row 009. -/
abbrev RouteRow009Check (j : Fin 42) : Prop :=
  let route := (RouteRow009[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (9, 0 + j.val) = true

theorem RouteRow009OK : ∀ j : Fin 42, RouteRow009Check j :=
  Scan000325.checkRow (w := 42) RouteRow009 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (9, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow009Valid (j : Fin 42) :
    let route := (RouteRow009[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 9, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow009OK j
  unfold RouteRow009Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 9, j) hk

end EN.Certificate.ReplayFlagActions.Block199
end
end

section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199


open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

/-- The flag-action routes for row index 010. -/
def RouteRow010 : Array (Route 2) := doubleRoutes% "136:;137:;138:;139:;136:1;137:1;138:1;139:1;14\
    0:;141:;142:;143:;143:1;144:;145:;146:;147:;148:;149:;150:;151:;152:;144:1;145:1;146:1;147:1;1\
    48:1;149:1;150:1;151:1;152:1;153:;154:;155:;155:1;156:;157:;158:;159:;160:;160:1;161:"

/-- The route validity condition for a column of row 010. -/
abbrev RouteRow010Check (j : Fin 42) : Prop :=
  let route := (RouteRow010[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (10, 0 + j.val) = true

theorem RouteRow010OK : ∀ j : Fin 42, RouteRow010Check j :=
  Scan000325.checkRow (w := 42) RouteRow010 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (10, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow010Valid (j : Fin 42) :
    let route := (RouteRow010[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 10, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow010OK j
  unfold RouteRow010Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 10, j) hk

/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "162:;163:;164:;165:;166:;167:;168:;169:;170:;1\
    71:;172:;173:;174:;175:;176:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;188:;189:;\
    190:;191:;192:;193:;194:;195:;196:;197:;198:;199:;200:;201:;202:;203:"

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 42) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (11, 0 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 42, RouteRow011Check j :=
  Scan000325.checkRow (w := 42) RouteRow011 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (11, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow011Valid (j : Fin 42) :
    let route := (RouteRow011[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 11, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow011OK j
  unfold RouteRow011Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 11, j) hk

/-- The flag-action routes for row index 036. -/
def RouteRow036 : Array (Route 2) := doubleRoutes% "204:;205:;206:;207:;204:1;205:1;206:1;207:\
    1;208:;209:;210:;211:;211:1;204:100;206:100;207:100;205:100;212:;213:;214:;215:;213:100;20\
    4:00;206:00;207:00;205:00;212:1;213:1;214:1;215:1;213:00;208:00;210:00;211:100;211:00;209:\
    00;216:;217:;218:;219:;219:1;217:00"

/-- The route validity condition for a column of row 036. -/
abbrev RouteRow036Check (j : Fin 42) : Prop :=
  let route := (RouteRow036[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (36, 0 + j.val) = true

theorem RouteRow036OK : ∀ j : Fin 42, RouteRow036Check j :=
  Scan000325.checkRow (w := 42) RouteRow036 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (36, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow036Valid (j : Fin 42) :
    let route := (RouteRow036[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 36, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow036OK j
  unfold RouteRow036Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 36, j) hk

/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "220:;221:;222:;223:;220:1;221:1;222:1;223:1;22\
    4:;225:;226:;227:;227:1;228:;229:;230:;231:;232:;233:;234:;235:;236:;228:1;229:1;230:1;231:1;2\
    32:1;233:1;234:1;235:1;236:1;237:;238:;239:;239:1;240:;241:;242:;243:;244:;244:1;245:"

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 42) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (37, 0 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 42, RouteRow037Check j :=
  Scan000325.checkRow (w := 42) RouteRow037 (fun j route =>
    packedRouteOK 42 6 32 packedImages representativePages fallbackCoordinates route
    (37, 0 + j)) (by decide +kernel) (by decide +kernel)


theorem RouteRow037Valid (j : Fin 42) :
    let route := (RouteRow037[j.val]?).getD default
    gluing (present := flagsPresent) (blockIndex 37, j) =
      some (pagedRepresentative 32 representativePages fallbackRepresentative route).keys := by
  have hk := RouteRow037OK j
  unfold RouteRow037Check at hk
  rw [Nat.zero_add, fallbackCoordinates_eq] at hk
  exact packedRoute_sound actions imageTable imageTable_eq 6 packedImages packedImages_eq 32
    representativePages
    fallbackRepresentative _ (blockIndex 37, j) hk

end EN.Certificate.ReplayFlagActions.Block199
end
end
end
end

/- EN.Certificate.ReplayFlagActions.Block199.Rows -/
section
noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block199



open EN.Certificate.ReplayGluingRows.Block199 VerifiedFlagAction

/-- The base positions and action digits for all row routes. -/
def firstRoutes : Array (Fin 8 × List (Fin 2)) := #[(0, []), (1, []), (0, [1, 0]), (1, [1, 0]),
    (0, [1]), (1, [1]), (0, [0]), (1, [0]), (2, []), (3, []), (4, []), (5, []), (5, [1]), (0, [
    1, 0, 0]), (0, [0, 0, 0]), (1, [0, 0, 0]), (1, [1, 0, 0]), (4, [1, 0]), (5, [1, 0]), (2, [1,
    0]), (3, [1, 0]), (5, [0, 0, 0]), (0, [0, 0]), (0, [0, 1]), (1, [0, 1]), (1, [0, 0]), (4, [0
    ]), (5, [0]), (2, [0]), (3, [0]), (5, [0, 1]), (2, [0, 0]), (4, [0, 0]), (5, [1, 0, 0]), (5,
    [0, 0]), (3, [0, 0]), (6, []), (7, []), (6, [0]), (7, [1, 0]), (7, [0]), (7, [0, 0])]

/-- The base row and action digits for the route of the selected flag. -/
def firstRoute (i : Fin 42) : Fin 8 × List (Fin 2) :=
  firstRoutes[i.val]!

/-- The base flag positions from which row routes begin. -/
def bases : Fin 8 → Fin 42 := ![blockIndex 0, blockIndex 1, blockIndex 8, blockIndex 9,
    blockIndex 10, blockIndex 11, blockIndex 36, blockIndex 37]

/-- The validity condition for the first step of the route at this flag. -/
abbrev firstOK (i : Fin 42) : Prop :=
  (run actions (firstRoute i).2 (i, i)).1.val = (bases (firstRoute i).1).val

theorem firstPart0 : ∀ i : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
    firstOK (indexFromSlice (0 : Fin ((42 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart1 : ∀ i : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
    firstOK (indexFromSlice (1 : Fin ((42 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel
theorem firstPart2 : ∀ i : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
    firstOK (indexFromSlice (2 : Fin ((42 + 15) / 16)) i) := by
  unfold firstOK
  decide +kernel

theorem firstAll : ∀ i : Fin 42, firstOK i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact firstPart0
  · exact firstPart1
  · exact firstPart2

/-- The cell routes for the selected base flag positions. -/
def routeRows : Fin 8 → Array (Route 2) := ![RouteRow000, RouteRow001, RouteRow008, RouteRow009,
    RouteRow010, RouteRow011, RouteRow036, RouteRow037]

/-- The output serialization keys for a flag-pair cell on a base row. -/
def rowKeys (a : Fin 8) (j : Fin 42) : List PatternKey :=
  (pagedRepresentative 32 representativePages fallbackRepresentative
    ((routeRows a)[j.val]?.getD default)).keys

theorem rowKeys_eq (a : Fin 8) (j : Fin 42) :
    gluing (present := flagsPresent) (bases a, j) = some (rowKeys a j) := by
  fin_cases a
  · exact RouteRow000Valid j
  · exact RouteRow001Valid j
  · exact RouteRow008Valid j
  · exact RouteRow009Valid j
  · exact RouteRow010Valid j
  · exact RouteRow011Valid j
  · exact RouteRow036Valid j
  · exact RouteRow037Valid j

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 42) : List PatternKey :=
  rowKeys (firstRoute i).1 (run actions (firstRoute i).2 (j, j)).2

theorem keys_eq (i j : Fin 42) (_h : i ≤ j) :
    gluing (present := flagsPresent) (i, j) = some (keys i j) :=
  gluing_of_row actions (firstRoute i).2 i (bases (firstRoute i).1)
    (Fin.ext (firstAll i)) (rowKeys (firstRoute i).1) (rowKeys_eq (firstRoute i).1) j

end EN.Certificate.ReplayFlagActions.Block199
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block199 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block199



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block199.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block199.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
    EN.Certificate.ReplayFlagActions.Block199.keys i j

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (EN.Certificate.ReplayGluingRows.Block199.flagsPresent i)

theorem keys_eq (i j : Fin block.flags.size) (h : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) :=
  EN.Certificate.ReplayFlagActions.Block199.keys_eq i j h


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block199.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block199.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block199.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block199.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block199
end
end
