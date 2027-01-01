/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension
public import LeanPool.ErdosNesetril.Certificate.ReplayGraph.Masks7Part00

/-! Check vertex fingerprints used in the seven-vertex minimum-mask search. -/

@[expose] public section

/- EN.Certificate.ReplayMin.Minimum7Fingerprints21 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

/-- The active mask representatives in chunk 84. -/
def maskPiece84 : List (ActiveMask 5) := [384701, 384703, 384763, 384764, 384765, 384767,
    384957, 384958, 384959, 385022, 385023, 393149]
/-- The canonical mask fingerprints in chunk 84. -/
def fingerprintPiece84 : List Nat := [56095722283556633229, 68806593124323451441,
    59480186950438819616, 66730877534488939038, 52121634237829673548, 54871328947642644809,
    49584564534280011743, 58997012015539315856, 58066872606788327595, 40887929538786526356,
    60859246229065735738, 59208759173200135654]

theorem fpMatches84 : maskPiece84.map maskFingerprint = fingerprintPiece84 := by
  decide +kernel

/-- The active mask representatives in chunk 85. -/
def maskPiece85 : List (ActiveMask 5) := [393151, 393215, 425917, 425919, 425983, 452606,
    452607, 454463, 454524, 454525, 454527, 454654]
/-- The canonical mask fingerprints in chunk 85. -/
def fingerprintPiece85 : List Nat := [54381409280914508593, 77443938794708092403,
    67885785652177387011, 68643786376693891637, 80381932930591923959, 73525429390230262987,
    82172363120613920881, 77474473000098340573, 72819261792047197147, 63862688503424572269,
    65512044712890215031, 51406276034708423381]

theorem fpMatches85 : maskPiece85.map maskFingerprint = fingerprintPiece85 := by
  decide +kernel

/-- The active mask representatives in chunk 86. -/
def maskPiece86 : List (ActiveMask 5) := [454655, 458685, 458687, 458751, 522111, 522238,
    522239, 524287, 1015743, 1015807, 1048575, 2097151]
/-- The canonical mask fingerprints in chunk 86. -/
def fingerprintPiece86 : List Nat := [67204079834820294675, 52297631519657561517,
    50049777245588565479, 68938793869214811201, 61495229102292532469, 36341379870847888619,
    59290053740687973313, 81270283187828593463, 31087670598193391917, 57127557291547851039,
    82198999562202845617, 106301997410158375651]

theorem fpMatches86 : maskPiece86.map maskFingerprint = fingerprintPiece86 := by
  decide +kernel

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head00 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck0 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [0]) ReplayGraph.Masks7.witnesses0 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [0]
    ReplayGraph.Masks7.witnesses0 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck1 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [1]) ReplayGraph.Masks7.witnesses1 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [1]
    ReplayGraph.Masks7.witnesses1 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck2 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [3]) ReplayGraph.Masks7.witnesses2 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [3]
    ReplayGraph.Masks7.witnesses2 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck3 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [7]) ReplayGraph.Masks7.witnesses3 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [7]
    ReplayGraph.Masks7.witnesses3 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck4 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [15]) ReplayGraph.Masks7.witnesses4 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [15]
    ReplayGraph.Masks7.witnesses4 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck5 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [31]) ReplayGraph.Masks7.witnesses5 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [31]
    ReplayGraph.Masks7.witnesses5 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck6 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [35]) ReplayGraph.Masks7.witnesses6 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [35]
    ReplayGraph.Masks7.witnesses6 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck7 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [36]) ReplayGraph.Masks7.witnesses7 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [36]
    ReplayGraph.Masks7.witnesses7 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end

/- EN.Certificate.ReplayMin.Minimum7Head01 -/
section
namespace EN.Certificate.ReplayMin.Minimum7

theorem headCheck8 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [37]) ReplayGraph.Masks7.witnesses8 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [37]
    ReplayGraph.Masks7.witnesses8 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck9 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [39]) ReplayGraph.Masks7.witnesses9 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [39]
    ReplayGraph.Masks7.witnesses9 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck10 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [44]) ReplayGraph.Masks7.witnesses10 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [44]
    ReplayGraph.Masks7.witnesses10 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck11 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [45]) ReplayGraph.Masks7.witnesses11 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [45]
    ReplayGraph.Masks7.witnesses11 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck12 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [47]) ReplayGraph.Masks7.witnesses12 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [47]
    ReplayGraph.Masks7.witnesses12 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck13 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [60]) ReplayGraph.Masks7.witnesses13 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [60]
    ReplayGraph.Masks7.witnesses13 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck14 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [61]) ReplayGraph.Masks7.witnesses14 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [61]
    ReplayGraph.Masks7.witnesses14 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

theorem headCheck15 : maskHeadBoundOK (n := 4) (by decide) ReplayGraph.Masks7.masks
    (extensionMasks (n := 4) (by decide) [63]) ReplayGraph.Masks7.witnesses15 = true :=
  (headBound_direct (n := 4) (by decide) ReplayGraph.Masks7.masks [63]
    ReplayGraph.Masks7.witnesses15 _ ReplayGraph.Masks7.lookupMask_eq).trans
    (by decide +kernel)

end EN.Certificate.ReplayMin.Minimum7
end
