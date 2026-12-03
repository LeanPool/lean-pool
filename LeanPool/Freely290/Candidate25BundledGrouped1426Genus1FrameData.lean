/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily

/-! # Candidate 25 bundled grouped 1426 genus 1 frame data

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart0 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![186, -806, 3596], ![-496, 248, 2294], ![434, 496, 1736]],
![![992, 806, 3596], ![-744, -248, 2294], ![-62, -496, 1736]],
![![186, 992, -3410], ![-496, -744, -2790], ![434, -62, -1302]],
![![992, 186, -2604], ![-744, -496, -3038], ![-62, 434, -1798]],
![![806, -186, -2604], ![-248, 496, -3038], ![-496, -434, -1798]],
![![806, 992, 3410], ![-248, -744, 2790], ![-496, -62, 1302]],
![![62, -1240, 62], ![1116, 496, -310], ![496, 62, 1922]],
![![124, 682, 3844], ![124, -744, 2418], ![682, 186, 1178]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart1 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![558, 682, -3844], ![-868, -744, -2418], ![-496, 186, -1178]],
![![868, 1302, -1860], ![-620, 496, 310], ![-434, 62, -1922]],
![![62, 1302, 0], ![1116, 620, 1426], ![496, 434, -1426]],
![![124, -558, -3720], ![124, 868, -2294], ![682, 496, -496]],
![![558, -124, 4402], ![-868, -124, 1550], ![-496, -682, 682]],
![![868, -434, 2728], ![-620, -1116, -930], ![-434, -496, 1488]],
![![1240, -62, 1240], ![-496, -1116, 930], ![-62, -496, -1488]],
![![496, -558, 3720], ![744, -124, -1550], ![-186, -682, -682]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart2 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![496, 1054, -3224], ![744, 868, 2294], ![-186, 496, 496]],
![![1240, 1302, 0], ![-496, 620, -1426], ![-62, 434, 1426]],
![![62, -1116, 2418], ![527, -217, -2263], ![-403, -589, -1457]],
![![62, 1178, -2356], ![527, 744, 2790], ![-403, 186, 1054]],
![![62, 1178, -2356], ![1116, 527, -341], ![186, -31, -2077]],
![![527, -465, -2883], ![-217, 527, -3007], ![-589, -403, -1643]],
![![527, 992, 3410], ![-217, -744, 2790], ![-589, -186, 1054]],
![![62, -1116, 2418], ![1116, 589, 1457], ![186, 217, 2263]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart3 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![1178, 62, -1240], ![527, 1116, -930], ![-31, 186, -2294]],
![![1178, 1116, 2418], ![527, -589, 1457], ![-31, -217, 2263]],
![![992, 527, 3875], ![-744, -217, 2263], ![-186, -589, 1457]],
![![992, 465, -2883], ![-744, -527, -3007], ![-186, 403, -1643]],
![![1116, -62, -1240], ![-589, -1116, -930], ![-217, -186, -2294]],
![![1116, 1178, 2356], ![-589, 527, 341], ![-217, -31, 2077]],
![![1426, 598, 1840], ![0, 644, 2530], ![0, -230, 2254]],
![![598, 1426, 1012], ![644, 0, 3174], ![-230, 0, 2024]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart4 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![598, -828, -414], ![644, 644, -2530], ![-230, -230, -2254]],
![![92, 1242, -1932], ![92, -184, -3358], ![-598, -230, -1702]],
![![230, 552, -4278], ![-1104, -368, -1426], ![-368, -598, -1426]],
![![92, -1150, 2024], ![92, 276, 3450], ![-598, -368, 1104]],
![![230, -322, 4508], ![-1104, -736, 322], ![-368, 230, 1058]],
![![322, 552, 4278], ![736, -368, 1426], ![-230, -598, 1426]],
![![782, 1472, 230], ![276, 184, -3358], ![-368, 230, -1702]],
![![322, -230, -3956], ![736, 1104, -690], ![-230, 368, -1656]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
5 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart5 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![782, -690, 552], ![276, 92, 3634], ![-368, -598, 1334]],
![![552, 322, 4508], ![-368, 736, 322], ![-598, -230, 1058]],
![![1242, 1150, 2024], ![-184, -276, 3450], ![-230, 368, 1104]],
![![552, 230, -3956], ![-368, -1104, -690], ![-598, -368, -1656]],
![![1242, 92, -782], ![-184, 92, -3634], ![-230, -598, -1334]],
![![138, 1058, -3128], ![460, -276, -2346], ![736, 414, -46]],
![![138, -920, 3266], ![460, 736, 2806], ![736, 322, 782]],
![![644, -598, -1840], ![276, -460, 3082], ![-414, -736, 368]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
6 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart6 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![920, -138, -2208], ![-736, -460, -3082], ![-322, -736, -368]],
![![644, 1242, 2484], ![276, 736, -2806], ![-414, 322, -782]],
![![920, 1058, 3128], ![-736, -276, 2346], ![-322, 414, 46]],
![![1357, 184, 598], ![-299, -1104, 690], ![-23, -414, -1702]],
![![1357, 1173, 759], ![-299, 805, -989], ![-23, 391, 1679]],
![![184, 1357, -575], ![-1104, -299, -115], ![-414, -23, -2093]],
![![184, -1173, 759], ![-1104, -805, -989], ![-414, -391, 1679]],
![![782, 1380, -1518], ![-805, 299, -115], ![-391, 23, -2093]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
7 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart7 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![782, -598, 2300], ![-805, -1104, -690], ![-391, -414, 1702]],
![![92, -1035, 2829], ![-276, 253, 2921], ![-690, -437, 529]],
![![598, -782, -920], ![253, -276, 3450], ![-437, -690, 782]],
![![598, 1380, 1518], ![253, 529, -3197], ![-437, 253, -1219]],
![![92, 1127, -2737], ![-276, -529, -3197], ![-690, -253, -1219]],
![![1127, 92, -1702], ![-529, -276, -3450], ![-253, -690, -782]],
![![1127, 1035, 2829], ![-529, -253, 2921], ![-253, 437, 529]],
![![28, -1134, -1608], ![-277, 167, -3547], ![538, 314, -1358]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
8 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart8 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![28, 1162, 1636], ![-277, -444, 3270], ![538, 224, 1896]],
![![142, -834, 3576], ![296, 752, 2654], ![-512, -106, 1306]],
![![142, 976, -3434], ![296, -456, -2358], ![-512, -406, -1818]],
![![1378, 496, -722], ![20, 744, -2670], ![-74, -186, -2242]],
![![1378, 882, 2100], ![20, -724, 2690], ![-74, 112, 2168]],
![![52, -1250, 484], ![804, 308, 2986], ![-210, -272, 2104]],
![![652, -818, 520], ![771, 544, 2942], ![-118, -320, 2128]],
![![652, 1470, 132], ![771, 227, -2171], ![-118, 202, -2246]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
9 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart9 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![52, 1302, -432], ![804, 496, -2182], ![-210, 62, -2314]],
![![1268, 770, 2876], ![-76, 948, 174], ![-202, 118, 1926]],
![![1268, 498, -1608], ![-76, -1024, -250], ![-202, -320, -2128]],
![![246, 1328, 1030], ![-1000, -361, 1175], ![-10, -25, 2329]],
![![806, -202, -2560], ![-248, -1056, 1230], ![-496, -594, -1358]],
![![806, 1008, 3366], ![-248, 808, -1478], ![-496, 98, 862]],
![![246, -1082, -784], ![-1000, -639, -2175], ![-10, 15, -2339]],
![![728, -654, -888], ![752, 296, 3110], ![-106, -512, 1712]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
10 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart10 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![728, 1382, 1616], ![752, 456, -2358], ![-106, 406, -1818]],
![![496, 1378, -1604], ![744, 20, -1946], ![-186, -74, -2354]],
![![978, -262, 2860], ![308, 804, 2490], ![-272, -210, 2042]],
![![978, 1240, -1882], ![308, -496, -2182], ![-272, -62, -2314]],
![![498, -770, 2876], ![544, 771, 2715], ![-320, -118, 1926]],
![![770, 1452, -750], ![724, -20, -1946], ![-112, 74, -2354]],
![![770, -682, 1520], ![724, 744, 2670], ![-112, -186, 2242]],
![![498, 1268, -2378], ![544, -227, -2171], ![-320, -202, -2246]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
11 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart11 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![496, -882, 2100], ![744, 724, 2690], ![-186, -112, 2168]],
![![976, 142, -2600], ![-153, -1064, 542], ![-406, -512, -1712]],
![![976, 834, 3576], ![-153, 911, -695], ![-406, 106, 1306]],
![![1082, -246, 2112], ![639, 1000, 1814], ![-15, 10, 2314]],
![![1082, 1328, -1030], ![639, -361, -1175], ![-15, -25, -2329]],
![![938, -510, 1188], ![444, 277, -3103], ![-224, -538, -1582]],
![![938, 1448, -250], ![444, 167, 3547], ![-224, 314, 1358]],
![![1134, -28, 2770], ![-167, 277, 3103], ![-314, -538, 1582]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
12 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart12 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![1134, 1162, -1636], ![-167, -444, -3270], ![-314, 224, -1896]],
![![1240, 262, 2860], ![-496, -804, 2490], ![-62, 210, 2042]],
![![1240, 978, -1620], ![-496, 308, -2986], ![-62, -272, -2104]],
![![1328, 246, 2112], ![-361, -1000, 1814], ![-25, -10, 2314]],
![![1328, 1082, -784], ![-361, 639, -2175], ![-25, -15, -2339]],
![![910, -392, -1202], ![-808, -1056, -1230], ![-98, -594, 1358]],
![![910, 1302, 2112], ![-808, 248, 422], ![-98, 496, -1456]],
![![202, -806, 3568], ![1056, 248, -422], ![594, 496, 1456]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames part
13 genus certificate.
-/
def candidate25BundledGrouped1426Genus1FramesPart13 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![202, 1008, -3366], ![1056, 808, 1478], ![594, 98, -862]]]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 frames
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Frames (i : Fin 105) : Matrix (Fin 3) (Fin 3) ℤ :=
  let rows := match i.val/8 with
    | 0 => candidate25BundledGrouped1426Genus1FramesPart0
    | 1 => candidate25BundledGrouped1426Genus1FramesPart1
    | 2 => candidate25BundledGrouped1426Genus1FramesPart2
    | 3 => candidate25BundledGrouped1426Genus1FramesPart3
    | 4 => candidate25BundledGrouped1426Genus1FramesPart4
    | 5 => candidate25BundledGrouped1426Genus1FramesPart5
    | 6 => candidate25BundledGrouped1426Genus1FramesPart6
    | 7 => candidate25BundledGrouped1426Genus1FramesPart7
    | 8 => candidate25BundledGrouped1426Genus1FramesPart8
    | 9 => candidate25BundledGrouped1426Genus1FramesPart9
    | 10 => candidate25BundledGrouped1426Genus1FramesPart10
    | 11 => candidate25BundledGrouped1426Genus1FramesPart11
    | 12 => candidate25BundledGrouped1426Genus1FramesPart12
    | 13 => candidate25BundledGrouped1426Genus1FramesPart13
    | _ => #[]
  rows.getD (i.val%8) 0

end Freely290
