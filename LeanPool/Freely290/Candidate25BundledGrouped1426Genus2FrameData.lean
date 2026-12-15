/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily

/-! # Candidate 25 bundled grouped 1426 genus 2 frame data

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart0 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![0, -1426, 1426], ![713, 1426, 1426], ![713, 0, 0]],
![![0, 1426, -1426], ![713, -713, -1426], ![713, 713, 0]],
![![62, -1736, -2294], ![1116, 124, 62], ![186, -930, 248]],
![![62, 1798, 2294], ![1116, 992, -62], ![186, 1116, -248]],
![![992, -1178, 62], ![-744, -1612, 310], ![-186, -1116, -992]],
![![992, 2170, -62], ![-744, 868, -310], ![-186, 930, 992]],
![![124, -1519, 1240], ![124, -1519, -1612], ![682, -155, -310]],
![![124, 1643, -1240], ![124, 1643, 1612], ![682, 837, 310]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart1 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![992, -899, 620], ![-744, -1643, 248], ![-62, -1147, -930]],
![![992, 1891, -620], ![-744, 899, -248], ![-62, 1085, 930]],
![![1240, -31, -1364], ![-496, -1271, -1736], ![-62, 465, -930]],
![![1240, 1271, 1364], ![-496, 775, 1736], ![-62, -527, 930]],
![![62, -620, -2542], ![-372, -1984, -434], ![496, -682, -372]],
![![806, 1612, -1178], ![-496, -992, -1798], ![-496, 434, -372]],
![![62, 682, 2542], ![-372, 1612, 434], ![496, 1178, 372]],
![![806, -806, 1178], ![-496, 496, 1798], ![-496, -930, 372]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart2 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![558, -1984, -806], ![124, -124, -1922], ![-496, -930, -868]],
![![558, 2542, 806], ![124, 248, 1922], ![-496, 434, 868]],
![![186, -2108, -1798], ![-496, -1271, 992], ![434, -403, 558]],
![![186, 2294, 1798], ![-496, 775, -992], ![434, 837, -558]],
![![496, 2387, 1612], ![744, -341, 992], ![-186, -93, 1178]],
![![496, -1891, -1612], ![744, 1085, -992], ![-186, -93, -1178]],
![![868, -1147, -1736], ![-620, -403, -1612], ![-434, -1209, -558]],
![![868, 2015, 1736], ![-620, -217, 1612], ![-434, 775, 558]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart3 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![1426, 92, -230], ![0, -920, -1978], ![0, -1242, -460]],
![![782, -230, -2162], ![-828, -92, -1150], ![-368, -1150, -828]],
![![782, 1012, 2162], ![-828, -736, 1150], ![-368, 782, 828]],
![![322, -1702, 782], ![736, -529, -1472], ![-230, -1127, -966]],
![![322, 2024, -782], ![736, 1265, 1472], ![-230, 897, 966]],
![![644, -299, 1840], ![276, 1909, 1196], ![-414, 345, 1058]],
![![644, 943, -1840], ![276, -1633, -1196], ![-414, -759, -1058]],
![![598, 92, -2254], ![644, 1909, 644], ![-230, 897, -230]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart4 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![598, 506, 2254], ![644, -1265, -644], ![-230, -1127, 230]],
![![552, -1817, 92], ![-368, 23, 1840], ![-598, -943, 138]],
![![552, 2369, -92], ![-368, -391, -1840], ![-598, 345, -138]],
![![1242, 184, 1058], ![-184, -1955, -368], ![-230, -483, 966]],
![![1242, 1058, -1058], ![-184, 1771, 368], ![-230, 253, -966]],
![![920, -575, 1196], ![-736, -1679, 184], ![-322, 23, 1150]],
![![920, 1495, -1196], ![-736, 943, -184], ![-322, -345, -1150]],
![![230, -2300, -874], ![552, 184, 1610], ![-368, -598, 828]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart5 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![184, -874, -2530], ![-1104, -460, -506], ![-414, -1242, -368]],
![![92, -1541, -2392], ![92, -1541, 460], ![-598, -1035, -138]],
![![230, 2530, 874], ![552, 368, -1610], ![-368, 230, -828]],
![![184, 1058, 2530], ![-1104, -644, 506], ![-414, 828, 368]],
![![92, 1633, 2392], ![92, 1633, -460], ![-598, 437, 138]],
![![92, 1978, 2162], ![-276, 1196, -782], ![-690, 138, 184]],
![![92, -1886, -2162], ![-276, -1472, 782], ![-690, -828, -184]],
![![138, 2162, 1978], ![644, -368, 1150], ![736, 598, 92]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart6 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![138, -2024, -1978], ![644, 1012, -1150], ![736, 138, -92]],
![![142, 2276, 1810], ![296, 1099, -1208], ![-512, 450, -300]],
![![142, -2134, -1810], ![296, -803, 1208], ![-512, -962, 300]],
![![52, -841, -2552], ![804, -937, -188], ![-210, -1293, -334]],
![![52, 893, 2552], ![804, 1741, 188], ![-210, 1083, 334]],
![![246, -26, -2410], ![-1000, 268, -278], ![-10, 1172, 40]],
![![246, 272, 2410], ![-1000, -1268, 278], ![-10, -1182, -40]],
![![496, -1243, -2260], ![744, -611, 704], ![-186, -1233, -38]]]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames part
7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2FramesPart7 : Array (Matrix (Fin 3) (Fin 3) ℤ) := #[
![![498, 2072, 2038], ![544, 1244, -998], ![-320, 862, -84]],
![![498, -1574, -2038], ![544, -700, 998], ![-320, -1182, 84]],
![![496, 1739, 2260], ![744, 1355, -704], ![-186, 1047, 38]],
![![938, -380, -1958], ![444, 1912, 110], ![-224, 410, -852]],
![![938, 1318, 1958], ![444, -1468, -110], ![-224, -634, 852]],
![![202, -2086, -1814], ![1056, 863, -560], ![594, -183, 398]],
![![202, 2288, 1814], ![1056, 193, 560], ![594, 777, -398]]]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 frames
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Frames (i : Fin 63) : Matrix (Fin 3) (Fin 3) ℤ :=
  let rows := match i.val/8 with
    | 0 => candidate25BundledGrouped1426Genus2FramesPart0
    | 1 => candidate25BundledGrouped1426Genus2FramesPart1
    | 2 => candidate25BundledGrouped1426Genus2FramesPart2
    | 3 => candidate25BundledGrouped1426Genus2FramesPart3
    | 4 => candidate25BundledGrouped1426Genus2FramesPart4
    | 5 => candidate25BundledGrouped1426Genus2FramesPart5
    | 6 => candidate25BundledGrouped1426Genus2FramesPart6
    | 7 => candidate25BundledGrouped1426Genus2FramesPart7
    | _ => #[]
  rows.getD (i.val%8) 0

end Freely290
