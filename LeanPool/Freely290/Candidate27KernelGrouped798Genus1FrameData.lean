/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 798 genus 1 frame data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames part 0
genus certificate.
-/
def candidate27KernelGrouped798Genus1FramesPart0 : Array (Matrix (Fin 3) (Fin 3) ℤ) :=
  #[![![0, -798, -798], ![798, 266, 266], ![0, 266, -532]],
    ![![0, -798, -798], ![399, -399, 798], ![-399, -399, 0]],
    ![![399, 798, -798], ![665, -266, 266], ![-133, -266, -532]],
    ![![684, -684, 798], ![-114, 114, 798], ![-342, -456, 0]],
    ![![912, 342, -342], ![342, -570, 570], ![-114, -342, -456]],
    ![![1026, 684, 798], ![114, 342, -798], ![-114, 456, 0]],
    ![![684, 1026, -114], ![-114, -171, -912], ![-342, 285, -342]],
    ![![912, 114, 1254], ![342, 741, -228], ![-114, 285, 342]],
    ![![228, -1026, 38], ![114, -114, 950], ![-456, -342, -76]],
    ![![950, 684, -114], ![38, 570, 570], ![-190, 342, -456]],
    ![![228, 1140, 190], ![-342, -114, 646], ![-456, 114, -380]],
    ![![114, 912, 722], ![741, 342, 38], ![285, -114, 608]],
    ![![1026, -171, 228], ![114, -285, 912], ![-114, -513, -114]],
    ![![608, -684, -114], ![-247, -570, 570], ![-361, -342, -456]],
    ![![684, -684, 114], ![-627, -570, -570], ![-57, -342, 456]],
    ![![342, 912, -722], ![-570, 342, -38], ![-342, -114, -608]]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames part 1
genus certificate.
-/
def candidate27KernelGrouped798Genus1FramesPart1 : Array (Matrix (Fin 3) (Fin 3) ℤ) :=
  #[![![756, -546, 966], ![-546, -714, -210], ![-126, -42, 504]],
    ![![42, 1092, -462], ![210, -126, -714], ![-462, -42, -504]],
    ![![630, 588, 1218], ![294, -630, 462], ![-294, -168, 336]],
    ![![924, 840, 42], ![210, -462, -462], ![-168, 210, -588]],
    ![![924, -378, 882], ![-294, -714, -462], ![-168, -294, 420]],
    ![![336, -588, 1218], ![-714, -546, -294], ![-210, 168, 336]],
    ![![756, 924, -210], ![-546, 441, -336], ![-126, -21, -630]],
    ![![336, -378, -882], ![14, -714, 462], ![-448, -294, -420]],
    ![![42, 756, 882], ![-518, -546, 294], ![-434, 168, -336]],
    ![![42, -1071, 504], ![210, 231, 924], ![-462, -189, 42]],
    ![![630, -273, -588], ![294, 777, -168], ![-294, 21, -630]],
    ![![672, 630, -630], ![-518, 462, -462], ![-224, -210, -588]],
    ![![182, -588, 1218], ![14, 630, 462], ![518, 168, 336]],
    ![![171, -1026, 570], ![285, -114, -646], ![513, 114, 380]],
    ![![336, 546, 1218], ![14, 721, -448], ![-448, 70, -28]],
    ![![196, 980, 658], ![406, 434, -518], ![490, 56, 448]]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames part 2
genus certificate.
-/
def candidate27KernelGrouped798Genus1FramesPart2 : Array (Matrix (Fin 3) (Fin 3) ℤ) :=
  #[![![96, 480, 1158], ![-186, 666, -498], ![-498, -96, -72]],
    ![![678, 960, 750], ![150, -402, 858], ![-318, 150, 192]],
    ![![63, 1134, -42], ![273, 126, -714], ![-441, 42, -504]],
    ![![672, -294, 1302], ![406, 770, 238], ![-224, 98, 364]],
    ![![91, 1134, 42], ![749, 126, 714], ![-105, 42, 504]],
    ![![96, -654, 1158], ![-186, -678, -498], ![480, -78, 204]],
    ![![525, 378, -882], ![371, 714, 462], ![-301, 294, -420]],
    ![![357, -630, -630], ![-749, -462, -462], ![-119, 210, -588]],
    ![![678, -621, -72], ![150, 477, -708], ![-318, -309, -510]],
    ![![1113, 378, 882], ![63, 714, -462], ![-21, 294, 420]],
    ![![504, -840, 42], ![441, 462, -462], ![-273, -210, -588]],
    ![![336, 756, -882], ![-714, 189, -420], ![-210, -273, -546]],
    ![![96, 702, -1062], ![-186, 585, 312], ![480, 318, 276]],
    ![![96, -432, -1062], ![-186, -759, 312], ![-498, -153, -426]],
    ![![42, -735, -840], ![-518, 287, -812], ![-434, -385, -98]],
    ![![429, -774, -306], ![291, -246, 942], ![-363, -450, -48]]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames part 3
genus certificate.
-/
def candidate27KernelGrouped798Genus1FramesPart3 : Array (Matrix (Fin 3) (Fin 3) ℤ) :=
  #[![![36, 1056, -582], ![-642, 54, 138], ![-366, -96, -600]],
    ![![633, -774, 306], ![-337, -246, -942], ![-331, -450, 48]],
    ![![36, -1038, 618], ![-642, -375, -780], ![-366, -87, 234]],
    ![![196, -882, -462], ![406, -231, 924], ![490, 189, 42]],
    ![![417, 90, -990], ![-705, 66, -726], ![-177, -486, -240]],
    ![![178, -871, 928], ![-422, 191, 436], ![-446, -373, -254]],
    ![![178, 960, -750], ![-422, -402, -858], ![-446, 150, -192]],
    ![![1077, 90, 990], ![-221, 66, 726], ![-17, -486, 240]],
    ![![676, -316, -482], ![-26, 626, -626], ![-344, -250, -548]],
    ![![676, 654, 1158], ![-26, -639, 600], ![-344, 78, 204]],
    ![![366, -816, 942], ![-258, 222, 618], ![-438, -384, -120]],
    ![![366, 999, -576], ![-258, -351, -876], ![-438, 165, -318]],
    ![![306, -576, -750], ![738, 66, 726], ![-66, -486, 240]],
    ![![390, 1152, -18], ![734, -54, 138], ![-34, 96, -600]],
    ![![390, -957, 408], ![734, 421, 596], ![-34, -113, 566]],
    ![![806, -576, 750], ![254, 66, -726], ![-226, -486, -240]]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames part 4
genus certificate.
-/
def candidate27KernelGrouped798Genus1FramesPart4 : Array (Matrix (Fin 3) (Fin 3) ℤ) :=
  #[![![704, -312, -438], ![-622, -477, -708], ![-22, 309, -510]],
    ![![704, 664, 1142], ![-622, 166, 86], ![-22, -320, 488]]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped798Genus1Frames (i : Fin 66) : Matrix (Fin 3) (Fin 3) ℤ :=
  let block :=
    match i.val / 16 with
    | 0 => candidate27KernelGrouped798Genus1FramesPart0
    | 1 => candidate27KernelGrouped798Genus1FramesPart1
    | 2 => candidate27KernelGrouped798Genus1FramesPart2
    | 3 => candidate27KernelGrouped798Genus1FramesPart3
    | 4 => candidate27KernelGrouped798Genus1FramesPart4
    | _ => #[]
  block.getD (i.val % 16) 0
/-- The residue or lattice data checked by the candidate 27 kernel grouped 798 genus 1 gram test
genus certificate.
-/
def candidate27KernelGrouped798Genus1GramTest (i : Fin 66) : Bool :=
  scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
    (detSeventyFourFamilySources 1) (candidate27KernelGrouped798Genus1Frames i) 798

end Freely290
