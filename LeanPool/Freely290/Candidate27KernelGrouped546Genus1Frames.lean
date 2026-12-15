/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 546 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate27KernelGrouped546Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -546, -546], ![546, 182, 182], ![0, 182, -364]],
    ![![0, -546, -546], ![273, -273, 546], ![-273, -273, 0]],
    ![![624, 234, -234], ![234, -390, 390], ![-78, -234, -312]],
    ![![702, 468, 546], ![78, 234, -546], ![-78, 312, 0]],
    ![![468, -468, 546], ![-78, 78, 546], ![-234, -312, 0]],
    ![![273, 546, -546], ![455, -182, 182], ![-91, -182, -364]],
    ![![702, -117, 156], ![78, -195, 624], ![-78, -351, -78]],
    ![![468, 702, -78], ![-78, -117, -624], ![-234, 195, -234]]]

/-- Certificate table entries 8 through 15. -/
def candidate27KernelGrouped546Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![624, 78, 858], ![234, 507, -156], ![-78, 195, 234]],
    ![![468, -468, 78], ![-429, -390, -390], ![-39, -234, 312]],
    ![![156, 780, 130], ![-234, -78, 442], ![-312, 78, -260]],
    ![![650, 468, -78], ![26, 390, 390], ![-130, 234, -312]],
    ![![0, -252, -798], ![546, 210, 210], ![0, 294, -252]],
    ![![252, 168, -714], ![378, -294, 294], ![-168, -294, -252]],
    ![![420, 756, 126], ![-294, 126, 294], ![-210, 168, -336]],
    ![![252, -42, 966], ![-462, -378, -42], ![-168, 210, 84]]]

/-- Certificate table entries 16 through 23. -/
def candidate27KernelGrouped546Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![42, -756, 126], ![210, 42, -462], ![-294, -168, -336]],
    ![![42, -252, 882], ![378, 462, 294], ![294, -126, 168]],
    ![![78, 624, 494], ![507, 234, 26], ![195, -78, 416]],
    ![![546, 252, 882], ![-182, -462, 294], ![-182, 126, 168]],
    ![![168, 252, 882], ![147, -462, 294], ![357, 126, 168]],
    ![![420, -546, 294], ![-294, -273, -588], ![-210, -273, 126]],
    ![![126, 252, -798], ![441, -210, 210], ![-147, -294, -252]],
    ![![42, 777, -84], ![210, 63, 672], ![-294, 21, 42]]]

/-- Certificate table entries 24 through 31. -/
def candidate27KernelGrouped546Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![168, -168, -714], ![525, 294, 294], ![-21, 294, -252]],
    ![![42, 273, -840], ![378, -273, 84], ![294, 273, 126]],
    ![![28, -588, -462], ![-518, -42, -462], ![70, 168, -336]],
    ![![273, 42, 966], ![-273, 378, -42], ![-273, -210, 84]],
    ![![28, 602, 490], ![-518, -217, -56], ![70, -133, 406]],
    ![![585, -78, 858], ![-321, -30, 330], ![-75, -354, 72]],
    ![![648, 192, -186], ![-198, 366, -474], ![-102, -192, -360]],
    ![![60, 468, -738], ![534, 234, 366], ![-30, 312, 96]]]

/-- Certificate table entries 32 through 39. -/
def candidate27KernelGrouped546Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![168, -168, -714], ![322, -322, 406], ![-224, -322, -140]],
    ![![531, 702, 222], ![-123, 78, 510], ![-201, 234, -192]],
    ![![117, -702, 390], ![195, -78, -442], ![351, 78, 260]],
    ![![12, -156, -834], ![-417, 234, -366], ![186, 312, -96]],
    ![![156, -702, 26], ![78, -78, 650], ![-312, -234, -52]],
    ![![546, 21, -336], ![-182, 371, -476], ![-182, -217, -350]],
    ![![696, -90, 90], ![-18, -426, 426], ![-96, -270, -276]],
    ![![726, -24, 654], ![-18, 330, 426], ![-66, -246, 288]]]

/-- Certificate table entries 40 through 47. -/
def candidate27KernelGrouped546Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![252, 0, 966], ![63, 546, 14], ![-294, 0, 56]],
    ![![168, 252, 882], ![322, 483, -84], ![-224, 210, -84]],
    ![![681, -222, 366], ![183, 330, -426], ![-57, -246, -288]],
    ![![92, -86, 926], ![-382, 274, -106], ![-274, -278, -16]],
    ![![552, 468, 738], ![290, 234, -366], ![-94, 312, -96]],
    ![![548, 180, -366], ![302, 426, 426], ![-88, 270, -276]],
    ![![696, 438, 606], ![-18, 417, -444], ![-96, 222, 180]],
    ![![48, 702, -450], ![542, 78, 174], ![-10, -78, -384]]]

/-- Certificate table entries 48 through 55. -/
def candidate27KernelGrouped546Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![270, -192, 942], ![102, 522, 186], ![-282, -30, 96]],
    ![![126, -189, 924], ![462, -147, 112], ![-126, -357, -14]],
    ![![126, 252, -798], ![462, 378, 350], ![-126, 294, -112]],
    ![![318, -468, 738], ![173, -234, -366], ![-250, -312, -96]],
    ![![92, 132, -834], ![-382, -465, -276], ![-274, 141, -258]],
    ![![322, 588, -462], ![490, -126, 294], ![-14, -168, -336]],
    ![![234, 624, -494], ![-390, 234, -26], ![-234, -78, -416]],
    ![![522, -276, 786], ![306, -30, -330], ![-102, -354, -72]]]

/-- Certificate table entries 56 through 57. -/
def candidate27KernelGrouped546Genus1FramesRows07 : Fin 2 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![548, 94, 914], ![302, -275, -124], ![-88, -314, 188]],
    ![![648, 132, 834], ![-198, -465, 276], ![-102, 141, 258]]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 546 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped546Genus1Frames (i : Fin 58) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate27KernelGrouped546Genus1FramesRows00
        candidate27KernelGrouped546Genus1FramesRows01)
      (Fin.append
        candidate27KernelGrouped546Genus1FramesRows02
        candidate27KernelGrouped546Genus1FramesRows03))
    (Fin.append
      (Fin.append
        candidate27KernelGrouped546Genus1FramesRows04
        candidate27KernelGrouped546Genus1FramesRows05)
      (Fin.append
        candidate27KernelGrouped546Genus1FramesRows06
        candidate27KernelGrouped546Genus1FramesRows07))) i

theorem candidate27KernelGrouped546Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped546Genus1Frames i)
          546 =
        true :=
  by decide +kernel

end Freely290
