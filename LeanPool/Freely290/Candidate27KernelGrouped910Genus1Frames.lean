/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 910 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate27KernelGrouped910Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -910, -910], ![455, -455, 910], ![-455, -455, 0]],
    ![![0, 910, 910], ![182, -546, 910], ![-546, -182, 0]],
    ![![1092, 0, -182], ![182, 910, -182], ![-182, 0, -728]],
    ![![1170, 780, 910], ![130, 390, -910], ![-130, 520, 0]],
    ![![780, -780, 910], ![-130, 130, 910], ![-390, -520, 0]],
    ![![1040, 390, -390], ![390, -650, 650], ![-130, -390, -520]],
    ![![0, 1092, -910], ![455, 546, 910], ![-455, 182, 0]],
    ![![0, -910, -910], ![182, 637, -728], ![-546, -91, -546]]]

/-- Certificate table entries 8 through 15. -/
def candidate27KernelGrouped910Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![1092, 546, 1274], ![182, -819, 364], ![-182, -91, 546]],
    ![![780, -780, 130], ![-715, -650, -650], ![-65, -390, 520]],
    ![![260, 1300, -286], ![-390, -130, -1118], ![-520, 130, -156]],
    ![![390, 1040, 962], ![-650, 390, -754], ![-390, -130, 312]],
    ![![1170, -195, 260], ![130, -325, 1040], ![-130, -585, -130]],
    ![![1040, 130, 1430], ![390, 845, -260], ![-130, 325, 390]],
    ![![156, -572, -1118], ![442, 806, -286], ![-442, 104, -624]],
    ![![0, -420, -1330], ![910, 350, 350], ![0, 490, -420]]]

/-- Certificate table entries 16 through 23. -/
def candidate27KernelGrouped910Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![70, -1260, 210], ![350, 70, -770], ![-490, -280, -560]],
    ![![700, 1260, 210], ![-490, 210, 490], ![-350, 280, -560]],
    ![![420, 280, -1190], ![630, -490, 490], ![-280, -490, -420]],
    ![![420, -70, 1610], ![-770, -630, -70], ![-280, 350, 140]],
    ![![70, -420, 1470], ![630, 770, 490], ![490, -210, 280]],
    ![![210, 420, -1330], ![735, -350, 350], ![-245, -490, -420]],
    ![![280, 420, 1470], ![245, -770, 490], ![595, 210, 280]],
    ![![280, -280, -1190], ![875, 490, 490], ![-35, 490, -420]]]

/-- Certificate table entries 24 through 31. -/
def candidate27KernelGrouped910Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![455, 70, 1610], ![-455, 630, -70], ![-455, -350, 140]],
    ![![780, 1170, -130], ![-130, -195, -1040], ![-390, 325, -390]],
    ![![70, 1260, 210], ![-7, 238, -1022], ![581, 266, 196]],
    ![![390, -845, -572], ![-650, -715, 104], ![-390, -65, -702]],
    ![![84, 1274, -406], ![-882, -182, -742], ![-238, 182, 392]],
    ![![1210, -40, 1090], ![-30, 550, 710], ![-110, -410, 480]],
    ![![70, 455, -1400], ![630, -455, 140], ![490, 455, 210]],
    ![![20, -260, -1390], ![-695, 390, -610], ![310, 520, -160]]]

/-- Certificate table entries 32 through 39. -/
def candidate27KernelGrouped910Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![700, -910, 490], ![-490, -455, -980], ![-350, -455, 210]],
    ![![980, -560, 938], ![70, 350, 938], ![-280, -490, 252]],
    ![![70, -1225, -140], ![350, -119, 1120], ![-490, -343, 70]],
    ![![224, 1092, 798], ![-791, 182, -742], ![-329, -182, 392]],
    ![![714, -896, 574], ![434, 294, -686], ![-294, -434, -504]],
    ![![700, 1232, 490], ![-490, 357, -980], ![-350, 203, 210]],
    ![![700, -882, 210], ![-490, -602, 490], ![-350, -378, -560]],
    ![![100, 780, -1230], ![890, 390, 610], ![-50, 520, 160]]]

/-- Certificate table entries 40 through 47. -/
def candidate27KernelGrouped910Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![1260, 560, 938], ![-105, -350, 938], ![-35, 490, 252]],
    ![![1162, 896, 574], ![287, -294, -686], ![-77, 434, -504]],
    ![![0, 686, -1330], ![910, 126, 350], ![0, -406, -420]],
    ![![300, -1170, 370], ![-270, -130, 850], ![-530, -390, -320]],
    ![![70, 1295, -140], ![350, 105, 1120], ![-490, 35, 70]],
    ![![308, -1092, 798], ![-686, -546, -826], ![-392, -182, 308]],
    ![![1160, 730, 1010], ![-30, 695, -740], ![-160, 370, 300]],
    ![![975, -130, 1430], ![-535, -50, 550], ![-125, -590, 120]]]

/-- Certificate table entries 48 through 55. -/
def candidate27KernelGrouped910Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![420, 0, -1162], ![105, 910, -154], ![-490, 0, -616]],
    ![![280, -280, -1190], ![-490, -875, -56], ![-490, 35, -602]],
    ![![610, 320, 1570], ![-265, -870, 310], ![-445, 50, 160]],
    ![![1160, -150, 150], ![-30, -710, 710], ![-160, -450, -460]],
    ![![560, 1260, -210], ![126, 238, 1022], ![-448, 266, -196]],
    ![![280, 420, 1470], ![-490, 630, -434], ![-490, -280, 112]],
    ![![870, -460, 1310], ![510, -50, -550], ![-170, -590, -120]],
    ![![1080, 220, 1390], ![-330, -775, 460], ![-170, 235, 430]]]

/-- Certificate table entries 56 through 60. -/
def candidate27KernelGrouped910Genus1FramesRows07 : Fin 5 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![70, 1260, 210], ![350, 294, -770], ![-490, 98, -560]],
    ![![74, 832, 1058], ![-413, 546, -826], ![479, 442, 48]],
    ![![195, -1170, -130], ![325, -130, 1118], ![585, 130, 156]],
    ![![980, 1050, 42], ![70, -315, -868], ![-280, 350, -532]],
    ![![1080, 320, -310], ![-330, 610, -790], ![-170, -320, -600]]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 910 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped910Genus1Frames (i : Fin 61) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      (Fin.append
        candidate27KernelGrouped910Genus1FramesRows00
        candidate27KernelGrouped910Genus1FramesRows01)
      (Fin.append
        candidate27KernelGrouped910Genus1FramesRows02
        candidate27KernelGrouped910Genus1FramesRows03))
    (Fin.append
      (Fin.append
        candidate27KernelGrouped910Genus1FramesRows04
        candidate27KernelGrouped910Genus1FramesRows05)
      (Fin.append
        candidate27KernelGrouped910Genus1FramesRows06
        candidate27KernelGrouped910Genus1FramesRows07))) i

theorem candidate27KernelGrouped910Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped910Genus1Frames i)
          910 =
        true :=
  by decide +kernel

end Freely290
