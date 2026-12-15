/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 1430 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate27KernelGrouped1430Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -1430, -1430], ![715, -715, 1430], ![-715, -715, 0]],
    ![![0, 1430, 1430], ![286, -858, 1430], ![-858, -286, 0]],
    ![![1716, 0, -286], ![286, 1430, -286], ![-286, 0, -1144]],
    ![![0, 1716, -1430], ![715, 858, 1430], ![-715, 286, 0]],
    ![![0, -1430, -1430], ![286, 1001, -1144], ![-858, -143, -858]],
    ![![1716, 858, 2002], ![286, -1287, 572], ![-286, -143, 858]],
    ![![1690, 1560, 390], ![650, -390, 1690], ![-130, 650, 520]],
    ![![390, 0, 2470], ![-130, -1430, 130], ![910, 0, 520]]]

/-- Certificate table entries 8 through 15. -/
def candidate27KernelGrouped1430Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, 1430, 1430], ![1170, 910, -130], ![650, -130, 1040]],
    ![![1100, 1980, 330], ![-770, 330, 770], ![-550, 440, -880]],
    ![![110, -1980, 330], ![550, 110, -1210], ![-770, -440, -880]],
    ![![0, -660, -2090], ![1430, 550, 550], ![0, 770, -660]],
    ![![110, -660, 2310], ![990, 1210, 770], ![770, -330, 440]],
    ![![660, 440, -1870], ![990, -770, 770], ![-440, -770, -660]],
    ![![660, -110, 2530], ![-1210, -990, -110], ![-440, 550, 220]],
    ![![330, 660, -2090], ![1155, -550, 550], ![-385, -770, -660]]]

/-- Certificate table entries 16 through 23. -/
def candidate27KernelGrouped1430Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![440, -440, -1870], ![1375, 770, 770], ![-55, 770, -660]],
    ![![715, 110, 2530], ![-715, 990, -110], ![-715, -550, 220]],
    ![![1540, -880, 1474], ![110, 550, 1474], ![-440, -770, 396]],
    ![![440, 660, 2310], ![385, -1210, 770], ![935, 330, 440]],
    ![![660, 0, -1826], ![-550, -1430, -242], ![-770, 0, -968]],
    ![![110, 715, -2200], ![990, -715, 220], ![770, 715, 330]],
    ![![110, 2035, -220], ![550, 165, 1760], ![-770, 55, 110]],
    ![![110, -1925, -220], ![550, -187, 1760], ![-770, -539, 110]]]

/-- Certificate table entries 24 through 31. -/
def candidate27KernelGrouped1430Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![880, 1980, -330], ![198, 374, 1606], ![-704, 418, -308]],
    ![![132, 2002, -638], ![-1386, -286, -1166], ![-374, 286, 616]],
    ![![1100, 1936, 770], ![-770, 561, -1540], ![-550, 319, 330]],
    ![![1100, -1386, 330], ![-770, -946, 770], ![-550, -594, -880]],
    ![![110, 1980, 330], ![-11, 374, -1606], ![913, 418, 308]],
    ![![1342, 1716, 1254], ![-649, 858, -1298], ![-473, 286, 484]],
    ![![440, -440, -1870], ![-770, -1375, -88], ![-770, 55, -946]],
    ![![0, 1078, -2090], ![1430, 198, 550], ![0, -638, -660]]]

/-- Certificate table entries 32 through 39. -/
def candidate27KernelGrouped1430Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![1122, -1408, 902], ![682, 462, -1078], ![-462, -682, -792]],
    ![![440, 660, 2310], ![-770, 990, -682], ![-770, -440, 176]],
    ![![352, 1716, 1254], ![-1243, 286, -1166], ![-517, -286, 616]],
    ![![110, 1980, 330], ![550, 462, -1210], ![-770, 154, -880]],
    ![![1540, 1650, 66], ![110, -495, -1364], ![-440, 550, -836]],
    ![![1980, 880, 1474], ![-165, -550, 1474], ![-55, 770, 396]],
    ![![484, -1716, 1254], ![-1078, -858, -1298], ![-616, -286, 484]],
    ![![1826, 1408, 902], ![451, -462, -1078], ![-121, 682, -792]]]

/-- Certificate table entries 40 through 47. -/
def candidate27KernelGrouped1430Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![1100, -1430, 770], ![-770, -715, -1540], ![-550, -715, 330]],
    ![![0, -390, 2314], ![1430, 130, 754], ![0, -910, 156]],
    ![![910, 1820, 1222], ![390, -650, 1586], ![-650, 130, 312]],
    ![![1430, 0, -858], ![910, 1170, 962], ![-130, 650, -832]],
    ![![55, 1430, 1474], ![-375, 910, -1366], ![-905, -130, -204]],
    ![![0, 390, 2210], ![1430, 150, 850], ![0, -830, 540]],
    ![![390, 0, -2054], ![150, 1430, -218], ![-830, 0, -872]],
    ![![390, -860, -1658], ![-130, -1290, 802], ![910, 10, 568]]]

/-- Certificate table entries 48 through 55. -/
def candidate27KernelGrouped1430Genus1FramesRows06 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -1820, 1222], ![715, 650, 1586], ![-715, -130, 312]],
    ![![0, -660, 2266], ![1170, -505, 436], ![650, 685, 714]],
    ![![0, 660, -2266], ![1170, 1090, 734], ![650, -360, -64]],
    ![![660, 0, 2530], ![505, -1170, 170], ![-685, -650, 180]],
    ![![0, -1430, -1430], ![1170, -325, 1300], ![650, 455, -390]],
    ![![660, 0, 2530], ![1090, 1170, 170], ![-360, 650, 180]],
    ![![1430, 0, -858], ![325, -1170, 962], ![-455, -650, -832]],
    ![![1690, -715, 1300], ![650, 715, -1040], ![-130, -715, -650]]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 1430 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped1430Genus1Frames (i : Fin 56) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      candidate27KernelGrouped1430Genus1FramesRows00
      (Fin.append
        candidate27KernelGrouped1430Genus1FramesRows01
        candidate27KernelGrouped1430Genus1FramesRows02))
    (Fin.append
      (Fin.append
        candidate27KernelGrouped1430Genus1FramesRows03
        candidate27KernelGrouped1430Genus1FramesRows04)
      (Fin.append
        candidate27KernelGrouped1430Genus1FramesRows05
        candidate27KernelGrouped1430Genus1FramesRows06))) i

theorem candidate27KernelGrouped1430Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped1430Genus1Frames i)
          1430 =
        true :=
  by decide +kernel

end Freely290
