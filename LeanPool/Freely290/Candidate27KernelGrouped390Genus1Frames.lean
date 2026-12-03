/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 390 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- Certificate table entries 0 through 7. -/
def candidate27KernelGrouped390Genus1FramesRows00 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![0, -390, -390], ![390, 130, 130], ![0, 130, -260]],
    ![![0, -390, -390], ![195, -195, 390], ![-195, -195, 0]],
    ![![0, 390, 390], ![78, -234, 390], ![-234, -78, 0]],
    ![![468, 0, -78], ![78, 390, -78], ![-78, 0, -312]],
    ![![195, 390, -390], ![325, -130, 130], ![-65, -130, -260]],
    ![![0, -390, -390], ![78, 273, -312], ![-234, -39, -234]],
    ![![468, 234, 546], ![78, -351, 156], ![-78, -39, 234]],
    ![![0, 468, -390], ![195, 234, 390], ![-195, 78, 0]]]

/-- Certificate table entries 8 through 15. -/
def candidate27KernelGrouped390Genus1FramesRows01 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![390, 0, -234], ![-130, -390, -78], ![-130, 0, -312]],
    ![![0, 468, -390], ![390, 78, 130], ![0, -78, -260]],
    ![![351, -234, 546], ![273, 78, -182], ![-39, -234, -104]],
    ![![180, -30, 690], ![-330, -270, -30], ![-120, 150, 60]],
    ![![0, -180, -570], ![390, 150, 150], ![0, 210, -180]],
    ![![300, 540, 90], ![-210, 90, 210], ![-150, 120, -240]],
    ![![30, -540, 90], ![150, 30, -330], ![-210, -120, -240]],
    ![![180, 120, -510], ![270, -210, 210], ![-120, -210, -180]]]

/-- Certificate table entries 16 through 23. -/
def candidate27KernelGrouped390Genus1FramesRows02 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![30, -180, 630], ![270, 330, 210], ![210, -90, 120]],
    ![![90, 180, -570], ![315, -150, 150], ![-105, -210, -180]],
    ![![390, 195, 624], ![-130, 325, -52], ![-130, -65, 182]],
    ![![195, 30, 690], ![-195, 270, -30], ![-195, -150, 60]],
    ![![30, 195, -600], ![270, -195, 60], ![210, 195, 90]],
    ![![120, 180, 630], ![105, -330, 210], ![255, 90, 120]],
    ![![300, -390, 210], ![-210, -195, -420], ![-150, -195, 90]],
    ![![120, -120, -510], ![375, 210, 210], ![-15, 210, -180]]]

/-- Certificate table entries 24 through 31. -/
def candidate27KernelGrouped390Genus1FramesRows03 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![30, 555, -60], ![150, 45, 480], ![-210, 15, 30]],
    ![![20, -420, -330], ![-370, -30, -330], ![50, 120, -240]],
    ![![420, -240, 402], ![30, 150, 402], ![-120, -210, 108]],
    ![![240, 540, -90], ![54, 102, 438], ![-192, 114, -84]],
    ![![0, 294, -570], ![390, 54, 150], ![0, -174, -180]],
    ![![366, 468, 342], ![-177, 234, -354], ![-129, 78, 132]],
    ![![30, -525, -60], ![150, -51, 480], ![-210, -147, 30]],
    ![![120, -120, -510], ![230, -230, 290], ![-160, -230, -100]]]

/-- Certificate table entries 32 through 39. -/
def candidate27KernelGrouped390Genus1FramesRows04 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![36, 546, -174], ![-378, -78, -318], ![-102, 78, 168]],
    ![![90, 180, -570], ![330, 270, 250], ![-90, 210, -80]],
    ![![300, 528, 210], ![-210, 153, -420], ![-150, 87, 90]],
    ![![180, 0, 690], ![45, 390, 10], ![-210, 0, 40]],
    ![![120, -120, -510], ![-210, -375, -24], ![-210, 15, -258]],
    ![![132, -468, 342], ![-294, -234, -354], ![-168, -78, 132]],
    ![![540, 240, 402], ![-45, -150, 402], ![-15, 210, 108]],
    ![![120, 180, 630], ![230, 345, -60], ![-160, 150, -60]]]

/-- Certificate table entries 40 through 47. -/
def candidate27KernelGrouped390Genus1FramesRows05 : Fin 8 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![120, 180, 630], ![-210, 270, -186], ![-210, -120, 48]],
    ![![96, 468, 342], ![-339, 78, -318], ![-141, -78, 168]],
    ![![390, 15, -240], ![-130, 265, -340], ![-130, -155, -250]],
    ![![30, 540, 90], ![-3, 102, -438], ![249, 114, 84]],
    ![![30, 540, 90], ![150, 126, -330], ![-210, 42, -240]],
    ![![230, 420, -330], ![350, -90, 210], ![-10, -120, -240]],
    ![![0, 180, -618], ![390, 45, 164], ![0, -210, -124]],
    ![![180, 0, -498], ![45, 390, -66], ![-210, 0, -264]]]

/-- Certificate table entries 48 through 52. -/
def candidate27KernelGrouped390Genus1FramesRows06 : Fin 5 → (Matrix (Fin 3) (Fin 3) ℤ) :=
  ![![![70, -525, 60], ![-170, -51, -480], ![-230, -147, -30]],
    ![![90, -135, 660], ![330, -105, 80], ![-90, -255, -10]],
    ![![420, 450, 18], ![30, -135, -372], ![-120, 150, -228]],
    ![![390, 180, 630], ![-130, -330, 210], ![-130, 90, 120]],
    ![![498, 384, 246], ![123, -126, -294], ![-33, 186, -216]]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 390 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped390Genus1Frames (i : Fin 53) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Fin.append
    (Fin.append
      candidate27KernelGrouped390Genus1FramesRows00
      (Fin.append
        candidate27KernelGrouped390Genus1FramesRows01
        candidate27KernelGrouped390Genus1FramesRows02))
    (Fin.append
      (Fin.append
        candidate27KernelGrouped390Genus1FramesRows03
        candidate27KernelGrouped390Genus1FramesRows04)
      (Fin.append
        candidate27KernelGrouped390Genus1FramesRows05
        candidate27KernelGrouped390Genus1FramesRows06))) i

theorem candidate27KernelGrouped390Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped390Genus1Frames i)
          390 =
        true :=
  by decide +kernel

end Freely290
