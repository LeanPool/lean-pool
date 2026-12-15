/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 330 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 330 genus 1 frames genus
certificate.
-/
def candidate27KernelGrouped330Genus1Frames (i : Fin 24) : Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![0, -330, -330], ![330, 110, 110], ![0, 110, -220]],
          ![![0, -330, -330], ![165, -165, 330], ![-165, -165, 0]],
          ![![165, 330, -330], ![275, -110, 110], ![-55, -110, -220]],
          ![![0, 330, 330], ![66, -198, 330], ![-198, -66, 0]],
          ![![396, 0, -66], ![66, 330, -66], ![-66, 0, -264]],
          ![![0, 396, -330], ![330, 66, 110], ![0, -66, -220]],
          ![![0, -330, -330], ![66, 231, -264], ![-198, -33, -198]],
          ![![330, 0, -198], ![-110, -330, -66], ![-110, 0, -264]],
          ![![330, 0, 550], ![-198, 66, 154], ![-66, -198, 88]],
          ![![220, -330, 330], ![242, 231, 264], ![-66, -33, 198]],
          ![![330, 165, 528], ![-110, 275, -44], ![-110, -55, 154]],
          ![![297, -198, 462], ![231, 66, -154], ![-33, -198, -88]],
          ![![10, 440, -230], ![-70, -110, -370], ![-210, 0, -120]],
          ![![10, 393, 240], ![-70, -177, 300], ![-210, -3, -90]],
          ![![10, -435, 240], ![-70, 75, 300], ![-210, -105, -90]],
          ![![10, -388, -230], ![-70, 142, -370], ![-210, -102, -120]],
          ![![0, -396, 330], ![270, -42, -30], ![150, 72, 240]],
          ![![0, 330, 330], ![270, 210, -30], ![150, -30, 240]],
          ![![290, 0, 570], ![50, 330, 30], ![-130, 0, 120]],
          ![![290, 85, -280], ![50, 331, 20], ![-130, 37, -250]],
          ![![290, 60, 570], ![50, -306, 30], ![-130, -102, 120]],
          ![![290, 145, -280], ![50, -305, 20], ![-130, -65, -250]],
          ![![330, -195, 420], ![-110, 35, 280], ![-110, -205, 10]],
          ![![330, -144, -90], ![-110, 102, -390], ![-110, -192, -120]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem candidate27KernelGrouped330Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped330Genus1Frames i)
          330 =
        true :=
  by decide +kernel

end Freely290
