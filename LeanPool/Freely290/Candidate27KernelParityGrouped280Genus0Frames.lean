/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures
public import LeanPool.Freely290.Candidate27ParitySource

/-! # Candidate 27 kernel parity grouped 280 genus 0 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel parity grouped 280 genus 0 frames
genus certificate.
-/
def candidate27KernelParityGrouped280Genus0Frames (i : Fin 28) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![0, -280, 0], ![140, 140, -140], ![0, 0, -140]],
          ![![0, -280, 140], ![140, 140, -70], ![0, 0, 140]],
          ![![98, 210, 98], ![-42, -210, 238], ![-49, 35, 91]],
          ![![98, -210, -196], ![-42, 210, -196], ![-49, -35, -42]],
          ![![154, 126, -308], ![-63, -217, -14], ![49, -49, 42]],
          ![![154, -126, 154], ![-63, 217, 77], ![49, 49, -91]],
          ![![84, -140, -336], ![14, -70, 364], ![-42, -70, 28]],
          ![![84, 140, 252], ![14, 70, -378], ![-42, 70, 14]],
          ![![-42, -182, -252], ![154, 14, 84], ![-7, -77, 98]],
          ![![-42, 182, 294], ![154, -14, -238], ![-7, 77, -91]],
          ![![-28, 252, 140], ![126, -154, 70], ![-28, -28, 140]],
          ![![-28, -252, -112], ![126, 154, -196], ![-28, 28, -112]],
          ![![30, -110, -380], ![10, -130, 340], ![65, -5, -30]],
          ![![30, 110, 350], ![10, 130, -350], ![65, 5, -35]],
          ![![-100, -180, -160], ![60, -60, 320], ![50, -50, -60]],
          ![![-100, 180, 260], ![60, 60, -380], ![50, 50, 10]],
          ![![-170, -150, 100], ![90, 30, 260], ![25, -85, 10]],
          ![![-170, 150, 70], ![90, -30, -350], ![25, 85, -35]],
          ![![90, 230, 60], ![-5, -215, 230], ![-45, 25, 110]],
          ![![90, -230, -150], ![-5, 215, -225], ![-45, -25, -65]],
          ![![180, 100, 0], ![-50, -230, 140], ![-10, 10, 140]],
          ![![180, -100, -180], ![-50, 230, -90], ![-10, -10, -130]],
          ![![90, 110, -420], ![65, -185, 210], ![-15, -65, -70]],
          ![![90, -110, 330], ![65, 185, -275], ![-15, 65, 85]],
          ![![-60, 260, 80], ![50, -170, 260], ![-60, -20, 80]],
          ![![-60, -260, -20], ![50, 170, -310], ![-60, 20, -20]],
          ![![-44, -276, 124], ![102, 118, 158], ![-44, 4, 124]],
          ![![-44, 276, -80], ![102, -118, -260], ![-44, -4, -80]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem candidate27KernelParityGrouped280Genus0Gram :
    ∀ i,
      scaledMatrixTransferCheck candidate27ParityMatrix (detSeventyFourFamilySources 0)
          (candidate27KernelParityGrouped280Genus0Frames i) 280 =
        true :=
  by decide +kernel

end Freely290
