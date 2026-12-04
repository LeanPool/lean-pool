/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27ParitySource
public import LeanPool.Freely290.DetSeventyFourPeriodicFamily
public import LeanPool.Freely290.GroupedCosetSignatures

/-! # C27 residual genus 520 member 1 frames

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 frames genus
certificate.
-/
def c27ResidualGenus520Member1Frames (i : Fin 19) : Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![520, -520, 1040], ![-260, -260, -1040], ![-260, -260, 0]],
          ![![520, 780, -520], ![-260, 130, 780], ![-260, 130, -260]],
          ![![780, 520, 1040], ![-130, 260, -1040], ![-130, 260, 0]],
          ![![-130, 780, 520], ![130, -780, 520], ![325, 130, 260]],
          ![![780, -130, -260], ![-130, -325, 910], ![-130, -325, -130]],
          ![![340, -120, 1280], ![-130, 780, -520], ![-290, -20, 40]],
          ![![340, 290, -940], ![-130, -845, 390], ![-290, -125, -330]],
          ![![-230, -1020, -280], ![190, 300, 1000], ![315, -50, 180]],
          ![![1040, 120, 640], ![-520, 180, 440], ![0, -280, 240]],
          ![![400, 120, 1280], ![-160, 680, -720], ![-280, 20, 40]],
          ![![400, 80, -880], ![-160, -760, 560], ![-280, -160, -320]],
          ![![-30, 980, -440], ![230, -580, -440], ![-295, -70, -340]],
          ![![280, 1020, -280], ![20, -670, -540], ![340, 50, 180]],
          ![![280, -880, 560], ![20, 680, 560], ![340, 120, 160]],
          ![![260, 1050, 100], ![130, -435, -710], ![-260, 70, -340]],
          ![![720, -520, 160], ![-320, 520, -880], ![280, 260, 120]],
          ![![720, 880, 560], ![-320, -680, 560], ![280, -120, 160]],
          ![![360, 260, 1240], ![220, -650, -340], ![-200, -260, 120]],
          ![![360, -80, -880], ![220, 760, 560], ![-200, 160, -320]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem c27ResidualGenus520Member1Gram :
    ∀ i,
      scaledMatrixTransferCheck candidate27ParityMatrix (detSeventyFourFamilySources 1)
          (c27ResidualGenus520Member1Frames i) 1040 =
        true :=
  by decide +kernel

end Freely290
