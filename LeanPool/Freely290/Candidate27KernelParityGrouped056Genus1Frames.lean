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

/-! # Candidate 27 kernel parity grouped 056 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel parity grouped 056 genus 1 frames
genus certificate.
-/
def candidate27KernelParityGrouped056Genus1Frames (i : Fin 10) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![42, 28, 56], ![-7, 14, -56], ![-7, 14, 0]],
          ![![28, 42, -28], ![-14, 7, 42], ![-14, 7, -14]],
          ![![-2, 12, -64], ![7, -42, 28], ![-17, -10, -12]],
          ![![-4, -24, -56], ![26, -12, 56], ![-12, -16, 0]],
          ![![-4, 22, 52], ![26, 25, -30], ![-12, 10, -12]],
          ![![8, -20, 64], ![32, 4, -24], ![-4, -18, -4]],
          ![![8, 24, -56], ![32, 12, 56], ![-4, 16, 0]],
          ![![-44, -40, -40], ![46, -4, 24], ![-2, -12, 16]],
          ![![28, -28, 56], ![-14, -14, -56], ![-14, -14, 0]],
          ![![-44, 18, -4], ![46, 27, 22], ![-2, 11, -18]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem candidate27KernelParityGrouped056Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck candidate27ParityMatrix (detSeventyFourFamilySources 1)
          (candidate27KernelParityGrouped056Genus1Frames i) 56 =
        true :=
  by decide +kernel

end Freely290
