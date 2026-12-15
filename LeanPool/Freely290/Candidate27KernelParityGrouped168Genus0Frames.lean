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

/-! # Candidate 27 kernel parity grouped 168 genus 0 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel parity grouped 168 genus 0 frames
genus certificate.
-/
def candidate27KernelParityGrouped168Genus0Frames (i : Fin 24) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![0, -168, 0], ![84, 84, -84], ![0, 0, -84]],
          ![![0, -168, 84], ![84, 84, -42], ![0, 0, 84]],
          ![![70, -126, 84], ![-21, 21, -210], ![35, 21, -42]],
          ![![70, 126, -154], ![-21, -21, 231], ![35, -21, 7]],
          ![![14, -126, 196], ![63, 21, -210], ![-14, -42, -28]],
          ![![14, 126, -210], ![63, -21, 147], ![-14, 42, 42]],
          ![![18, -66, -228], ![6, -78, 204], ![39, -3, -18]],
          ![![18, 66, 210], ![6, 78, -210], ![39, 3, -21]],
          ![![-36, 156, 48], ![30, -102, 156], ![-36, -12, 48]],
          ![![-36, -156, -12], ![30, 102, -186], ![-36, 12, -12]],
          ![![-102, -90, 60], ![54, 18, 156], ![15, -51, 6]],
          ![![-102, 90, 42], ![54, -18, -210], ![15, 51, -21]],
          ![![54, 138, 36], ![-3, -129, 138], ![-27, 15, 66]],
          ![![54, -138, -90], ![-3, 129, -135], ![-27, -15, -39]],
          ![![108, 60, 0], ![-30, -138, 84], ![-6, 6, 84]],
          ![![108, -60, -108], ![-30, 138, -54], ![-6, -6, -78]],
          ![![-60, -108, -96], ![36, -36, 192], ![30, -30, -36]],
          ![![-60, 108, 156], ![36, 36, -228], ![30, 30, 6]],
          ![![54, 66, -252], ![39, -111, 126], ![-9, -39, -42]],
          ![![54, -66, 198], ![39, 111, -165], ![-9, 39, 51]],
          ![![26, 94, 172], ![38, -134, -20], ![-23, -25, 74]],
          ![![26, -94, -198], ![38, 134, -18], ![-23, 25, -51]],
          ![![82, -94, -142], ![7, 35, 203], ![-10, -50, 46]],
          ![![82, 94, 60], ![7, -35, -210], ![-10, 50, -36]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    i.val 0

theorem candidate27KernelParityGrouped168Genus0Gram :
    ∀ i,
      scaledMatrixTransferCheck candidate27ParityMatrix (detSeventyFourFamilySources 0)
          (candidate27KernelParityGrouped168Genus0Frames i) 168 =
        true :=
  by decide +kernel

end Freely290
