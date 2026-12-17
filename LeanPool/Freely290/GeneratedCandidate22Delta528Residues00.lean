/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta528ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 528 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 0 0 table.
-/
def candidate22Delta528Choose0At0 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 2, 0, 3, 0, 1, 0, 1, 0, 3, 0, 2] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue0_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 0) 0 0
        candidate22Delta528Choose0At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 0 1 table.
-/
def candidate22Delta528Choose0At1 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue0_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 0) 0 1
        candidate22Delta528Choose0At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 0 2 table.
-/
def candidate22Delta528Choose0At2 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 2, 0, 3, 0, 1, 0, 1, 0, 3, 0, 2] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue0_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 0) 0 2
        candidate22Delta528Choose0At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 0 3 table.
-/
def candidate22Delta528Choose0At3 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue0_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 0) 0 3
        candidate22Delta528Choose0At3 =
      true :=
  by decide +kernel

theorem candidate22Delta528Residues0_cover (a b c : Fin 4)
    (hgood :
      candidate22Delta528Good 0
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            330 * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 4,
      residueDivisibilityCheck (candidate22Delta528Change i) 4
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 4] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta528Choose0At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue0_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose0At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue0_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose0At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue0_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose0At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue0_3_checked b c
          hgood⟩

end Freely290
