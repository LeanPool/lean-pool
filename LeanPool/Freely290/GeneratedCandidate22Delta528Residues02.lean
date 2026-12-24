/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta528ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 528 residues 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 2 0 table.
-/
def candidate22Delta528Choose2At0 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue2_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 2) 2 0
        candidate22Delta528Choose2At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 2 1 table.
-/
def candidate22Delta528Choose2At1 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue2_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 2) 2 1
        candidate22Delta528Choose2At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 2 2 table.
-/
def candidate22Delta528Choose2At2 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 3, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue2_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 2) 2 2
        candidate22Delta528Choose2At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 528 choose 2 3 table.
-/
def candidate22Delta528Choose2At3 (b c : Fin 4) : Fin 4 :=
  (#[0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] : Array (Fin 4)).getD
    (4 * b.val + c.val) 0

theorem candidate22Delta528Residue2_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 4 330
        candidate22Delta528Change (candidate22Delta528Good 2) 2 3
        candidate22Delta528Choose2At3 =
      true :=
  by decide +kernel

theorem candidate22Delta528Residues2_cover (a b c : Fin 4)
    (hgood :
      candidate22Delta528Good 2
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            330 * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 4,
      residueDivisibilityCheck (candidate22Delta528Change i) 4
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 4] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta528Choose2At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue2_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose2At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue2_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose2At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue2_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta528Choose2At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta528Residue2_3_checked b c
          hgood⟩

end Freely290
