/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta516ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 516 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 516 choose 0 0 table.
-/
def candidate22Delta516Choose0At0 (b c : Fin 5) : Fin 11 :=
  (#[0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 3, 0, 1, 0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 1] :
        Array (Fin 11)).getD
    (5 * b.val + c.val) 0

theorem candidate22Delta516Residue0_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 43
        candidate22Delta516Change (candidate22Delta516Good 0) 0 0
        candidate22Delta516Choose0At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 516 choose 0 1 table.
-/
def candidate22Delta516Choose0At1 (b c : Fin 5) : Fin 11 :=
  (#[0, 3, 0, 0, 2, 0, 1, 2, 4, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 6, 5, 1] :
        Array (Fin 11)).getD
    (5 * b.val + c.val) 0

theorem candidate22Delta516Residue0_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 43
        candidate22Delta516Change (candidate22Delta516Good 0) 0 1
        candidate22Delta516Choose0At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 516 choose 0 2 table.
-/
def candidate22Delta516Choose0At2 (b c : Fin 5) : Fin 11 :=
  (#[0, 0, 3, 2, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0, 2, 0, 5, 0, 1, 6, 2, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (5 * b.val + c.val) 0

theorem candidate22Delta516Residue0_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 43
        candidate22Delta516Change (candidate22Delta516Good 0) 0 2
        candidate22Delta516Choose0At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 516 choose 0 3 table.
-/
def candidate22Delta516Choose0At3 (b c : Fin 5) : Fin 11 :=
  (#[0, 0, 2, 3, 0, 2, 0, 0, 0, 0, 0, 6, 1, 0, 5, 0, 2, 0, 1, 4, 4, 0, 0, 0, 0] :
        Array (Fin 11)).getD
    (5 * b.val + c.val) 0

theorem candidate22Delta516Residue0_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 43
        candidate22Delta516Change (candidate22Delta516Good 0) 0 3
        candidate22Delta516Choose0At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 516 choose 0 4 table.
-/
def candidate22Delta516Choose0At4 (b c : Fin 5) : Fin 11 :=
  (#[0, 2, 0, 0, 3, 0, 1, 5, 6, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 1] :
        Array (Fin 11)).getD
    (5 * b.val + c.val) 0

theorem candidate22Delta516Residue0_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 5 43
        candidate22Delta516Change (candidate22Delta516Good 0) 0 4
        candidate22Delta516Choose0At4 =
      true :=
  by decide +kernel

theorem candidate22Delta516Residues0_cover (a b c : Fin 5)
    (hgood :
      candidate22Delta516Good 0
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            43 * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 11,
      residueDivisibilityCheck (candidate22Delta516Change i) 5
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 5] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta516Choose0At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta516Residue0_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta516Choose0At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta516Residue0_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta516Choose0At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta516Residue0_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta516Choose0At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta516Residue0_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta516Choose0At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta516Residue0_4_checked b c
          hgood⟩

end Freely290
