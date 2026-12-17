/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta336ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 336 residues 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 0 table.
-/
def candidate22Delta336Choose1At0 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 1, 0, 1, 0, 1, 4, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 1, 0, 1, 0, 1, 4, 0, 0, 0, 4, 0, 0,
          0, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 0
        candidate22Delta336Choose1At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 1 table.
-/
def candidate22Delta336Choose1At1 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 1
        candidate22Delta336Choose1At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 2 table.
-/
def candidate22Delta336Choose1At2 (b c : Fin 8) : Fin 10 :=
  (#[5, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 5, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 9, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 8,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 2
        candidate22Delta336Choose1At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 3 table.
-/
def candidate22Delta336Choose1At3 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 3
        candidate22Delta336Choose1At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 4 table.
-/
def candidate22Delta336Choose1At4 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 1, 0, 1, 0, 1, 4, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 1,
          0, 1, 0, 1, 0, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 1, 0, 1, 0, 1, 4, 0, 0, 0, 4, 0, 0,
          0, 0, 1, 0, 1, 0, 1, 0, 1] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 4
        candidate22Delta336Choose1At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 5 table.
-/
def candidate22Delta336Choose1At5 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 5
        candidate22Delta336Choose1At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 6 table.
-/
def candidate22Delta336Choose1At6 (b c : Fin 8) : Fin 10 :=
  (#[5, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 5, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 9, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 8,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 6
        candidate22Delta336Choose1At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 1 7 table.
-/
def candidate22Delta336Choose1At7 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue1_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 1) 1 7
        candidate22Delta336Choose1At7 =
      true :=
  by decide +kernel

theorem candidate22Delta336Residues1_cover (a b c : Fin 8)
    (hgood :
      candidate22Delta336Good 1
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            7 * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 10,
      residueDivisibilityCheck (candidate22Delta336Change i) 8
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 8] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta336Choose1At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose1At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue1_7_checked b c
          hgood⟩

end Freely290
