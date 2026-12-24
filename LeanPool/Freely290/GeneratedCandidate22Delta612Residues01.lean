/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta612ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 612 residues 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 0 table.
-/
def candidate22Delta612Choose1At0 (b c : Fin 12) : Fin 24 :=
  (#[0, 2, 0, 13, 0, 5, 0, 2, 0, 12, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 12, 0, 5, 0, 2, 0,
          13, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 0
        candidate22Delta612Choose1At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 1 table.
-/
def candidate22Delta612Choose1At1 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, 0, 4, 0, 10, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          10, 0, 3, 0, 4, 0, 10, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 1
        candidate22Delta612Choose1At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 2 table.
-/
def candidate22Delta612Choose1At2 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 2
        candidate22Delta612Choose1At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 3 table.
-/
def candidate22Delta612Choose1At3 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 4, 0, 3, 0, 11, 0, 4, 0, 3, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 11, 0, 3, 0, 4, 0, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 11, 0, 4, 0, 3, 0, 11, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          11, 0, 3, 0, 4, 0, 11, 0, 3, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 3
        candidate22Delta612Choose1At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 4 table.
-/
def candidate22Delta612Choose1At4 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 4
        candidate22Delta612Choose1At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 5 table.
-/
def candidate22Delta612Choose1At5 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 4, 0, 3, 0, 10, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 10, 0, 4, 0, 3, 0, 10, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 5
        candidate22Delta612Choose1At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 6 table.
-/
def candidate22Delta612Choose1At6 (b c : Fin 12) : Fin 24 :=
  (#[0, 2, 0, 12, 0, 5, 0, 2, 0, 13, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 13, 0, 5, 0, 2, 0,
          12, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 6
        candidate22Delta612Choose1At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 7 table.
-/
def candidate22Delta612Choose1At7 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, 0, 4, 0, 10, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          10, 0, 3, 0, 4, 0, 10, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 7
        candidate22Delta612Choose1At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 8 table.
-/
def candidate22Delta612Choose1At8 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_8_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 8
        candidate22Delta612Choose1At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 9 table.
-/
def candidate22Delta612Choose1At9 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 4, 0, 3, 0, 11, 0, 4, 0, 3, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 11, 0, 3, 0, 4, 0, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 11, 0, 4, 0, 3, 0, 11, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          11, 0, 3, 0, 4, 0, 11, 0, 3, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_9_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 9
        candidate22Delta612Choose1At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 10 table.
-/
def candidate22Delta612Choose1At10 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 10
        candidate22Delta612Choose1At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 1 11 table.
-/
def candidate22Delta612Choose1At11 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 4, 0, 3, 0, 10, 0, 4, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 10, 0, 4, 0, 3, 0, 10, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue1_11_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 1) 1 11
        candidate22Delta612Choose1At11 =
      true :=
  by decide +kernel

theorem candidate22Delta612Residues1_cover (a b c : Fin 12)
    (hgood :
      candidate22Delta612Good 1
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            51 * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 24,
      residueDivisibilityCheck (candidate22Delta612Change i) 12
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 12] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta612Choose1At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_8_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At9 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_9_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At10 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_10_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose1At11 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue1_11_checked b c
          hgood⟩

end Freely290
