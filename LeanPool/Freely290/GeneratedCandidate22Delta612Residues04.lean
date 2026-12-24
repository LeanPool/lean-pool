/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta612ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 612 residues 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 0 table.
-/
def candidate22Delta612Choose4At0 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 0
        candidate22Delta612Choose4At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 1 table.
-/
def candidate22Delta612Choose4At1 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 1
        candidate22Delta612Choose4At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 2 table.
-/
def candidate22Delta612Choose4At2 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 2
        candidate22Delta612Choose4At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 3 table.
-/
def candidate22Delta612Choose4At3 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 3
        candidate22Delta612Choose4At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 4 table.
-/
def candidate22Delta612Choose4At4 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 4
        candidate22Delta612Choose4At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 5 table.
-/
def candidate22Delta612Choose4At5 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 5
        candidate22Delta612Choose4At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 6 table.
-/
def candidate22Delta612Choose4At6 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 6
        candidate22Delta612Choose4At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 7 table.
-/
def candidate22Delta612Choose4At7 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 7
        candidate22Delta612Choose4At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 8 table.
-/
def candidate22Delta612Choose4At8 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_8_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 8
        candidate22Delta612Choose4At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 9 table.
-/
def candidate22Delta612Choose4At9 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_9_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 9
        candidate22Delta612Choose4At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 10 table.
-/
def candidate22Delta612Choose4At10 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 10
        candidate22Delta612Choose4At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 4 11 table.
-/
def candidate22Delta612Choose4At11 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue4_11_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 4) 4 11
        candidate22Delta612Choose4At11 =
      true :=
  by decide +kernel

theorem candidate22Delta612Residues4_cover (a b c : Fin 12)
    (hgood :
      candidate22Delta612Good 4
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            51 * (4 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 24,
      residueDivisibilityCheck (candidate22Delta612Change i) 12
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (4 : ℤ) % 12] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta612Choose4At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_8_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At9 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_9_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At10 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_10_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose4At11 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue4_11_checked b c
          hgood⟩

end Freely290
