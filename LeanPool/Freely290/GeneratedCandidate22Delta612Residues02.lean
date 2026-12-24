/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta612ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 612 residues 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 0 table.
-/
def candidate22Delta612Choose2At0 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 0
        candidate22Delta612Choose2At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 1 table.
-/
def candidate22Delta612Choose2At1 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 1
        candidate22Delta612Choose2At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 2 table.
-/
def candidate22Delta612Choose2At2 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 2
        candidate22Delta612Choose2At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 3 table.
-/
def candidate22Delta612Choose2At3 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 12, 5, 2, 19, 5, 2, 13, 5, 2, 18, 5, 2, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 13, 5, 2, 18, 5, 2, 12, 5, 2, 19, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 3
        candidate22Delta612Choose2At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 4 table.
-/
def candidate22Delta612Choose2At4 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 4
        candidate22Delta612Choose2At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 5 table.
-/
def candidate22Delta612Choose2At5 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 5
        candidate22Delta612Choose2At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 6 table.
-/
def candidate22Delta612Choose2At6 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 6
        candidate22Delta612Choose2At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 7 table.
-/
def candidate22Delta612Choose2At7 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 7
        candidate22Delta612Choose2At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 8 table.
-/
def candidate22Delta612Choose2At8 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_8_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 8
        candidate22Delta612Choose2At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 9 table.
-/
def candidate22Delta612Choose2At9 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 13, 5, 2, 19, 5, 2, 12, 5, 2, 18, 5, 2, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 12, 5, 2, 18, 5, 2, 13, 5, 2, 19, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_9_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 9
        candidate22Delta612Choose2At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 10 table.
-/
def candidate22Delta612Choose2At10 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_10_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 10
        candidate22Delta612Choose2At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 612 choose 2 11 table.
-/
def candidate22Delta612Choose2At11 (b c : Fin 12) : Fin 24 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 24)).getD
    (12 * b.val + c.val) 0

theorem candidate22Delta612Residue2_11_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 12 51
        candidate22Delta612Change (candidate22Delta612Good 2) 2 11
        candidate22Delta612Choose2At11 =
      true :=
  by decide +kernel

theorem candidate22Delta612Residues2_cover (a b c : Fin 12)
    (hgood :
      candidate22Delta612Good 2
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            51 * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 24,
      residueDivisibilityCheck (candidate22Delta612Change i) 12
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 12] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta612Choose2At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_8_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At9 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_9_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At10 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_10_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta612Choose2At11 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta612Residue2_11_checked b c
          hgood⟩

end Freely290
