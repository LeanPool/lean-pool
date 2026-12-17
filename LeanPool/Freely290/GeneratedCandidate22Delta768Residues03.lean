/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta768ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 768 residues 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 0 table.
-/
def candidate22Delta768Choose3At0 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 0
        candidate22Delta768Choose3At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 1 table.
-/
def candidate22Delta768Choose3At1 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 0, 5, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 1
        candidate22Delta768Choose3At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 2 table.
-/
def candidate22Delta768Choose3At2 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 2
        candidate22Delta768Choose3At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 3 table.
-/
def candidate22Delta768Choose3At3 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0,
          7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 4, 0, 0, 0, 3, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 3
        candidate22Delta768Choose3At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 4 table.
-/
def candidate22Delta768Choose3At4 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 4
        candidate22Delta768Choose3At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 5 table.
-/
def candidate22Delta768Choose3At5 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 5, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 5
        candidate22Delta768Choose3At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 6 table.
-/
def candidate22Delta768Choose3At6 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 6
        candidate22Delta768Choose3At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 768 choose 3 7 table.
-/
def candidate22Delta768Choose3At7 (b c : Fin 8) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 3, 0, 0, 0, 4, 0, 0, 0] :
        Array (Fin 18)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta768Residue3_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 1
        candidate22Delta768Change (candidate22Delta768Good 3) 3 7
        candidate22Delta768Choose3At7 =
      true :=
  by decide +kernel

theorem candidate22Delta768Residues3_cover (a b c : Fin 8)
    (hgood :
      candidate22Delta768Good 3
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            1 * (3 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 18,
      residueDivisibilityCheck (candidate22Delta768Change i) 8
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (3 : ℤ) % 8] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta768Choose3At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta768Choose3At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta768Residue3_7_checked b c
          hgood⟩

end Freely290
