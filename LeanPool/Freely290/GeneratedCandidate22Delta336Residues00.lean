/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta336ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 336 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 0 table.
-/
def candidate22Delta336Choose0At0 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1, 0,
          1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0,
          2, 1, 0, 1, 0, 1, 0, 1, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_0_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 0
        candidate22Delta336Choose0At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 1 table.
-/
def candidate22Delta336Choose0At1 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_1_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 1
        candidate22Delta336Choose0At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 2 table.
-/
def candidate22Delta336Choose0At2 (b c : Fin 8) : Fin 10 :=
  (#[0, 3, 0, 3, 0, 3, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
          1, 0, 1, 0, 0, 3, 0, 3, 0, 3, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 1, 0, 1, 0, 1, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_2_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 2
        candidate22Delta336Choose0At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 3 table.
-/
def candidate22Delta336Choose0At3 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_3_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 3
        candidate22Delta336Choose0At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 4 table.
-/
def candidate22Delta336Choose0At4 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 1, 0, 1, 0,
          1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0,
          2, 1, 0, 1, 0, 1, 0, 1, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_4_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 4
        candidate22Delta336Choose0At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 5 table.
-/
def candidate22Delta336Choose0At5 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_5_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 5
        candidate22Delta336Choose0At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 6 table.
-/
def candidate22Delta336Choose0At6 (b c : Fin 8) : Fin 10 :=
  (#[0, 3, 0, 3, 0, 3, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
          1, 0, 1, 0, 0, 3, 0, 3, 0, 3, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 1, 0, 1, 0, 1, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_6_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 6
        candidate22Delta336Choose0At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 336 choose 0 7 table.
-/
def candidate22Delta336Choose0At7 (b c : Fin 8) : Fin 10 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 10)).getD
    (8 * b.val + c.val) 0

theorem candidate22Delta336Residue0_7_checked :
    rationalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneOneThree) 8 7
        candidate22Delta336Change (candidate22Delta336Good 0) 0 7
        candidate22Delta336Choose0At7 =
      true :=
  by decide +kernel

theorem candidate22Delta336Residues0_cover (a b c : Fin 8)
    (hgood :
      candidate22Delta336Good 0
          (matrixValue (regularDiagonalMatrix .oneOneThree)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            7 * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 10,
      residueDivisibilityCheck (candidate22Delta336Change i) 8
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 8] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta336Choose0At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta336Choose0At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta336Residue0_7_checked b c
          hgood⟩

end Freely290
