/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta684ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 684 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 0 table.
-/
def candidate22Delta684Choose0At0 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 2, 5, 30, 2, 5, 0, 2, 5, 0, 2, 5,
          19, 2, 5, 0, 5, 2, 0, 5, 2, 30, 5, 2, 19, 5, 2, 0, 5, 2, 0, 25, 0, 0, 26, 0, 0,
          0, 0, 0, 0, 25, 0, 0, 26, 0, 2, 5, 19, 2, 5, 0, 2, 5, 0, 2, 5, 30, 2, 5, 19, 5,
          2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 25, 0, 0, 0, 0, 25, 26, 0, 0, 0, 0,
          26, 0, 0, 2, 5, 0, 2, 5, 30, 2, 5, 19, 2, 5, 0, 2, 5, 0, 5, 2, 0, 5, 2, 19, 5,
          2, 30, 5, 2, 0, 5, 2, 0, 0, 26, 0, 0, 0, 0, 26, 25, 0, 0, 0, 0, 25, 0, 19, 2, 5,
          0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 30, 5, 2, 0, 5, 2, 0, 5, 2, 19, 5,
          2, 0, 26, 0, 0, 25, 0, 0, 0, 0, 0, 0, 26, 0, 0, 25, 0, 2, 5, 0, 2, 5, 19, 2, 5,
          30, 2, 5, 0, 2, 5, 0, 5, 2, 19, 5, 2, 0, 5, 2, 0, 5, 2, 30, 5, 2] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_0_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 0 candidate22Delta684Choose0At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 1 table.
-/
def candidate22Delta684Choose0At1 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 3, 19, 0, 3, 0, 0, 3, 0, 0, 3, 30, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
          0, 0, 4, 0, 0, 4, 0, 18, 4, 0, 0, 4, 13, 0, 4, 0, 0, 26, 0, 3, 0, 0, 3, 0, 0, 3,
          0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0, 18, 4, 0,
          0, 4, 17, 24, 4, 0, 0, 4, 13, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1,
          0, 0, 1, 0, 23, 1, 0, 0, 1, 11, 0, 1, 0, 0, 4, 0, 0, 4, 0, 14, 4, 0, 0, 4, 22,
          0, 4, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 20, 1, 0, 0, 1,
          16, 15, 1, 0, 0, 1, 6, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 25, 0, 3,
          0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 20, 1, 0, 0, 1, 6, 0, 1, 0,
          0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_1_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 1 candidate22Delta684Choose0At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 2 table.
-/
def candidate22Delta684Choose0At2 (b c : Fin 15) : Fin 65 :=
  (#[0, 3, 0, 0, 3, 0, 19, 3, 0, 30, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 22, 4, 0, 0, 4, 14, 0,
          4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 13, 4, 0, 0, 4, 18, 0, 4, 0, 0, 1, 15, 0, 1,
          20, 0, 1, 0, 0, 1, 0, 6, 1, 0, 16, 26, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0,
          4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
          1, 0, 0, 25, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 24, 0, 4, 18, 0, 4, 0,
          0, 4, 0, 13, 4, 0, 17, 1, 0, 0, 1, 0, 6, 1, 0, 0, 1, 20, 0, 1, 0, 0, 0, 3, 0, 0,
          3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 1,
          0, 0, 1, 0, 11, 1, 0, 0, 1, 23, 0, 1, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_2_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 2 candidate22Delta684Choose0At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 3 table.
-/
def candidate22Delta684Choose0At3 (b c : Fin 15) : Fin 65 :=
  (#[0, 21, 0, 0, 32, 0, 0, 0, 0, 0, 0, 21, 0, 0, 32, 32, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          0, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 21, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 0, 5,
          2, 21, 5, 2, 19, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 25, 0, 0, 0, 0,
          0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2,
          0, 5, 2, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 21, 2,
          5, 19, 2, 5, 0, 2, 5, 32, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          21, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_3_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 3 candidate22Delta684Choose0At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 4 table.
-/
def candidate22Delta684Choose0At4 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 3, 30, 0, 3, 0, 0, 3, 0, 0, 3, 19, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
          0, 0, 4, 0, 0, 4, 0, 14, 4, 0, 0, 4, 22, 0, 4, 0, 0, 25, 0, 3, 0, 0, 3, 0, 0, 3,
          0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0, 24, 4, 0,
          0, 4, 13, 18, 4, 0, 0, 4, 17, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1,
          0, 0, 1, 0, 20, 1, 0, 0, 1, 6, 0, 1, 0, 0, 4, 0, 0, 4, 0, 18, 4, 0, 0, 4, 13, 0,
          4, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 15, 1, 0, 0, 1, 6,
          20, 1, 0, 0, 1, 16, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 26, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 23, 1, 0, 0, 1, 11, 0, 1, 0, 0,
          4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_4_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 4 candidate22Delta684Choose0At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 5 table.
-/
def candidate22Delta684Choose0At5 (b c : Fin 15) : Fin 65 :=
  (#[19, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 22, 4, 0, 0, 4, 24, 17, 4, 0, 0,
          4, 14, 0, 1, 15, 0, 1, 23, 0, 1, 0, 0, 1, 0, 11, 1, 0, 16, 0, 3, 0, 0, 3, 0, 19,
          3, 0, 26, 3, 0, 0, 3, 0, 4, 0, 17, 4, 0, 0, 4, 14, 22, 4, 0, 0, 4, 24, 0, 1, 0,
          0, 1, 0, 6, 1, 0, 0, 1, 15, 0, 1, 0, 0, 0, 3, 0, 26, 3, 0, 0, 3, 0, 0, 3, 0, 19,
          3, 0, 4, 14, 0, 4, 24, 0, 4, 0, 0, 4, 0, 17, 4, 0, 22, 1, 23, 0, 1, 15, 0, 1, 0,
          0, 1, 0, 16, 1, 0, 11, 0, 3, 0, 19, 3, 0, 0, 3, 0, 0, 3, 0, 26, 3, 0, 4, 0, 0,
          4, 0, 13, 4, 0, 0, 4, 14, 0, 4, 0, 0, 1, 0, 16, 1, 0, 0, 1, 23, 11, 1, 0, 0, 1,
          15, 0, 0, 3, 0, 0, 3, 0, 26, 3, 0, 19, 3, 0, 0, 3, 0, 4, 24, 0, 4, 14, 0, 4, 0,
          0, 4, 0, 22, 4, 0, 17, 1, 0, 11, 1, 0, 0, 1, 15, 16, 1, 0, 0, 1, 23, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_5_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 5 candidate22Delta684Choose0At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 6 table.
-/
def candidate22Delta684Choose0At6 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 21, 0, 0, 0, 0, 21, 32, 0, 0, 0, 0, 32, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          0, 2, 5, 32, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 21, 0, 0,
          0, 0, 21, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 19,
          5, 2, 0, 5, 2, 0, 5, 2, 21, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          32, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 21, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5,
          2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 19, 2, 5, 0,
          2, 5, 0, 2, 5, 21, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0,
          0, 0, 25, 0, 0, 0, 0, 25, 0, 0, 0, 0, 21, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2,
          5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_6_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 6 candidate22Delta684Choose0At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 7 table.
-/
def candidate22Delta684Choose0At7 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 3, 0, 0, 3, 19, 0, 3, 30, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 20, 1, 0, 0, 1, 6, 0,
          1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3,
          0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 23, 1, 0, 0, 1, 11, 0, 1, 0, 0, 4, 13, 0, 4,
          17, 0, 4, 0, 0, 4, 0, 24, 4, 0, 18, 26, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0,
          3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0,
          0, 4, 0, 0, 25, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 6, 0, 1, 16, 0, 1,
          0, 0, 1, 0, 15, 1, 0, 20, 4, 0, 0, 4, 0, 14, 4, 0, 0, 4, 22, 0, 4, 0, 0, 0, 0,
          3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0,
          0, 4, 0, 0, 4, 0, 18, 4, 0, 0, 4, 13, 0, 4, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_7_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 7 candidate22Delta684Choose0At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 8 table.
-/
def candidate22Delta684Choose0At8 (b c : Fin 15) : Fin 65 :=
  (#[0, 3, 0, 0, 3, 0, 30, 3, 0, 19, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 13, 4, 0, 0, 4, 18, 0,
          4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 22, 4, 0, 0, 4, 14, 0, 4, 0, 0, 1, 20, 0, 1,
          15, 0, 1, 0, 0, 1, 0, 16, 1, 0, 6, 25, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0,
          4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0,
          1, 0, 0, 26, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 18, 0, 4, 24, 0, 4, 0,
          0, 4, 0, 17, 4, 0, 13, 1, 0, 0, 1, 0, 11, 1, 0, 0, 1, 23, 0, 1, 0, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0,
          1, 0, 0, 1, 0, 6, 1, 0, 0, 1, 20, 0, 1, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_8_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 8 candidate22Delta684Choose0At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 9 table.
-/
def candidate22Delta684Choose0At9 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 32, 0, 0, 0, 0, 32, 21, 0, 0, 0, 0, 21, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          0, 2, 5, 21, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 25, 0, 0,
          0, 0, 25, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 21,
          5, 2, 0, 5, 2, 0, 5, 2, 19, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          21, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 32, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5,
          2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 21, 2, 5, 0,
          2, 5, 0, 2, 5, 19, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0,
          0, 0, 21, 0, 0, 0, 0, 21, 0, 0, 0, 0, 32, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2,
          5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_9_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 9 candidate22Delta684Choose0At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 10 table.
-/
def candidate22Delta684Choose0At10 (b c : Fin 15) : Fin 65 :=
  (#[19, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 23, 1, 0, 0, 1, 16, 15, 1, 0, 0,
          1, 11, 0, 4, 17, 0, 4, 22, 0, 4, 0, 0, 4, 0, 14, 4, 0, 24, 0, 0, 3, 0, 0, 3, 19,
          0, 3, 26, 0, 3, 0, 0, 3, 1, 0, 15, 1, 0, 0, 1, 11, 23, 1, 0, 0, 1, 16, 0, 4, 0,
          0, 4, 0, 14, 4, 0, 0, 4, 13, 0, 4, 0, 0, 0, 0, 3, 26, 0, 3, 0, 0, 3, 0, 0, 3,
          19, 0, 3, 1, 11, 0, 1, 16, 0, 1, 0, 0, 1, 0, 15, 1, 0, 23, 4, 22, 0, 4, 17, 0,
          4, 0, 0, 4, 0, 24, 4, 0, 14, 0, 0, 3, 19, 0, 3, 0, 0, 3, 0, 0, 3, 26, 0, 3, 1,
          0, 0, 1, 0, 15, 1, 0, 0, 1, 6, 0, 1, 0, 0, 4, 0, 24, 4, 0, 0, 4, 22, 14, 4, 0,
          0, 4, 17, 0, 0, 0, 3, 0, 0, 3, 26, 0, 3, 19, 0, 3, 0, 0, 3, 1, 16, 0, 1, 11, 0,
          1, 0, 0, 1, 0, 23, 1, 0, 15, 4, 0, 14, 4, 0, 0, 4, 17, 24, 4, 0, 0, 4, 22, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_10_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 10 candidate22Delta684Choose0At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 11 table.
-/
def candidate22Delta684Choose0At11 (b c : Fin 15) : Fin 65 :=
  (#[0, 3, 0, 19, 3, 0, 0, 3, 0, 0, 3, 0, 30, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4,
          0, 0, 1, 0, 0, 1, 0, 11, 1, 0, 0, 1, 23, 0, 1, 0, 0, 26, 3, 0, 0, 3, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, 16, 1, 0,
          0, 1, 20, 6, 1, 0, 0, 1, 15, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4,
          0, 0, 4, 0, 13, 4, 0, 0, 4, 18, 0, 4, 0, 0, 1, 0, 0, 1, 0, 6, 1, 0, 0, 1, 20, 0,
          1, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 17, 4, 0, 0, 4, 18,
          13, 4, 0, 0, 4, 24, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 25, 3, 0, 0,
          3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 22, 4, 0, 0, 4, 14, 0, 4, 0, 0,
          1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_11_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 11 candidate22Delta684Choose0At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 12 table.
-/
def candidate22Delta684Choose0At12 (b c : Fin 15) : Fin 65 :=
  (#[0, 32, 0, 0, 21, 0, 0, 0, 0, 0, 0, 32, 0, 0, 21, 21, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          0, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 32, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 0, 5,
          2, 19, 5, 2, 21, 5, 2, 0, 5, 2, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 21, 0, 0, 0, 0,
          0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2,
          0, 5, 2, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 19, 2,
          5, 21, 2, 5, 0, 2, 5, 21, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5, 0, 2, 5,
          32, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2, 0, 5, 2] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_12_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 12 candidate22Delta684Choose0At12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 13 table.
-/
def candidate22Delta684Choose0At13 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 3, 0, 0, 3, 30, 0, 3, 19, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 23, 1, 0, 0, 1, 11, 0,
          1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3,
          0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 20, 1, 0, 0, 1, 6, 0, 1, 0, 0, 4, 17, 0, 4, 13,
          0, 4, 0, 0, 4, 0, 18, 4, 0, 24, 25, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1,
          0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4,
          0, 0, 26, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 16, 0, 1, 6, 0, 1, 0, 0,
          1, 0, 20, 1, 0, 15, 4, 0, 0, 4, 0, 18, 4, 0, 0, 4, 13, 0, 4, 0, 0, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4,
          0, 0, 4, 0, 14, 4, 0, 0, 4, 22, 0, 4, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_13_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 13 candidate22Delta684Choose0At13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 0 14 table.
-/
def candidate22Delta684Choose0At14 (b c : Fin 15) : Fin 65 :=
  (#[0, 3, 0, 30, 3, 0, 0, 3, 0, 0, 3, 0, 19, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4,
          0, 0, 1, 0, 0, 1, 0, 6, 1, 0, 0, 1, 20, 0, 1, 0, 0, 25, 3, 0, 0, 3, 0, 0, 3, 0,
          0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, 6, 1, 0, 0,
          1, 15, 16, 1, 0, 0, 1, 20, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0,
          0, 4, 0, 22, 4, 0, 0, 4, 14, 0, 4, 0, 0, 1, 0, 0, 1, 0, 11, 1, 0, 0, 1, 23, 0,
          1, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 13, 4, 0, 0, 4, 24,
          17, 4, 0, 0, 4, 18, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 26, 3, 0, 0,
          3, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 4, 0, 0, 4, 0, 13, 4, 0, 0, 4, 18, 0, 4, 0, 0,
          1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue0_14_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 0) 0 14 candidate22Delta684Choose0At14 =
      true :=
  by decide +kernel

theorem candidate22Delta684Residues0_cover (a b c : Fin 15)
    (hgood :
      candidate22Delta684Good 0
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + 19 * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 65,
      residueDivisibilityCheck (candidate22Delta684Change i) 15
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 15] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta684Choose0At0 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_0_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At1 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_1_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At2 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_2_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At3 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_3_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At4 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_4_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At5 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_5_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At6 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_6_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At7 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_7_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At8 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_8_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At9 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_9_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At10 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_10_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At11 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_11_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At12 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_12_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At13 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_13_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose0At14 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue0_14_checked
          b c hgood⟩

end Freely290
