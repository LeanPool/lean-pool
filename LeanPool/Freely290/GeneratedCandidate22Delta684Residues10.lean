/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta684ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 684 residues 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 0 table.
-/
def candidate22Delta684Choose10At0 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0,
          0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 0, 0, 0,
          0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_0_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 0 candidate22Delta684Choose10At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 1 table.
-/
def candidate22Delta684Choose10At1 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 13, 0, 0, 0, 0, 0, 0, 22,
          0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 17, 0, 0, 0, 0, 0, 0, 11, 0, 0, 6, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 29, 0, 0, 16, 0, 0, 0, 0, 0, 0, 15, 0, 0, 13, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          11, 0, 0, 6, 0, 0, 0, 0, 0, 0, 20, 0, 0, 17] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_1_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 1 candidate22Delta684Choose10At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 2 table.
-/
def candidate22Delta684Choose10At2 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0,
          0, 0, 14, 22, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 35, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 48,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0,
          23, 39, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 16, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_2_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 2 candidate22Delta684Choose10At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 3 table.
-/
def candidate22Delta684Choose10At3 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_3_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 3 candidate22Delta684Choose10At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 4 table.
-/
def candidate22Delta684Choose10At4 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 20, 0, 0, 0, 0, 0, 0, 6, 0,
          0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 15, 0, 0, 0, 0, 0, 0, 16, 0, 0, 22, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 6, 0, 0, 11, 0, 0, 0, 0, 0, 0, 17, 0, 0, 20, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16,
          0, 0, 29, 0, 0, 0, 0, 0, 0, 13, 0, 0, 15] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_4_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 4 candidate22Delta684Choose10At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 5 table.
-/
def candidate22Delta684Choose10At5 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 34, 0, 0, 0, 0, 13, 29, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          20, 0, 0, 0, 0, 34, 18, 0, 0, 0, 0, 6, 0, 0, 0, 29, 0, 0, 0, 0, 18, 34, 0, 0, 0,
          0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 6, 20, 0, 0, 0, 0, 34, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_5_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 5 candidate22Delta684Choose10At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 6 table.
-/
def candidate22Delta684Choose10At6 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 19, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_6_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 6 candidate22Delta684Choose10At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 7 table.
-/
def candidate22Delta684Choose10At7 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0,
          0, 0, 23, 31, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 24, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 16,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 0, 0, 0, 0,
          14, 11, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 15, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_7_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 7 candidate22Delta684Choose10At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 8 table.
-/
def candidate22Delta684Choose10At8 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0,
          0, 0, 31, 23, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 15, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 17,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0,
          11, 14, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 46, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_8_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 8 candidate22Delta684Choose10At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 9 table.
-/
def candidate22Delta684Choose10At9 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 26, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_9_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 9 candidate22Delta684Choose10At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 10
table.
-/
def candidate22Delta684Choose10At10 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 13, 0, 0, 0, 0, 36, 42, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          34, 0, 0, 0, 0, 13, 6, 0, 0, 0, 0, 18, 0, 0, 0, 42, 0, 0, 0, 0, 6, 13, 0, 0, 0,
          0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 18, 34, 0, 0, 0, 0, 13, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_10_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 10 candidate22Delta684Choose10At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 11
table.
-/
def candidate22Delta684Choose10At11 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 16, 0, 0, 0, 0, 0, 0, 15,
          0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 6, 0, 0, 0, 0, 0, 0, 20, 0, 0, 28, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 18, 0, 0, 13, 0, 0, 0, 0, 0, 0, 22, 0, 0, 34, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          35, 0, 0, 17, 0, 0, 0, 0, 0, 0, 24, 0, 0, 23] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_11_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 11 candidate22Delta684Choose10At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 12
table.
-/
def candidate22Delta684Choose10At12 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_12_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 12 candidate22Delta684Choose10At12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 13
table.
-/
def candidate22Delta684Choose10At13 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0,
          0, 0, 11, 28, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 16, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 24,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0,
          31, 44, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 17, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_13_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 13 candidate22Delta684Choose10At13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 684 choose 10 14
table.
-/
def candidate22Delta684Choose10At14 (b c : Fin 15) : Fin 65 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 11, 0, 0, 0, 0, 0, 0, 28, 0,
          0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 22, 0, 0, 0, 0, 0, 0, 14, 0, 0, 15, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 17, 0, 0, 35, 0, 0, 0, 0, 0, 0, 23, 0, 0, 24, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          13, 0, 0, 18, 0, 0, 0, 0, 0, 0, 34, 0, 0, 22] :
        Array (Fin 65)).getD
    (15 * b.val + c.val) 0

theorem candidate22Delta684Residue10_14_checked :
    rationalThreeSquaresResidueBlockCheck 15 19 candidate22Delta684Change
        (candidate22Delta684Good 10) 10 14 candidate22Delta684Choose10At14 =
      true :=
  by decide +kernel

theorem candidate22Delta684Residues10_cover (a b c : Fin 15)
    (hgood :
      candidate22Delta684Good 10
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + 19 * (10 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 65,
      residueDivisibilityCheck (candidate22Delta684Change i) 15
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (10 : ℤ) % 15] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta684Choose10At0 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_0_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At1 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_1_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At2 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_2_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At3 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_3_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At4 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_4_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At5 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_5_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At6 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_6_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At7 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_7_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At8 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_8_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At9 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta684Residue10_9_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At10 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta684Residue10_10_checked b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At11 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta684Residue10_11_checked b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At12 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta684Residue10_12_checked b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At13 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta684Residue10_13_checked b c hgood⟩
  · exact
      ⟨candidate22Delta684Choose10At14 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta684Residue10_14_checked b c hgood⟩

end Freely290
