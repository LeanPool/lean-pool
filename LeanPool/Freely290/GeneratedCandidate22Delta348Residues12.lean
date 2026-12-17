/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta348ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 348 residues 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 0 table.
-/
def candidate22Delta348Choose12At0 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 5, 0, 0, 17, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 20, 0, 0, 10, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_0_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 0 candidate22Delta348Choose12At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 1 table.
-/
def candidate22Delta348Choose12At1 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          9, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 13, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_1_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 1 candidate22Delta348Choose12At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 2 table.
-/
def candidate22Delta348Choose12At2 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 25, 0, 0, 0, 5, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          29, 0, 0, 0, 0, 8, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_2_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 2 candidate22Delta348Choose12At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 3 table.
-/
def candidate22Delta348Choose12At3 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 12, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0,
          0, 11, 0, 0, 0, 0, 0, 0, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
          0, 22, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_3_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 3 candidate22Delta348Choose12At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 4 table.
-/
def candidate22Delta348Choose12At4 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 12,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          0, 0, 0, 0, 0, 6, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 9, 0, 0,
          0, 0, 0, 0, 0, 0, 12, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_4_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 4 candidate22Delta348Choose12At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 5 table.
-/
def candidate22Delta348Choose12At5 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_5_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 5 candidate22Delta348Choose12At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 6 table.
-/
def candidate22Delta348Choose12At6 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0,
          0, 7, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          14, 3, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_6_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 6 candidate22Delta348Choose12At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 7 table.
-/
def candidate22Delta348Choose12At7 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 9, 0, 0, 0, 0, 0, 11, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
          0, 6, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_7_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 7 candidate22Delta348Choose12At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 8 table.
-/
def candidate22Delta348Choose12At8 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_8_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 8 candidate22Delta348Choose12At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 9 table.
-/
def candidate22Delta348Choose12At9 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 0, 7, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_9_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 9 candidate22Delta348Choose12At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 10
table.
-/
def candidate22Delta348Choose12At10 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 6, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 7, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0,
          0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_10_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 10 candidate22Delta348Choose12At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 11
table.
-/
def candidate22Delta348Choose12At11 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0, 17, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 27, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_11_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 11 candidate22Delta348Choose12At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 12 12
table.
-/
def candidate22Delta348Choose12At12 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 23, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          31, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue12_12_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 12) 12 12 candidate22Delta348Choose12At12 =
      true :=
  by decide +kernel

theorem candidate22Delta348Residues12_cover (a b c : Fin 13)
    (hgood :
      candidate22Delta348Good 12
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + 87 * (12 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 54,
      residueDivisibilityCheck (candidate22Delta348Change i) 13
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (12 : ℤ) % 13] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta348Choose12At0 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_0_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At1 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_1_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At2 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_2_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At3 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_3_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At4 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_4_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At5 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_5_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At6 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_6_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At7 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_7_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At8 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_8_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At9 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue12_9_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At10 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta348Residue12_10_checked b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At11 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta348Residue12_11_checked b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose12At12 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate22Delta348Residue12_12_checked b c hgood⟩

end Freely290
