/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta348ResidueData
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 22 delta 348 residues 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 0 table.
-/
def candidate22Delta348Choose6At0 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0,
          0, 0, 6, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          13, 0, 0, 8, 0, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0, 10, 0, 0, 0, 6, 20, 0, 0, 0, 0, 2,
          0, 0, 0, 0, 16, 4, 0, 0, 0, 0, 15, 0, 19, 0, 0, 0, 0, 11, 23, 0, 0, 0, 0, 12, 0,
          0, 0, 0, 17, 1, 0, 0, 7, 5, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 16, 0, 0, 3, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 9, 0, 0, 0, 0,
          10, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 13] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_0_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 0 candidate22Delta348Choose6At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 1 table.
-/
def candidate22Delta348Choose6At1 (b c : Fin 13) : Fin 54 :=
  (#[0, 2, 0, 0, 0, 0, 5, 10, 0, 0, 0, 0, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0,
          0, 0, 0, 0, 14, 5, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0, 3, 0, 0,
          0, 0, 28, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          29, 28, 0, 0, 0, 0, 0, 0, 6, 8, 0, 0, 0, 14, 5, 0, 0, 0, 0, 0, 0, 31, 25, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 21, 0, 0, 0, 0,
          13, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 4, 22, 0, 0, 0, 0, 0, 2,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_1_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 1 candidate22Delta348Choose6At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 2 table.
-/
def candidate22Delta348Choose6At2 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 15, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 12, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 24, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
          0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 6, 0, 0, 4, 0, 0, 7, 0, 0,
          9, 0, 0, 0, 0, 23, 13, 0, 0, 0, 0, 12, 0, 2, 0, 0, 0, 0, 3, 16, 0, 0, 0, 0, 6,
          0, 0, 0, 0, 0, 11, 0, 0, 9, 0, 0, 5, 0, 11, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 7, 30, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 2, 35, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_2_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 2 candidate22Delta348Choose6At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 3 table.
-/
def candidate22Delta348Choose6At3 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 25, 3, 0, 0, 0, 0, 10, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 18, 0, 0, 29, 7, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 16, 11, 0, 0, 0, 0,
          4, 0, 14, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 7, 0, 13, 0, 0, 0, 0, 0, 0, 14, 0, 1, 0,
          0, 0, 0, 4, 23, 0, 0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 8, 2, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
          0, 0, 0, 0, 13, 25, 0, 0, 0, 0, 2] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_3_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 3 candidate22Delta348Choose6At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 4 table.
-/
def candidate22Delta348Choose6At4 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 7, 0, 0, 8, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 11, 0,
          32, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 5, 3, 0, 0, 6, 2, 0, 0, 0, 0, 16,
          0, 3, 0, 0, 0, 0, 0, 0, 2, 0, 15, 10, 0, 0, 17, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0,
          0, 30, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 17, 0, 6, 0, 0, 0, 0, 0, 0, 4, 0, 23, 0,
          0, 0, 0, 3, 4, 0, 0, 13, 10, 0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 7, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_4_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 4 candidate22Delta348Choose6At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 5 table.
-/
def candidate22Delta348Choose6At5 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 9, 16, 0, 0, 14, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          11, 0, 0, 7, 0, 0, 1, 0, 0, 5, 0, 0, 0, 0, 0, 12, 5, 0, 0, 9, 34, 0, 0, 0, 19,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 0, 0, 11, 0, 4, 1, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          7, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 15, 0, 0, 9, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0,
          0, 0, 29, 6, 0, 0, 10, 2, 0, 0, 0, 0, 0, 6, 0, 0, 27, 0, 0, 0, 0, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_5_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 5 candidate22Delta348Choose6At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 6 table.
-/
def candidate22Delta348Choose6At6 (b c : Fin 13) : Fin 54 :=
  (#[0, 6, 0, 0, 0, 0, 27, 21, 0, 0, 0, 0, 4, 3, 0, 23, 7, 0, 0, 0, 0, 0, 0, 1, 6, 0, 0,
          31, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 5, 0, 24, 0, 9, 0, 0, 0, 0, 0, 0, 4, 0, 11, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          5, 0, 0, 0, 0, 0, 0, 6, 0, 27, 0, 10, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 28, 13, 0,
          9, 15, 0, 0, 0, 0, 0, 0, 0, 16, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_6_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 6 candidate22Delta348Choose6At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 7 table.
-/
def candidate22Delta348Choose6At7 (b c : Fin 13) : Fin 54 :=
  (#[0, 7, 0, 0, 0, 0, 6, 9, 0, 0, 0, 0, 0, 8, 0, 3, 6, 0, 0, 0, 0, 0, 0, 14, 11, 0, 0, 9,
          0, 0, 0, 0, 11, 24, 0, 0, 0, 0, 32, 0, 2, 0, 13, 0, 0, 0, 0, 0, 0, 6, 0, 24, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          29, 0, 9, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 30, 0, 0, 0, 0, 21, 4, 0, 0, 0, 0, 6,
          18, 0, 4, 22, 0, 0, 0, 0, 0, 0, 2, 13, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_7_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 7 candidate22Delta348Choose6At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 8 table.
-/
def candidate22Delta348Choose6At8 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 2, 7, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 0, 6, 0, 0, 11, 0, 0, 4, 0, 0, 0, 0, 0, 36, 28, 0, 0, 5, 19, 0, 0, 0, 12,
          0, 0, 7, 0, 0, 0, 0, 0, 0, 1, 0, 0, 9, 0, 22, 14, 0, 0, 0, 0, 0, 0, 8, 16, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0,
          21, 3, 0, 0, 0, 0, 0, 0, 22, 14, 0, 2, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 15, 5, 0, 0, 21, 27, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 9, 0, 0, 13, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_8_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 8 candidate22Delta348Choose6At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 9 table.
-/
def candidate22Delta348Choose6At9 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 8, 0, 0, 13, 0, 0, 3, 0, 0, 14, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 22, 0, 0, 0, 10,
          0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 4, 11, 0, 0, 8, 0, 0, 0, 0, 0,
          2, 0, 5, 0, 0, 0, 0, 0, 0, 8, 0, 4, 1, 0, 0, 31, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 10, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 11, 0, 3, 0, 0, 0, 0, 0, 0, 10, 0, 5, 0,
          0, 0, 0, 7, 18, 0, 0, 4, 1, 0, 0, 0, 5, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0,
          0, 0, 0, 14, 0, 0, 0, 0, 2, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_9_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 9 candidate22Delta348Choose6At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 10 table.
-/
def candidate22Delta348Choose6At10 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 11, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 5, 27, 0, 0, 13, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 10,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 0,
          0, 0, 1, 12, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 9, 3, 0, 0, 27, 8, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11,
          0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_10_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 10 candidate22Delta348Choose6At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 11 table.
-/
def candidate22Delta348Choose6At11 (b c : Fin 13) : Fin 54 :=
  (#[0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 24, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 5, 4, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          7, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 1, 0, 0, 7, 0, 0, 6, 0, 0, 7, 0,
          0, 0, 0, 0, 11, 0, 0, 0, 0, 1, 0, 21, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 6,
          0, 0, 0, 0, 0, 23, 0, 0, 13, 0, 12, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 7, 0, 0, 1, 10, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 33, 4, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_11_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 11 candidate22Delta348Choose6At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 348 choose 6 12 table.
-/
def candidate22Delta348Choose6At12 (b c : Fin 13) : Fin 54 :=
  (#[0, 3, 0, 0, 0, 0, 20, 17, 0, 0, 0, 0, 13, 17, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 7, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 13, 21, 0, 0, 0, 0, 5, 0,
          0, 0, 0, 13, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6,
          0, 0, 9, 0, 0, 0, 0, 0, 0, 30, 27, 0, 3, 0, 1, 32, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 3, 0, 0, 0, 0, 6,
          0, 0, 0, 0, 26, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 15, 0,
          0, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0] :
        Array (Fin 54)).getD
    (13 * b.val + c.val) 0

theorem candidate22Delta348Residue6_12_checked :
    rationalThreeSquaresResidueBlockCheck 13 87 candidate22Delta348Change
        (candidate22Delta348Good 6) 6 12 candidate22Delta348Choose6At12 =
      true :=
  by decide +kernel

theorem candidate22Delta348Residues6_cover (a b c : Fin 13)
    (hgood :
      candidate22Delta348Good 6
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + 87 * (6 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 54,
      residueDivisibilityCheck (candidate22Delta348Change i) 13
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (6 : ℤ) % 13] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta348Choose6At0 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_0_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At1 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_1_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At2 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_2_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At3 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_3_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At4 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_4_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At5 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_5_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At6 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_6_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At7 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_7_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At8 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_8_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At9 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_9_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At10 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_10_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At11 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_11_checked
          b c hgood⟩
  · exact
      ⟨candidate22Delta348Choose6At12 b c,
        rationalThreeSquaresResidueBlockCheck_sound candidate22Delta348Residue6_12_checked
          b c hgood⟩

end Freely290
