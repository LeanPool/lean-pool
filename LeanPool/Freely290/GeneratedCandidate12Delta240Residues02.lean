/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta240TransferCore
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 12 delta 240 residues 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 00
table.
-/
def candidate12Delta240Selector2A00 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0,
          0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 3] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A00_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 0 candidate12Delta240Selector2A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 01
table.
-/
def candidate12Delta240Selector2A01 (b c : Fin 14) : Fin 54 :=
  (#[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 20,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 5, 0, 0, 0, 0, 4, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A01_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 1 candidate12Delta240Selector2A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 02
table.
-/
def candidate12Delta240Selector2A02 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 28, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
          0, 0, 0, 10, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A02_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 2 candidate12Delta240Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 03
table.
-/
def candidate12Delta240Selector2A03 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A03_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 3 candidate12Delta240Selector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 04
table.
-/
def candidate12Delta240Selector2A04 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A04_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 4 candidate12Delta240Selector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 05
table.
-/
def candidate12Delta240Selector2A05 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0,
          0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 33, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22,
          0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 15,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A05_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 5 candidate12Delta240Selector2A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 06
table.
-/
def candidate12Delta240Selector2A06 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 23, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0,
          0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 7, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A06_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 6 candidate12Delta240Selector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 07
table.
-/
def candidate12Delta240Selector2A07 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 12, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 4, 0, 0,
          0, 0, 0, 12, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 4, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 13, 0, 33, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A07_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 7 candidate12Delta240Selector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 08
table.
-/
def candidate12Delta240Selector2A08 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 3, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0,
          0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 18, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A08_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 8 candidate12Delta240Selector2A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 09
table.
-/
def candidate12Delta240Selector2A09 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0,
          0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 38, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
          0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 4,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A09_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 9 candidate12Delta240Selector2A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 10
table.
-/
def candidate12Delta240Selector2A10 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A10_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 10 candidate12Delta240Selector2A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 11
table.
-/
def candidate12Delta240Selector2A11 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A11_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 11 candidate12Delta240Selector2A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 12
table.
-/
def candidate12Delta240Selector2A12 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 11, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 7, 0, 0, 0, 11, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A12_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 12 candidate12Delta240Selector2A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 2 a 13
table.
-/
def candidate12Delta240Selector2A13 (b c : Fin 14) : Fin 54 :=
  (#[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0,
          35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 22, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector2A13_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 2) 2 13 candidate12Delta240Selector2A13 =
      true :=
  by decide +kernel

theorem candidate12Delta240ResidueCover2 (a b c : Fin 14)
    (h :
      candidate12Delta240Good 2
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + (60 : ℤ) * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 54,
      residueDivisibilityCheck (candidate12Delta240Changes i) 14
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 14] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta240Selector2A00 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A00_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A01 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A01_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A02 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A02_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A03 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A03_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A04 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A04_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A05 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A05_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A06 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A06_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A07 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A07_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A08 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A08_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A09 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A09_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A10 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A10_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A11 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A11_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A12 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A12_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector2A13 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector2A13_checked b c h⟩

end Freely290
