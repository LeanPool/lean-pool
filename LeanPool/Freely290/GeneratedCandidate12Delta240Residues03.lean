/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta240TransferCore
import LeanPool.Freely290.DiagonalResidueReplay

/-! # Generated candidate 12 delta 240 residues 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped DiagonalResidueReplay

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 00
table.
-/
def candidate12Delta240Selector3A00 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A00_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 0 candidate12Delta240Selector3A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 01
table.
-/
def candidate12Delta240Selector3A01 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0,
          0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 9] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A01_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 1 candidate12Delta240Selector3A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 02
table.
-/
def candidate12Delta240Selector3A02 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A02_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 2 candidate12Delta240Selector3A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 03
table.
-/
def candidate12Delta240Selector3A03 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 7, 0,
          0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
          7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          12, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A03_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 3 candidate12Delta240Selector3A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 04
table.
-/
def candidate12Delta240Selector3A04 (b c : Fin 14) : Fin 54 :=
  (#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A04_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 4 candidate12Delta240Selector3A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 05
table.
-/
def candidate12Delta240Selector3A05 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0,
          0, 0, 10, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0,
          0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A05_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 5 candidate12Delta240Selector3A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 06
table.
-/
def candidate12Delta240Selector3A06 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A06_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 6 candidate12Delta240Selector3A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 07
table.
-/
def candidate12Delta240Selector3A07 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 16, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
          0, 0, 0, 0, 0, 0, 0, 11, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A07_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 7 candidate12Delta240Selector3A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 08
table.
-/
def candidate12Delta240Selector3A08 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A08_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 8 candidate12Delta240Selector3A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 09
table.
-/
def candidate12Delta240Selector3A09 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 5, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
          6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0,
          0, 0, 0, 5, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0,
          0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A09_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 9 candidate12Delta240Selector3A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 10
table.
-/
def candidate12Delta240Selector3A10 (b c : Fin 14) : Fin 54 :=
  (#[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A10_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 10 candidate12Delta240Selector3A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 11
table.
-/
def candidate12Delta240Selector3A11 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 4, 0,
          0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A11_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 11 candidate12Delta240Selector3A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 12
table.
-/
def candidate12Delta240Selector3A12 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A12_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 12 candidate12Delta240Selector3A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 240 selector 3 a 13
table.
-/
def candidate12Delta240Selector3A13 (b c : Fin 14) : Fin 54 :=
  (#[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0,
          0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0,
          0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 3] :
        Array (Fin 54)).getD
    (14 * b.val + c.val) 0

theorem candidate12Delta240Selector3A13_checked :
    rationalThreeSquaresResidueBlockCheck 14 60 candidate12Delta240Changes
        (candidate12Delta240Good 3) 3 13 candidate12Delta240Selector3A13 =
      true :=
  by decide +kernel

theorem candidate12Delta240ResidueCover3 (a b c : Fin 14)
    (h :
      candidate12Delta240Good 3
          ((a.val : ℤ) ^ 2 + (b.val : ℤ) ^ 2 + (c.val : ℤ) ^ 2 + (60 : ℤ) * (3 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 54,
      residueDivisibilityCheck (candidate12Delta240Changes i) 14
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (3 : ℤ) % 14] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta240Selector3A00 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A00_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A01 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A01_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A02 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A02_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A03 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A03_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A04 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A04_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A05 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A05_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A06 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A06_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A07 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A07_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A08 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A08_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A09 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A09_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A10 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A10_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A11 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A11_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A12 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A12_checked b c h⟩
  · exact
      ⟨candidate12Delta240Selector3A13 b c,
        rationalThreeSquaresResidueBlockCheck_sound
          candidate12Delta240Selector3A13_checked b c h⟩

end Freely290
