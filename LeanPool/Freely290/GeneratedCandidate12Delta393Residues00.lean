/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta393Core

/-! # Generated candidate 12 delta 393 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 00
table.
-/
def candidate12Delta393Selector0A00 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A00_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 0 candidate12Delta393Selector0A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 01
table.
-/
def candidate12Delta393Selector0A01 (b c : Fin 16) : Fin 18 :=
  (#[0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A01_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 1 candidate12Delta393Selector0A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 02
table.
-/
def candidate12Delta393Selector0A02 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1,
          0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A02_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 2 candidate12Delta393Selector0A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 03
table.
-/
def candidate12Delta393Selector0A03 (b c : Fin 16) : Fin 18 :=
  (#[0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A03_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 3 candidate12Delta393Selector0A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 04
table.
-/
def candidate12Delta393Selector0A04 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A04_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 4 candidate12Delta393Selector0A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 05
table.
-/
def candidate12Delta393Selector0A05 (b c : Fin 16) : Fin 18 :=
  (#[0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A05_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 5 candidate12Delta393Selector0A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 06
table.
-/
def candidate12Delta393Selector0A06 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1,
          0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0,
          1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A06_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 6 candidate12Delta393Selector0A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 07
table.
-/
def candidate12Delta393Selector0A07 (b c : Fin 16) : Fin 18 :=
  (#[0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A07_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 7 candidate12Delta393Selector0A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 08
table.
-/
def candidate12Delta393Selector0A08 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A08_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 8 candidate12Delta393Selector0A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 09
table.
-/
def candidate12Delta393Selector0A09 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A09_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 9 candidate12Delta393Selector0A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 10
table.
-/
def candidate12Delta393Selector0A10 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A10_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 10 candidate12Delta393Selector0A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 11
table.
-/
def candidate12Delta393Selector0A11 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A11_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 11 candidate12Delta393Selector0A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 12
table.
-/
def candidate12Delta393Selector0A12 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A12_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 12 candidate12Delta393Selector0A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 13
table.
-/
def candidate12Delta393Selector0A13 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A13_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 13 candidate12Delta393Selector0A13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 14
table.
-/
def candidate12Delta393Selector0A14 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A14_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 14 candidate12Delta393Selector0A14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 0 a 15
table.
-/
def candidate12Delta393Selector0A15 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector0A15_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 0)
        (OneTwoFiveCanonicalResidues 16) 0 15 candidate12Delta393Selector0A15 =
      true :=
  by decide +kernel

theorem candidate12Delta393ResidueCover0 (a b c : Fin 16)
    (hc : OneTwoFiveCanonicalResidues 16 ![a, b, c])
    (h :
      candidate12Delta393Good 0
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (3930 : ℤ) * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 18,
      residueDivisibilityCheck (candidate12Delta393Changes i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta393Selector0A00 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A00_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A01 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A01_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A02 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A02_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A03 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A03_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A04 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A04_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A05 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A05_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A06 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A06_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A07 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A07_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A08 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A08_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A09 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A09_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A10 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A10_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A11 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A11_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A12 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A12_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A13 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A13_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A14 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A14_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector0A15 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector0A15_checked b c hc h⟩

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 00
table.
-/
def candidate12Delta393Selector1A00 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 3, 0, 5, 0, 0, 0, 0,
          0, 0, 0, 0, 4, 0, 1, 0, 15, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6,
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          5, 0, 3, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 6, 0, 2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A00_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 0 candidate12Delta393Selector1A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 01
table.
-/
def candidate12Delta393Selector1A01 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
          7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A01_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 1 candidate12Delta393Selector1A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 02
table.
-/
def candidate12Delta393Selector1A02 (b c : Fin 16) : Fin 18 :=
  (#[1, 0, 17, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 9, 0, 2, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 3,
          0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 2, 0, 9, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
          0, 0, 0, 0, 0, 0, 10, 0, 3, 0, 10, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 17, 0, 1,
          0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A02_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 2 candidate12Delta393Selector1A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 03
table.
-/
def candidate12Delta393Selector1A03 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0,
          5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A03_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 3 candidate12Delta393Selector1A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 04
table.
-/
def candidate12Delta393Selector1A04 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 5, 0, 3, 0, 0, 0, 0,
          0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 2,
          0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          3, 0, 5, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 1, 0, 4, 0, 1, 0, 7, 0, 0,
          0, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A04_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 4 candidate12Delta393Selector1A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 05
table.
-/
def candidate12Delta393Selector1A05 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A05_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 5 candidate12Delta393Selector1A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 06
table.
-/
def candidate12Delta393Selector1A06 (b c : Fin 16) : Fin 18 :=
  (#[1, 0, 4, 0, 1, 0, 17, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 9, 0, 2, 0, 9, 0, 0, 0, 0,
          0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, 0, 10,
          0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
          9, 0, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 3, 0, 10, 0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0,
          17, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A06_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 6 candidate12Delta393Selector1A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 07
table.
-/
def candidate12Delta393Selector1A07 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7,
          0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A07_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 7 candidate12Delta393Selector1A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 08
table.
-/
def candidate12Delta393Selector1A08 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 3, 0, 5, 0, 0, 0, 0,
          0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
          0, 3, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 15, 0, 1, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 2, 0, 6, 0, 2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A08_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 8 candidate12Delta393Selector1A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 09
table.
-/
def candidate12Delta393Selector1A09 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A09_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 9 candidate12Delta393Selector1A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 10
table.
-/
def candidate12Delta393Selector1A10 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A10_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 10 candidate12Delta393Selector1A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 11
table.
-/
def candidate12Delta393Selector1A11 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A11_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 11 candidate12Delta393Selector1A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 12
table.
-/
def candidate12Delta393Selector1A12 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A12_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 12 candidate12Delta393Selector1A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 13
table.
-/
def candidate12Delta393Selector1A13 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A13_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 13 candidate12Delta393Selector1A13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 14
table.
-/
def candidate12Delta393Selector1A14 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A14_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 14 candidate12Delta393Selector1A14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 1 a 15
table.
-/
def candidate12Delta393Selector1A15 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector1A15_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 1)
        (OneTwoFiveCanonicalResidues 16) 1 15 candidate12Delta393Selector1A15 =
      true :=
  by decide +kernel

theorem candidate12Delta393ResidueCover1 (a b c : Fin 16)
    (hc : OneTwoFiveCanonicalResidues 16 ![a, b, c])
    (h :
      candidate12Delta393Good 1
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (3930 : ℤ) * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 18,
      residueDivisibilityCheck (candidate12Delta393Changes i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta393Selector1A00 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A00_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A01 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A01_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A02 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A02_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A03 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A03_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A04 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A04_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A05 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A05_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A06 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A06_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A07 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A07_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A08 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A08_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A09 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A09_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A10 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A10_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A11 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A11_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A12 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A12_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A13 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A13_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A14 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A14_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector1A15 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector1A15_checked b c hc h⟩

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 00
table.
-/
def candidate12Delta393Selector2A00 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A00_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 0 candidate12Delta393Selector2A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 01
table.
-/
def candidate12Delta393Selector2A01 (b c : Fin 16) : Fin 18 :=
  (#[0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 2, 0, 5, 0, 2, 0, 0, 0,
          0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 6, 0, 3,
          0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0,
          2, 0, 5, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 0, 6, 0, 3, 0, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A01_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 1 candidate12Delta393Selector2A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 02
table.
-/
def candidate12Delta393Selector2A02 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1,
          0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A02_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 2 candidate12Delta393Selector2A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 03
table.
-/
def candidate12Delta393Selector2A03 (b c : Fin 16) : Fin 18 :=
  (#[0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 3, 0, 6, 0, 3, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 2, 0, 5, 0, 2,
          0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0,
          3, 0, 6, 0, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 5, 0, 2, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A03_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 3 candidate12Delta393Selector2A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 04
table.
-/
def candidate12Delta393Selector2A04 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A04_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 4 candidate12Delta393Selector2A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 05
table.
-/
def candidate12Delta393Selector2A05 (b c : Fin 16) : Fin 18 :=
  (#[0, 4, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 2, 0, 5, 0, 2, 0, 5, 0, 0, 0,
          0, 0, 0, 0, 0, 8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 0, 3, 0, 6,
          0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          5, 0, 2, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 6, 0, 3, 0, 6, 0, 3, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A05_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 5 candidate12Delta393Selector2A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 06
table.
-/
def candidate12Delta393Selector2A06 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 7, 0, 1,
          0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0,
          1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 4, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A06_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 6 candidate12Delta393Selector2A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 07
table.
-/
def candidate12Delta393Selector2A07 (b c : Fin 16) : Fin 18 :=
  (#[0, 1, 0, 4, 0, 1, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 0, 6, 0, 3, 0, 6, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 8, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 2, 0, 5,
          0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
          6, 0, 3, 0, 6, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4, 0, 0, 0, 0, 0,
          0, 0, 0, 5, 0, 2, 0, 5, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A07_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 7 candidate12Delta393Selector2A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 08
table.
-/
def candidate12Delta393Selector2A08 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 4, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 7,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          8, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 4, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A08_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 8 candidate12Delta393Selector2A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 09
table.
-/
def candidate12Delta393Selector2A09 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A09_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 9 candidate12Delta393Selector2A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 10
table.
-/
def candidate12Delta393Selector2A10 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A10_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 10 candidate12Delta393Selector2A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 11
table.
-/
def candidate12Delta393Selector2A11 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A11_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 11 candidate12Delta393Selector2A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 12
table.
-/
def candidate12Delta393Selector2A12 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A12_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 12 candidate12Delta393Selector2A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 13
table.
-/
def candidate12Delta393Selector2A13 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A13_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 13 candidate12Delta393Selector2A13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 14
table.
-/
def candidate12Delta393Selector2A14 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A14_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 14 candidate12Delta393Selector2A14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 2 a 15
table.
-/
def candidate12Delta393Selector2A15 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector2A15_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 2)
        (OneTwoFiveCanonicalResidues 16) 2 15 candidate12Delta393Selector2A15 =
      true :=
  by decide +kernel

theorem candidate12Delta393ResidueCover2 (a b c : Fin 16)
    (hc : OneTwoFiveCanonicalResidues 16 ![a, b, c])
    (h :
      candidate12Delta393Good 2
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (3930 : ℤ) * (2 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 18,
      residueDivisibilityCheck (candidate12Delta393Changes i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (2 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta393Selector2A00 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A00_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A01 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A01_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A02 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A02_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A03 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A03_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A04 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A04_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A05 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A05_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A06 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A06_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A07 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A07_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A08 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A08_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A09 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A09_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A10 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A10_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A11 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A11_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A12 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A12_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A13 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A13_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A14 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A14_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector2A15 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector2A15_checked b c hc h⟩

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 00
table.
-/
def candidate12Delta393Selector3A00 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 2, 0, 6, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 5, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6,
          0, 2, 0, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 3, 0, 5, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A00_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 0 candidate12Delta393Selector3A00 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 01
table.
-/
def candidate12Delta393Selector3A01 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A01_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 1 candidate12Delta393Selector3A01 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 02
table.
-/
def candidate12Delta393Selector3A02 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 10, 0, 3, 0, 10, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 9, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          10, 0, 3, 0, 10, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 2, 0, 9, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A02_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 2 candidate12Delta393Selector3A02 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 03
table.
-/
def candidate12Delta393Selector3A03 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A03_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 3 candidate12Delta393Selector3A03 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 04
table.
-/
def candidate12Delta393Selector3A04 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6, 0, 2, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 3, 0,
          5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
          0, 6, 0, 2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 5, 0, 3, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A04_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 4 candidate12Delta393Selector3A04 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 05
table.
-/
def candidate12Delta393Selector3A05 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A05_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 5 candidate12Delta393Selector3A05 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 06
table.
-/
def candidate12Delta393Selector3A06 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, 0, 10, 0, 3, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 9, 0, 2, 0,
          9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
          0, 10, 0, 3, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 9, 0, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A06_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 6 candidate12Delta393Selector3A06 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 07
table.
-/
def candidate12Delta393Selector3A07 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A07_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 7 candidate12Delta393Selector3A07 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 08
table.
-/
def candidate12Delta393Selector3A08 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 0, 2, 0, 6, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 5, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6,
          0, 2, 0, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 3, 0, 5, 0, 3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A08_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 8 candidate12Delta393Selector3A08 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 09
table.
-/
def candidate12Delta393Selector3A09 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A09_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 9 candidate12Delta393Selector3A09 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 10
table.
-/
def candidate12Delta393Selector3A10 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A10_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 10 candidate12Delta393Selector3A10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 11
table.
-/
def candidate12Delta393Selector3A11 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A11_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 11 candidate12Delta393Selector3A11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 12
table.
-/
def candidate12Delta393Selector3A12 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A12_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 12 candidate12Delta393Selector3A12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 13
table.
-/
def candidate12Delta393Selector3A13 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A13_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 13 candidate12Delta393Selector3A13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 14
table.
-/
def candidate12Delta393Selector3A14 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A14_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 14 candidate12Delta393Selector3A14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 12 delta 393 selector 3 a 15
table.
-/
def candidate12Delta393Selector3A15 (b c : Fin 16) : Fin 18 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 18)).getD
    (16 * b.val + c.val) 0

theorem candidate12Delta393Selector3A15_checked :
    rationalCanonicalPeriodicResidueBlockCheck (regularDiagonalMatrix .oneTwoFive) 3930
        candidate12Delta393Changes (candidate12Delta393Good 3)
        (OneTwoFiveCanonicalResidues 16) 3 15 candidate12Delta393Selector3A15 =
      true :=
  by decide +kernel

theorem candidate12Delta393ResidueCover3 (a b c : Fin 16)
    (hc : OneTwoFiveCanonicalResidues 16 ![a, b, c])
    (h :
      candidate12Delta393Good 3
          (matrixValue (regularDiagonalMatrix .oneTwoFive)
              ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            (3930 : ℤ) * (3 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 18,
      residueDivisibilityCheck (candidate12Delta393Changes i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (3 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate12Delta393Selector3A00 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A00_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A01 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A01_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A02 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A02_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A03 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A03_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A04 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A04_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A05 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A05_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A06 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A06_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A07 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A07_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A08 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A08_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A09 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A09_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A10 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A10_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A11 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A11_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A12 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A12_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A13 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A13_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A14 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A14_checked b c hc h⟩
  · exact
      ⟨candidate12Delta393Selector3A15 b c,
        rationalCanonicalPeriodicResidueBlockCheck_sound
          candidate12Delta393Selector3A15_checked b c hc h⟩

end Freely290
