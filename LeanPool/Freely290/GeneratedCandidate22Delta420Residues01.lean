/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta420ResidueData
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 22 delta 420 residues 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 0 table.
-/
def candidate22Delta420Choose1At0 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 0, 1, 0, 1, 0, 1, 7, 1,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
          18, 1, 0, 1, 0, 1, 0, 1, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 8, 1, 0, 1, 0, 1, 0, 1, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 10, 1, 0, 1, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 0, 1, 0, 1, 0, 1, 11, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1,
          0, 1, 0, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 12, 1,
          0, 1, 0, 1, 0, 1, 19, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 1, 0, 1, 5, 1, 0, 1, 0, 1, 0, 1, 21, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_0_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 0 candidate22Delta420Choose1At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 1 table.
-/
def candidate22Delta420Choose1At1 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2,
          0, 3, 0, 2, 0, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0,
          2, 1, 3, 0, 2, 0, 9, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2, 0, 3, 0, 2, 0, 9, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 1, 3, 0, 2, 0, 9,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_1_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 1 candidate22Delta420Choose1At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 2 table.
-/
def candidate22Delta420Choose1At2 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 13, 1, 0, 1, 0, 1,
          0, 1, 18, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 1, 0, 1,
          0, 1, 0, 1, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 1, 0, 1, 21, 1, 0, 1, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 8, 1, 0, 1, 0, 1, 0, 1, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 1, 6, 1, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 0, 1, 0, 1, 0, 1, 20,
          1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
          5, 1, 0, 1, 0, 1, 0, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 19, 1, 0, 1, 0, 1, 0, 1, 12, 1, 0, 1, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_2_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 2 candidate22Delta420Choose1At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 3 table.
-/
def candidate22Delta420Choose1At3 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2,
          0, 3, 0, 2, 0, 4, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          2, 1, 3, 0, 2, 0, 4, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2, 0, 3, 0, 2, 0, 4, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 3, 0, 2, 0, 4,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_3_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 3 candidate22Delta420Choose1At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 4 table.
-/
def candidate22Delta420Choose1At4 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 12, 1, 0, 1, 0, 1, 0, 1, 15, 1,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1,
          10, 1, 0, 1, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 14, 1, 0, 1, 0, 1, 0, 1, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 1, 6, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1, 0, 1, 0, 1, 0, 1, 8, 1, 0, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5, 1, 0, 1, 0,
          1, 0, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 0,
          1, 0, 1, 0, 1, 11, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 1, 0, 1, 17, 1, 0, 1, 0, 1, 0, 1, 13, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_4_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 4 candidate22Delta420Choose1At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 5 table.
-/
def candidate22Delta420Choose1At5 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2,
          0, 3, 0, 2, 0, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0,
          2, 1, 3, 0, 2, 0, 9, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2, 0, 3, 0, 2, 0, 9, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 1, 3, 0, 2, 0, 9,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_5_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 5 candidate22Delta420Choose1At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 6 table.
-/
def candidate22Delta420Choose1At6 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 17, 1, 0, 1, 0, 1,
          0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1, 0, 1,
          0, 1, 0, 1, 12, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 11, 1, 0, 1, 0, 1, 0, 1, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5, 1, 0, 1, 0, 1, 0, 1, 10,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1, 0, 1, 0, 1, 0, 1,
          8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
          1, 13, 1, 0, 1, 0, 1, 0, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 7, 1, 0, 1, 0, 1, 0, 1, 15, 1, 0, 1, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_6_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 6 candidate22Delta420Choose1At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 7 table.
-/
def candidate22Delta420Choose1At7 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2,
          0, 3, 0, 2, 0, 4, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          2, 1, 3, 0, 2, 0, 4, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2, 0, 3, 0, 2, 0, 4, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 3, 0, 2, 0, 4,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_7_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 7 candidate22Delta420Choose1At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 8 table.
-/
def candidate22Delta420Choose1At8 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 0, 1, 0, 1, 0, 1, 11, 1,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6,
          1, 0, 1, 0, 1, 0, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          12, 1, 0, 1, 0, 1, 0, 1, 19, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5, 1, 0, 1, 0, 1, 0, 1, 21, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 0, 1, 0, 1, 0, 1, 7, 1, 0, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 18, 1, 0, 1,
          0, 1, 0, 1, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1,
          0, 1, 0, 1, 0, 1, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 1, 0, 1, 10, 1, 0, 1, 0, 1, 0, 1, 5, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_8_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 8 candidate22Delta420Choose1At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 9 table.
-/
def candidate22Delta420Choose1At9 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2,
          0, 3, 0, 2, 0, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0,
          2, 1, 3, 0, 2, 0, 9, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2, 0, 3, 0, 2, 0, 9, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 1, 3, 0, 2, 0, 9,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_9_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 9 candidate22Delta420Choose1At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 10 table.
-/
def candidate22Delta420Choose1At10 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1,
          0, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 0, 1, 0,
          1, 0, 1, 20, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 1, 0, 1, 5, 1, 0, 1, 0, 1, 0, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 19, 1, 0, 1, 0, 1, 0, 1, 12, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 13, 1, 0, 1, 0, 1, 0, 1, 18,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 1, 0, 1, 0, 1, 0,
          1, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
          0, 1, 21, 1, 0, 1, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 8, 1, 0, 1, 0, 1, 0, 1, 8, 1, 0, 1, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_10_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 10 candidate22Delta420Choose1At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 11 table.
-/
def candidate22Delta420Choose1At11 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2,
          0, 3, 0, 2, 0, 4, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          2, 1, 3, 0, 2, 0, 4, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2, 0, 3, 0, 2, 0, 4, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 3, 0, 2, 0, 4,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_11_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 11 candidate22Delta420Choose1At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 12 table.
-/
def candidate22Delta420Choose1At12 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1, 0, 1, 0, 1, 0, 1, 8, 1,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5,
          1, 0, 1, 0, 1, 0, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 7, 1, 0, 1, 0, 1, 0, 1, 11, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 17, 1, 0, 1, 0, 1, 0, 1, 13, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 12, 1, 0, 1, 0, 1, 0, 1, 15, 1, 0, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 10, 1, 0,
          1, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14,
          1, 0, 1, 0, 1, 0, 1, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 0, 1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 1, 6, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_12_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 12 candidate22Delta420Choose1At12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 13 table.
-/
def candidate22Delta420Choose1At13 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2,
          0, 3, 0, 2, 0, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0,
          2, 1, 3, 0, 2, 0, 9, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 0, 3, 0, 2, 1, 9, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 9, 1, 2, 0, 3, 0, 2, 0, 9, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 2, 1, 3, 0, 2, 0, 9,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          9, 0, 2, 0, 3, 1, 2, 0, 9, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_13_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 13 candidate22Delta420Choose1At13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 14 table.
-/
def candidate22Delta420Choose1At14 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5, 1, 0, 1, 0, 1,
          0, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 1, 0, 1,
          0, 1, 0, 1, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 1, 0, 1, 13, 1, 0, 1, 0, 1, 0, 1, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 1, 7, 1, 0, 1, 0, 1, 0, 1, 15, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 17, 1, 0, 1, 0, 1, 0, 1, 5,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1, 0, 1, 0, 1, 0,
          1, 12, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
          1, 0, 1, 6, 1, 0, 1, 0, 1, 0, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1, 11, 1, 0, 1, 0, 1, 0, 1, 7, 1, 0, 1, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_14_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 14 candidate22Delta420Choose1At14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 1 15 table.
-/
def candidate22Delta420Choose1At15 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0,
          3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2,
          0, 3, 0, 2, 0, 4, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
          2, 1, 3, 0, 2, 0, 4, 0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 3, 1, 2, 0, 4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 3, 0, 2, 1, 4, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 0, 4, 1, 2, 0, 3, 0, 2, 0, 4, 1,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 3, 0, 2, 0, 4,
          0, 2, 1, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 0,
          4, 0, 2, 0, 3, 1, 2, 0, 4, 0, 2, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue1_15_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 1) 1 15 candidate22Delta420Choose1At15 =
      true :=
  by decide +kernel

theorem candidate22Delta420Residues1_cover (a b c : Fin 16)
    (hgood :
      candidate22Delta420Good 1
          (matrixValue oneOneTwoCrossMatrix ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            15 * (1 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 22,
      residueDivisibilityCheck (candidate22Delta420Change i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (1 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta420Choose1At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_8_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At9 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_9_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At10 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_10_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At11 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_11_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At12 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_12_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At13 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_13_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At14 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_14_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose1At15 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue1_15_checked b c
          hgood⟩

end Freely290
