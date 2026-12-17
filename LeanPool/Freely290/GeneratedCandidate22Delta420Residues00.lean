/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta420ResidueData
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 22 delta 420 residues 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 0 table.
-/
def candidate22Delta420Choose0At0 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 2, 0, 3, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 3,
          0, 2, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          3, 1, 2, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 1, 0, 0, 2, 1, 3, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 1,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 2,
          0, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 3, 0, 2, 1, 0, 0, 2, 1, 3, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_0_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 0 candidate22Delta420Choose0At0 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 1 table.
-/
def candidate22Delta420Choose0At1 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 12, 1, 0, 1, 7, 1, 0, 0,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 1, 5, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          12, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 6, 1, 0, 1, 6, 0, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8, 1, 0, 1, 8, 1, 0, 0, 0, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 1, 10, 1, 0, 1, 0, 0,
          0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1, 0, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 1, 0, 0, 0, 1, 5, 1, 0, 1, 13, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_1_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 1 candidate22Delta420Choose0At1 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 2 table.
-/
def candidate22Delta420Choose0At2 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 2, 0, 0, 0,
          2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0,
          0, 2, 1, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 4, 0, 2, 0, 0, 1, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0, 2, 1, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 4, 1, 2, 0, 0, 1, 2, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0, 2, 1, 0, 0, 2, 0, 4, 0, 2, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 1, 2,
          0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0,
          2, 0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_2_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 2 candidate22Delta420Choose0At2 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 3 table.
-/
def candidate22Delta420Choose0At3 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0,
          10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
          0, 1, 7, 0, 0, 1, 12, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 1, 6, 1, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 11, 1, 0, 1, 7, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 8, 0,
          0, 1, 8, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
          13, 1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 12, 1, 0, 1, 11, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_3_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 3 candidate22Delta420Choose0At3 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 4 table.
-/
def candidate22Delta420Choose0At4 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 2, 0, 3, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 3,
          0, 2, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          3, 1, 2, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 1, 0, 0, 2, 1, 3, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 1,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 2,
          0, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 3, 0, 2, 1, 0, 0, 2, 1, 3, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_4_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 4 candidate22Delta420Choose0At4 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 5 table.
-/
def candidate22Delta420Choose0At5 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0,
          7, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
          1, 6, 0, 0, 1, 6, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 1, 12, 1, 0, 0, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 13, 1, 0, 1, 10, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 11, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 5, 0, 0,
          1, 13, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 8,
          1, 0, 0, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          10, 1, 0, 1, 5, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_5_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 5 candidate22Delta420Choose0At5 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 6 table.
-/
def candidate22Delta420Choose0At6 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 2, 0, 0, 0,
          2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0,
          0, 2, 1, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 4, 0, 2, 0, 0, 1, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0, 2, 1, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 4, 1, 2, 0, 0, 1, 2, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0, 2, 1, 0, 0, 2, 0, 4, 0, 2, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 1, 2,
          0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0,
          2, 0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_6_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 6 candidate22Delta420Choose0At6 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 7 table.
-/
def candidate22Delta420Choose0At7 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 1, 0, 1, 6, 1, 0, 0,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 1, 11, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          10, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 7, 1, 0, 1, 12, 0, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 13, 1, 0, 1, 5, 1, 0, 0, 0, 1,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 1, 7, 1, 0, 1,
          0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1,
          0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 8, 1, 0, 1, 8, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_7_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 7 candidate22Delta420Choose0At7 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 8 table.
-/
def candidate22Delta420Choose0At8 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 2, 0, 3, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 3,
          0, 2, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          3, 1, 2, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 1, 0, 0, 2, 1, 3, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 1,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 2,
          0, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 3, 0, 2, 1, 0, 0, 2, 1, 3, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_8_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 8 candidate22Delta420Choose0At8 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 9 table.
-/
def candidate22Delta420Choose0At9 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 8, 1, 0, 1, 8, 1, 0, 0,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 1, 10, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          11, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 5, 1, 0, 1, 13, 0, 0, 1, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 12, 1, 0, 1, 7, 1, 0, 0, 0, 1,
          0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 1, 5, 1, 0, 1,
          0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1,
          0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 6, 1, 0, 1, 6, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_9_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 9 candidate22Delta420Choose0At9 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 10 table.
-/
def candidate22Delta420Choose0At10 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 2, 0, 0, 0,
          2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0,
          0, 2, 1, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 4, 0, 2, 0, 0, 1, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0, 2, 1, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 4, 1, 2, 0, 0, 1, 2, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0, 2, 1, 0, 0, 2, 0, 4, 0, 2, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 1, 2,
          0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0,
          2, 0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_10_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 10 candidate22Delta420Choose0At10 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 11 table.
-/
def candidate22Delta420Choose0At11 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0,
          5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0,
          1, 8, 0, 0, 1, 8, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
          0, 1, 13, 1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 12, 1, 0, 1, 11, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 10, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 7, 0, 0,
          1, 12, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 6,
          1, 0, 0, 6, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          11, 1, 0, 1, 7, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_11_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 11 candidate22Delta420Choose0At11 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 12 table.
-/
def candidate22Delta420Choose0At12 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 2, 0, 3, 0,
          2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 3,
          0, 2, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          3, 1, 2, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 1, 0, 0, 2, 1, 3, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 0, 3, 1, 2, 0, 0, 1, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 0, 2, 0, 0, 0, 2, 1,
          3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 0, 1, 2,
          0, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
          2, 0, 3, 0, 2, 1, 0, 0, 2, 1, 3, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_12_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 12 candidate22Delta420Choose0At12 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 13 table.
-/
def candidate22Delta420Choose0At13 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0,
          11, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
          0, 1, 5, 0, 0, 1, 13, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 1, 0, 1, 8, 1, 0, 0, 8, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 10, 1, 0, 1, 5, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 7, 1, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 6, 0,
          0, 1, 6, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
          12, 1, 0, 0, 7, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 13, 1, 0, 1, 10, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_13_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 13 candidate22Delta420Choose0At13 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 14 table.
-/
def candidate22Delta420Choose0At14 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 2, 0, 0, 0,
          2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 0,
          0, 2, 1, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
          0, 0, 2, 0, 4, 0, 2, 0, 0, 1, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0, 2, 1, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 4, 1, 2, 0, 0, 1, 2, 0, 4, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0, 2, 1, 0, 0, 2, 0, 4, 0, 2, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 4, 1, 2,
          0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 0,
          2, 0, 0, 0, 2, 0, 4, 0, 2, 1, 0, 0] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_14_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 14 candidate22Delta420Choose0At14 =
      true :=
  by decide +kernel

/-- The finite choice of a certified representation in the candidate 22 delta 420 choose 0 15 table.
-/
def candidate22Delta420Choose0At15 (b c : Fin 16) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 13, 1, 0, 1, 5, 1, 0, 0,
          0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 1, 7, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          13, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 8, 1, 0, 1, 8, 0, 0, 1, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 1, 0, 1, 6, 1, 0, 0, 0, 1, 0, 1,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 1, 11, 1, 0, 1, 0, 0,
          0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 1, 0, 1,
          0, 1, 0, 0, 0, 1, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 1, 0, 1, 0, 0, 0, 1, 7, 1, 0, 1, 12, 0, 0, 1] :
        Array (Fin 22)).getD
    (16 * b.val + c.val) 0

theorem candidate22Delta420Residue0_15_checked :
    rationalPeriodicResidueBlockCheck oneOneTwoCrossMatrix 16 15 candidate22Delta420Change
        (candidate22Delta420Good 0) 0 15 candidate22Delta420Choose0At15 =
      true :=
  by decide +kernel

theorem candidate22Delta420Residues0_cover (a b c : Fin 16)
    (hgood :
      candidate22Delta420Good 0
          (matrixValue oneOneTwoCrossMatrix ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ)] +
            15 * (0 : ℤ) ^ 2) =
        true) :
    ∃ i : Fin 22,
      residueDivisibilityCheck (candidate22Delta420Change i) 16
          ![(a.val : ℤ), (b.val : ℤ), (c.val : ℤ), (0 : ℤ) % 16] =
        true :=
  by
  fin_cases a
  · exact
      ⟨candidate22Delta420Choose0At0 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_0_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At1 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_1_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At2 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_2_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At3 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_3_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At4 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_4_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At5 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_5_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At6 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_6_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At7 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_7_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At8 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_8_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At9 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_9_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At10 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_10_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At11 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_11_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At12 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_12_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At13 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_13_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At14 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_14_checked b c
          hgood⟩
  · exact
      ⟨candidate22Delta420Choose0At15 b c,
        rationalPeriodicResidueBlockCheck_sound candidate22Delta420Residue0_15_checked b c
          hgood⟩

end Freely290
