/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch06

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.ThreeSquaresTail

/-! # Universal positive truant-seven extensions of the three-square seed

There are 619 positive raw codes in the stated finite coefficient box.
Signed permutations cover them by 31 representatives. Each representative
has a checked `diag(1,1,1,m)` subform and checked finite initial witnesses;
the three-square tail theorem then proves its full universality.
-/


@[expose] public section

namespace Freely290

theorem threeSquaresUpgradeIsometry346_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 9, 4)) threeSquaresUpgradeIsometry346Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 346 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry346 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 4)
  representative := 9
  change := threeSquaresUpgradeIsometry346Change
  checked := threeSquaresUpgradeIsometry346_checked

/-- The integral matrix for the three squares upgrade isometry 347 change computation. -/
def threeSquaresUpgradeIsometry347Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry347_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (5, 9, 5)) threeSquaresUpgradeIsometry347Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 347 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry347 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 5)
  representative := 4
  change := threeSquaresUpgradeIsometry347Change
  checked := threeSquaresUpgradeIsometry347_checked

/-- The integral matrix for the three squares upgrade isometry 348 change computation. -/
def threeSquaresUpgradeIsometry348Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry348_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 9, 6)) threeSquaresUpgradeIsometry348Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 348 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry348 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 6)
  representative := 9
  change := threeSquaresUpgradeIsometry348Change
  checked := threeSquaresUpgradeIsometry348_checked

/-- The integral matrix for the three squares upgrade isometry 349 change computation. -/
def threeSquaresUpgradeIsometry349Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry349_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 9, 7)) threeSquaresUpgradeIsometry349Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 349 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry349 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 7)
  representative := 13
  change := threeSquaresUpgradeIsometry349Change
  checked := threeSquaresUpgradeIsometry349_checked

/-- The integral matrix for the three squares upgrade isometry 350 change computation. -/
def threeSquaresUpgradeIsometry350Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry350_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 9, 8)) threeSquaresUpgradeIsometry350Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 350 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry350 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 8)
  representative := 15
  change := threeSquaresUpgradeIsometry350Change
  checked := threeSquaresUpgradeIsometry350_checked

/-- The integral matrix for the three squares upgrade isometry 351 change computation. -/
def threeSquaresUpgradeIsometry351Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry351_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 10, 4)) threeSquaresUpgradeIsometry351Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 351 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry351 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 10, 4)
  representative := 10
  change := threeSquaresUpgradeIsometry351Change
  checked := threeSquaresUpgradeIsometry351_checked

/-- The integral matrix for the three squares upgrade isometry 352 change computation. -/
def threeSquaresUpgradeIsometry352Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry352_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (5, 10, 5)) threeSquaresUpgradeIsometry352Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 352 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry352 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 10, 5)
  representative := 5
  change := threeSquaresUpgradeIsometry352Change
  checked := threeSquaresUpgradeIsometry352_checked

/-- The integral matrix for the three squares upgrade isometry 353 change computation. -/
def threeSquaresUpgradeIsometry353Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry353_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 10, 6)) threeSquaresUpgradeIsometry353Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 353 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry353 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 10, 6)
  representative := 10
  change := threeSquaresUpgradeIsometry353Change
  checked := threeSquaresUpgradeIsometry353_checked

/-- The integral matrix for the three squares upgrade isometry 354 change computation. -/
def threeSquaresUpgradeIsometry354Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry354_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 0, 4)) threeSquaresUpgradeIsometry354Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 354 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry354 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 0, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry354Change
  checked := threeSquaresUpgradeIsometry354_checked

/-- The integral matrix for the three squares upgrade isometry 355 change computation. -/
def threeSquaresUpgradeIsometry355Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry355_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (6, 0, 5)) threeSquaresUpgradeIsometry355Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 355 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry355 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 0, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry355Change
  checked := threeSquaresUpgradeIsometry355_checked

/-- The integral matrix for the three squares upgrade isometry 356 change computation. -/
def threeSquaresUpgradeIsometry356Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry356_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 0, 6)) threeSquaresUpgradeIsometry356Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 356 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry356 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 0, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry356Change
  checked := threeSquaresUpgradeIsometry356_checked

/-- The integral matrix for the three squares upgrade isometry 357 change computation. -/
def threeSquaresUpgradeIsometry357Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry357_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 1, 2)) threeSquaresUpgradeIsometry357Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 357 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry357 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry357Change
  checked := threeSquaresUpgradeIsometry357_checked

/-- The integral matrix for the three squares upgrade isometry 358 change computation. -/
def threeSquaresUpgradeIsometry358Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry358_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 1, 3)) threeSquaresUpgradeIsometry358Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 358 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry358 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry358Change
  checked := threeSquaresUpgradeIsometry358_checked

/-- The integral matrix for the three squares upgrade isometry 359 change computation. -/
def threeSquaresUpgradeIsometry359Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry359_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 1, 4)) threeSquaresUpgradeIsometry359Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 359 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry359 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry359Change
  checked := threeSquaresUpgradeIsometry359_checked

/-- The integral matrix for the three squares upgrade isometry 360 change computation. -/
def threeSquaresUpgradeIsometry360Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry360_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (6, 1, 5)) threeSquaresUpgradeIsometry360Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 360 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry360 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry360Change
  checked := threeSquaresUpgradeIsometry360_checked

/-- The integral matrix for the three squares upgrade isometry 361 change computation. -/
def threeSquaresUpgradeIsometry361Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry361_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 1, 6)) threeSquaresUpgradeIsometry361Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 361 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry361 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry361Change
  checked := threeSquaresUpgradeIsometry361_checked

/-- The integral matrix for the three squares upgrade isometry 362 change computation. -/
def threeSquaresUpgradeIsometry362Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry362_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 1, 7)) threeSquaresUpgradeIsometry362Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 362 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry362 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry362Change
  checked := threeSquaresUpgradeIsometry362_checked

/-- The integral matrix for the three squares upgrade isometry 363 change computation. -/
def threeSquaresUpgradeIsometry363Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry363_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 1, 8)) threeSquaresUpgradeIsometry363Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 363 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry363 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 1, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry363Change
  checked := threeSquaresUpgradeIsometry363_checked

/-- The integral matrix for the three squares upgrade isometry 364 change computation. -/
def threeSquaresUpgradeIsometry364Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry364_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 2, 1)) threeSquaresUpgradeIsometry364Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 364 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry364 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry364Change
  checked := threeSquaresUpgradeIsometry364_checked

/-- The integral matrix for the three squares upgrade isometry 365 change computation. -/
def threeSquaresUpgradeIsometry365Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry365_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (6, 2, 2)) threeSquaresUpgradeIsometry365Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 365 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry365 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry365Change
  checked := threeSquaresUpgradeIsometry365_checked

/-- The integral matrix for the three squares upgrade isometry 366 change computation. -/
def threeSquaresUpgradeIsometry366Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry366_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 2, 3)) threeSquaresUpgradeIsometry366Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 366 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry366 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry366Change
  checked := threeSquaresUpgradeIsometry366_checked

/-- The integral matrix for the three squares upgrade isometry 367 change computation. -/
def threeSquaresUpgradeIsometry367Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry367_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 2, 4)) threeSquaresUpgradeIsometry367Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 367 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry367 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry367Change
  checked := threeSquaresUpgradeIsometry367_checked

/-- The integral matrix for the three squares upgrade isometry 368 change computation. -/
def threeSquaresUpgradeIsometry368Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry368_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (6, 2, 5)) threeSquaresUpgradeIsometry368Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 368 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry368 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry368Change
  checked := threeSquaresUpgradeIsometry368_checked

/-- The integral matrix for the three squares upgrade isometry 369 change computation. -/
def threeSquaresUpgradeIsometry369Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry369_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 2, 6)) threeSquaresUpgradeIsometry369Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 369 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry369 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry369Change
  checked := threeSquaresUpgradeIsometry369_checked

/-- The integral matrix for the three squares upgrade isometry 370 change computation. -/
def threeSquaresUpgradeIsometry370Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry370_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 2, 7)) threeSquaresUpgradeIsometry370Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 370 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry370 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry370Change
  checked := threeSquaresUpgradeIsometry370_checked

/-- The integral matrix for the three squares upgrade isometry 371 change computation. -/
def threeSquaresUpgradeIsometry371Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry371_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (6, 2, 8)) threeSquaresUpgradeIsometry371Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 371 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry371 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry371Change
  checked := threeSquaresUpgradeIsometry371_checked

/-- The integral matrix for the three squares upgrade isometry 372 change computation. -/
def threeSquaresUpgradeIsometry372Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry372_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 2, 9)) threeSquaresUpgradeIsometry372Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 372 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry372 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 2, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry372Change
  checked := threeSquaresUpgradeIsometry372_checked

/-- The integral matrix for the three squares upgrade isometry 373 change computation. -/
def threeSquaresUpgradeIsometry373Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry373_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 3, 1)) threeSquaresUpgradeIsometry373Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 373 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry373 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry373Change
  checked := threeSquaresUpgradeIsometry373_checked

/-- The integral matrix for the three squares upgrade isometry 374 change computation. -/
def threeSquaresUpgradeIsometry374Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry374_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 3, 2)) threeSquaresUpgradeIsometry374Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 374 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry374 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry374Change
  checked := threeSquaresUpgradeIsometry374_checked

/-- The integral matrix for the three squares upgrade isometry 375 change computation. -/
def threeSquaresUpgradeIsometry375Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry375_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (6, 3, 3)) threeSquaresUpgradeIsometry375Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 375 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry375 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry375Change
  checked := threeSquaresUpgradeIsometry375_checked

/-- The integral matrix for the three squares upgrade isometry 376 change computation. -/
def threeSquaresUpgradeIsometry376Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry376_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 3, 4)) threeSquaresUpgradeIsometry376Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 376 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry376 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry376Change
  checked := threeSquaresUpgradeIsometry376_checked

/-- The integral matrix for the three squares upgrade isometry 377 change computation. -/
def threeSquaresUpgradeIsometry377Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry377_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (6, 3, 5)) threeSquaresUpgradeIsometry377Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 377 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry377 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry377Change
  checked := threeSquaresUpgradeIsometry377_checked

/-- The integral matrix for the three squares upgrade isometry 378 change computation. -/
def threeSquaresUpgradeIsometry378Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry378_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 3, 6)) threeSquaresUpgradeIsometry378Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 378 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry378 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry378Change
  checked := threeSquaresUpgradeIsometry378_checked

/-- The integral matrix for the three squares upgrade isometry 379 change computation. -/
def threeSquaresUpgradeIsometry379Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry379_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (6, 3, 7)) threeSquaresUpgradeIsometry379Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 379 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry379 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry379Change
  checked := threeSquaresUpgradeIsometry379_checked

/-- The integral matrix for the three squares upgrade isometry 380 change computation. -/
def threeSquaresUpgradeIsometry380Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry380_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 3, 8)) threeSquaresUpgradeIsometry380Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 380 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry380 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry380Change
  checked := threeSquaresUpgradeIsometry380_checked

/-- The integral matrix for the three squares upgrade isometry 381 change computation. -/
def threeSquaresUpgradeIsometry381Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry381_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 3, 9)) threeSquaresUpgradeIsometry381Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 381 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry381 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 3, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry381Change
  checked := threeSquaresUpgradeIsometry381_checked

/-- The integral matrix for the three squares upgrade isometry 382 change computation. -/
def threeSquaresUpgradeIsometry382Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry382_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 4, 0)) threeSquaresUpgradeIsometry382Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 382 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry382 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 0)
  representative := 20
  change := threeSquaresUpgradeIsometry382Change
  checked := threeSquaresUpgradeIsometry382_checked

/-- The integral matrix for the three squares upgrade isometry 383 change computation. -/
def threeSquaresUpgradeIsometry383Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry383_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 4, 1)) threeSquaresUpgradeIsometry383Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 383 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry383 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 1)
  representative := 19
  change := threeSquaresUpgradeIsometry383Change
  checked := threeSquaresUpgradeIsometry383_checked

/-- The integral matrix for the three squares upgrade isometry 384 change computation. -/
def threeSquaresUpgradeIsometry384Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry384_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 4, 2)) threeSquaresUpgradeIsometry384Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 384 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry384 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 2)
  representative := 18
  change := threeSquaresUpgradeIsometry384Change
  checked := threeSquaresUpgradeIsometry384_checked

/-- The integral matrix for the three squares upgrade isometry 385 change computation. -/
def threeSquaresUpgradeIsometry385Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry385_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 4, 3)) threeSquaresUpgradeIsometry385Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 385 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry385 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 3)
  representative := 17
  change := threeSquaresUpgradeIsometry385Change
  checked := threeSquaresUpgradeIsometry385_checked

/-- The integral matrix for the three squares upgrade isometry 386 change computation. -/
def threeSquaresUpgradeIsometry386Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry386_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (6, 4, 4)) threeSquaresUpgradeIsometry386Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 386 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry386 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 4)
  representative := 16
  change := threeSquaresUpgradeIsometry386Change
  checked := threeSquaresUpgradeIsometry386_checked

/-- The integral matrix for the three squares upgrade isometry 387 change computation. -/
def threeSquaresUpgradeIsometry387Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry387_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (6, 4, 5)) threeSquaresUpgradeIsometry387Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 387 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry387 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 5)
  representative := 6
  change := threeSquaresUpgradeIsometry387Change
  checked := threeSquaresUpgradeIsometry387_checked

/-- The integral matrix for the three squares upgrade isometry 388 change computation. -/
def threeSquaresUpgradeIsometry388Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry388_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (6, 4, 6)) threeSquaresUpgradeIsometry388Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 388 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry388 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 6)
  representative := 16
  change := threeSquaresUpgradeIsometry388Change
  checked := threeSquaresUpgradeIsometry388_checked

/-- The integral matrix for the three squares upgrade isometry 389 change computation. -/
def threeSquaresUpgradeIsometry389Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry389_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 4, 7)) threeSquaresUpgradeIsometry389Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 389 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry389 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 7)
  representative := 17
  change := threeSquaresUpgradeIsometry389Change
  checked := threeSquaresUpgradeIsometry389_checked

/-- The integral matrix for the three squares upgrade isometry 390 change computation. -/
def threeSquaresUpgradeIsometry390Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry390_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 4, 8)) threeSquaresUpgradeIsometry390Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 390 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry390 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 8)
  representative := 18
  change := threeSquaresUpgradeIsometry390Change
  checked := threeSquaresUpgradeIsometry390_checked

/-- The integral matrix for the three squares upgrade isometry 391 change computation. -/
def threeSquaresUpgradeIsometry391Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry391_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 4, 9)) threeSquaresUpgradeIsometry391Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 391 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry391 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 9)
  representative := 19
  change := threeSquaresUpgradeIsometry391Change
  checked := threeSquaresUpgradeIsometry391_checked

/-- The integral matrix for the three squares upgrade isometry 392 change computation. -/
def threeSquaresUpgradeIsometry392Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry392_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 4, 10)) threeSquaresUpgradeIsometry392Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 392 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry392 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 4, 10)
  representative := 20
  change := threeSquaresUpgradeIsometry392Change
  checked := threeSquaresUpgradeIsometry392_checked

/-- The integral matrix for the three squares upgrade isometry 393 change computation. -/
def threeSquaresUpgradeIsometry393Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry393_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (6, 5, 0)) threeSquaresUpgradeIsometry393Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 393 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry393 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 0)
  representative := 10
  change := threeSquaresUpgradeIsometry393Change
  checked := threeSquaresUpgradeIsometry393_checked

/-- The integral matrix for the three squares upgrade isometry 394 change computation. -/
def threeSquaresUpgradeIsometry394Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry394_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (6, 5, 1)) threeSquaresUpgradeIsometry394Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 394 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry394 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 1)
  representative := 9
  change := threeSquaresUpgradeIsometry394Change
  checked := threeSquaresUpgradeIsometry394_checked

/-- The integral matrix for the three squares upgrade isometry 395 change computation. -/
def threeSquaresUpgradeIsometry395Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry395_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (6, 5, 2)) threeSquaresUpgradeIsometry395Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 395 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry395 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 2)
  representative := 8
  change := threeSquaresUpgradeIsometry395Change
  checked := threeSquaresUpgradeIsometry395_checked

/-- The integral matrix for the three squares upgrade isometry 396 change computation. -/
def threeSquaresUpgradeIsometry396Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry396_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (6, 5, 3)) threeSquaresUpgradeIsometry396Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 396 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry396 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 3)
  representative := 7
  change := threeSquaresUpgradeIsometry396Change
  checked := threeSquaresUpgradeIsometry396_checked

/-- The integral matrix for the three squares upgrade isometry 397 change computation. -/
def threeSquaresUpgradeIsometry397Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry397_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (6, 5, 4)) threeSquaresUpgradeIsometry397Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 397 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry397 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 4)
  representative := 6
  change := threeSquaresUpgradeIsometry397Change
  checked := threeSquaresUpgradeIsometry397_checked

/-- The integral matrix for the three squares upgrade isometry 398 change computation. -/
def threeSquaresUpgradeIsometry398Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry398_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (6, 5, 5)) threeSquaresUpgradeIsometry398Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 398 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry398 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 5)
  representative := 1
  change := threeSquaresUpgradeIsometry398Change
  checked := threeSquaresUpgradeIsometry398_checked

/-- The integral matrix for the three squares upgrade isometry 399 change computation. -/
def threeSquaresUpgradeIsometry399Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry399_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (6, 5, 6)) threeSquaresUpgradeIsometry399Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 399 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry399 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 6)
  representative := 6
  change := threeSquaresUpgradeIsometry399Change
  checked := threeSquaresUpgradeIsometry399_checked

/-- The integral matrix for the three squares upgrade isometry 400 change computation. -/
def threeSquaresUpgradeIsometry400Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry400_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (6, 5, 7)) threeSquaresUpgradeIsometry400Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 400 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry400 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 7)
  representative := 7
  change := threeSquaresUpgradeIsometry400Change
  checked := threeSquaresUpgradeIsometry400_checked

/-- The integral matrix for the three squares upgrade isometry 401 change computation. -/
def threeSquaresUpgradeIsometry401Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry401_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (6, 5, 8)) threeSquaresUpgradeIsometry401Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 401 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry401 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 8)
  representative := 8
  change := threeSquaresUpgradeIsometry401Change
  checked := threeSquaresUpgradeIsometry401_checked

/-- The integral matrix for the three squares upgrade isometry 402 change computation. -/
def threeSquaresUpgradeIsometry402Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry402_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (6, 5, 9)) threeSquaresUpgradeIsometry402Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 402 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry402 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 9)
  representative := 9
  change := threeSquaresUpgradeIsometry402Change
  checked := threeSquaresUpgradeIsometry402_checked

/-- The integral matrix for the three squares upgrade isometry 403 change computation. -/
def threeSquaresUpgradeIsometry403Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry403_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (6, 5, 10)) threeSquaresUpgradeIsometry403Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 403 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry403 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 5, 10)
  representative := 10
  change := threeSquaresUpgradeIsometry403Change
  checked := threeSquaresUpgradeIsometry403_checked

/-- The integral matrix for the three squares upgrade isometry 404 change computation. -/
def threeSquaresUpgradeIsometry404Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry404_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 6, 0)) threeSquaresUpgradeIsometry404Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 404 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry404 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 0)
  representative := 20
  change := threeSquaresUpgradeIsometry404Change
  checked := threeSquaresUpgradeIsometry404_checked

/-- The integral matrix for the three squares upgrade isometry 405 change computation. -/
def threeSquaresUpgradeIsometry405Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry405_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 6, 1)) threeSquaresUpgradeIsometry405Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 405 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry405 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 1)
  representative := 19
  change := threeSquaresUpgradeIsometry405Change
  checked := threeSquaresUpgradeIsometry405_checked

/-- The integral matrix for the three squares upgrade isometry 406 change computation. -/
def threeSquaresUpgradeIsometry406Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry406_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 6, 2)) threeSquaresUpgradeIsometry406Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 406 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry406 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 2)
  representative := 18
  change := threeSquaresUpgradeIsometry406Change
  checked := threeSquaresUpgradeIsometry406_checked

/-- The integral matrix for the three squares upgrade isometry 407 change computation. -/
def threeSquaresUpgradeIsometry407Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry407_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 6, 3)) threeSquaresUpgradeIsometry407Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 407 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry407 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 3)
  representative := 17
  change := threeSquaresUpgradeIsometry407Change
  checked := threeSquaresUpgradeIsometry407_checked

/-- The integral matrix for the three squares upgrade isometry 408 change computation. -/
def threeSquaresUpgradeIsometry408Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry408_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (6, 6, 4)) threeSquaresUpgradeIsometry408Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 408 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry408 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 4)
  representative := 16
  change := threeSquaresUpgradeIsometry408Change
  checked := threeSquaresUpgradeIsometry408_checked

/-- The integral matrix for the three squares upgrade isometry 409 change computation. -/
def threeSquaresUpgradeIsometry409Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry409_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (6, 6, 5)) threeSquaresUpgradeIsometry409Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 409 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry409 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 5)
  representative := 6
  change := threeSquaresUpgradeIsometry409Change
  checked := threeSquaresUpgradeIsometry409_checked

/-- The integral matrix for the three squares upgrade isometry 410 change computation. -/
def threeSquaresUpgradeIsometry410Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry410_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (6, 6, 6)) threeSquaresUpgradeIsometry410Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 410 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry410 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 6)
  representative := 16
  change := threeSquaresUpgradeIsometry410Change
  checked := threeSquaresUpgradeIsometry410_checked

/-- The integral matrix for the three squares upgrade isometry 411 change computation. -/
def threeSquaresUpgradeIsometry411Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry411_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 6, 7)) threeSquaresUpgradeIsometry411Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 411 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry411 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 7)
  representative := 17
  change := threeSquaresUpgradeIsometry411Change
  checked := threeSquaresUpgradeIsometry411_checked

/-- The integral matrix for the three squares upgrade isometry 412 change computation. -/
def threeSquaresUpgradeIsometry412Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry412_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 6, 8)) threeSquaresUpgradeIsometry412Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 412 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry412 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 8)
  representative := 18
  change := threeSquaresUpgradeIsometry412Change
  checked := threeSquaresUpgradeIsometry412_checked

/-- The integral matrix for the three squares upgrade isometry 413 change computation. -/
def threeSquaresUpgradeIsometry413Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry413_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 6, 9)) threeSquaresUpgradeIsometry413Change =
      true :=
  by decide +kernel

end Freely290
