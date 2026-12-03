/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch07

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

/-- The three squares upgrade isometry 413 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry413 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 9)
  representative := 19
  change := threeSquaresUpgradeIsometry413Change
  checked := threeSquaresUpgradeIsometry413_checked

/-- The integral matrix for the three squares upgrade isometry 414 change computation. -/
def threeSquaresUpgradeIsometry414Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry414_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 6, 10)) threeSquaresUpgradeIsometry414Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 414 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry414 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 6, 10)
  representative := 20
  change := threeSquaresUpgradeIsometry414Change
  checked := threeSquaresUpgradeIsometry414_checked

/-- The integral matrix for the three squares upgrade isometry 415 change computation. -/
def threeSquaresUpgradeIsometry415Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry415_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 7, 1)) threeSquaresUpgradeIsometry415Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 415 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry415 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry415Change
  checked := threeSquaresUpgradeIsometry415_checked

/-- The integral matrix for the three squares upgrade isometry 416 change computation. -/
def threeSquaresUpgradeIsometry416Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry416_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 7, 2)) threeSquaresUpgradeIsometry416Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 416 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry416 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry416Change
  checked := threeSquaresUpgradeIsometry416_checked

/-- The integral matrix for the three squares upgrade isometry 417 change computation. -/
def threeSquaresUpgradeIsometry417Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry417_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (6, 7, 3)) threeSquaresUpgradeIsometry417Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 417 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry417 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry417Change
  checked := threeSquaresUpgradeIsometry417_checked

/-- The integral matrix for the three squares upgrade isometry 418 change computation. -/
def threeSquaresUpgradeIsometry418Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry418_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 7, 4)) threeSquaresUpgradeIsometry418Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 418 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry418 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry418Change
  checked := threeSquaresUpgradeIsometry418_checked

/-- The integral matrix for the three squares upgrade isometry 419 change computation. -/
def threeSquaresUpgradeIsometry419Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry419_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (6, 7, 5)) threeSquaresUpgradeIsometry419Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 419 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry419 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry419Change
  checked := threeSquaresUpgradeIsometry419_checked

/-- The integral matrix for the three squares upgrade isometry 420 change computation. -/
def threeSquaresUpgradeIsometry420Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry420_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (6, 7, 6)) threeSquaresUpgradeIsometry420Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 420 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry420 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry420Change
  checked := threeSquaresUpgradeIsometry420_checked

/-- The integral matrix for the three squares upgrade isometry 421 change computation. -/
def threeSquaresUpgradeIsometry421Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry421_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (6, 7, 7)) threeSquaresUpgradeIsometry421Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 421 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry421 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry421Change
  checked := threeSquaresUpgradeIsometry421_checked

/-- The integral matrix for the three squares upgrade isometry 422 change computation. -/
def threeSquaresUpgradeIsometry422Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry422_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 7, 8)) threeSquaresUpgradeIsometry422Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 422 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry422 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry422Change
  checked := threeSquaresUpgradeIsometry422_checked

/-- The integral matrix for the three squares upgrade isometry 423 change computation. -/
def threeSquaresUpgradeIsometry423Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry423_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 7, 9)) threeSquaresUpgradeIsometry423Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 423 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry423 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 7, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry423Change
  checked := threeSquaresUpgradeIsometry423_checked

/-- The integral matrix for the three squares upgrade isometry 424 change computation. -/
def threeSquaresUpgradeIsometry424Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry424_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 8, 1)) threeSquaresUpgradeIsometry424Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 424 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry424 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry424Change
  checked := threeSquaresUpgradeIsometry424_checked

/-- The integral matrix for the three squares upgrade isometry 425 change computation. -/
def threeSquaresUpgradeIsometry425Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry425_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (6, 8, 2)) threeSquaresUpgradeIsometry425Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 425 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry425 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry425Change
  checked := threeSquaresUpgradeIsometry425_checked

/-- The integral matrix for the three squares upgrade isometry 426 change computation. -/
def threeSquaresUpgradeIsometry426Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry426_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 8, 3)) threeSquaresUpgradeIsometry426Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 426 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry426 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry426Change
  checked := threeSquaresUpgradeIsometry426_checked

/-- The integral matrix for the three squares upgrade isometry 427 change computation. -/
def threeSquaresUpgradeIsometry427Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry427_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 8, 4)) threeSquaresUpgradeIsometry427Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 427 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry427 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry427Change
  checked := threeSquaresUpgradeIsometry427_checked

/-- The integral matrix for the three squares upgrade isometry 428 change computation. -/
def threeSquaresUpgradeIsometry428Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry428_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (6, 8, 5)) threeSquaresUpgradeIsometry428Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 428 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry428 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry428Change
  checked := threeSquaresUpgradeIsometry428_checked

/-- The integral matrix for the three squares upgrade isometry 429 change computation. -/
def threeSquaresUpgradeIsometry429Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry429_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (6, 8, 6)) threeSquaresUpgradeIsometry429Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 429 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry429 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry429Change
  checked := threeSquaresUpgradeIsometry429_checked

/-- The integral matrix for the three squares upgrade isometry 430 change computation. -/
def threeSquaresUpgradeIsometry430Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry430_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (6, 8, 7)) threeSquaresUpgradeIsometry430Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 430 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry430 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry430Change
  checked := threeSquaresUpgradeIsometry430_checked

/-- The integral matrix for the three squares upgrade isometry 431 change computation. -/
def threeSquaresUpgradeIsometry431Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry431_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (6, 8, 8)) threeSquaresUpgradeIsometry431Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 431 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry431 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry431Change
  checked := threeSquaresUpgradeIsometry431_checked

/-- The integral matrix for the three squares upgrade isometry 432 change computation. -/
def threeSquaresUpgradeIsometry432Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry432_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 8, 9)) threeSquaresUpgradeIsometry432Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 432 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry432 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 8, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry432Change
  checked := threeSquaresUpgradeIsometry432_checked

/-- The integral matrix for the three squares upgrade isometry 433 change computation. -/
def threeSquaresUpgradeIsometry433Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry433_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 9, 2)) threeSquaresUpgradeIsometry433Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 433 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry433 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry433Change
  checked := threeSquaresUpgradeIsometry433_checked

/-- The integral matrix for the three squares upgrade isometry 434 change computation. -/
def threeSquaresUpgradeIsometry434Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry434_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 9, 3)) threeSquaresUpgradeIsometry434Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 434 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry434 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry434Change
  checked := threeSquaresUpgradeIsometry434_checked

/-- The integral matrix for the three squares upgrade isometry 435 change computation. -/
def threeSquaresUpgradeIsometry435Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry435_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 9, 4)) threeSquaresUpgradeIsometry435Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 435 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry435 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry435Change
  checked := threeSquaresUpgradeIsometry435_checked

/-- The integral matrix for the three squares upgrade isometry 436 change computation. -/
def threeSquaresUpgradeIsometry436Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry436_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (6, 9, 5)) threeSquaresUpgradeIsometry436Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 436 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry436 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry436Change
  checked := threeSquaresUpgradeIsometry436_checked

/-- The integral matrix for the three squares upgrade isometry 437 change computation. -/
def threeSquaresUpgradeIsometry437Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry437_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (6, 9, 6)) threeSquaresUpgradeIsometry437Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 437 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry437 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry437Change
  checked := threeSquaresUpgradeIsometry437_checked

/-- The integral matrix for the three squares upgrade isometry 438 change computation. -/
def threeSquaresUpgradeIsometry438Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry438_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (6, 9, 7)) threeSquaresUpgradeIsometry438Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 438 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry438 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry438Change
  checked := threeSquaresUpgradeIsometry438_checked

/-- The integral matrix for the three squares upgrade isometry 439 change computation. -/
def threeSquaresUpgradeIsometry439Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry439_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (6, 9, 8)) threeSquaresUpgradeIsometry439Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 439 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry439 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 9, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry439Change
  checked := threeSquaresUpgradeIsometry439_checked

/-- The integral matrix for the three squares upgrade isometry 440 change computation. -/
def threeSquaresUpgradeIsometry440Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry440_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 10, 4)) threeSquaresUpgradeIsometry440Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 440 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry440 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 10, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry440Change
  checked := threeSquaresUpgradeIsometry440_checked

/-- The integral matrix for the three squares upgrade isometry 441 change computation. -/
def threeSquaresUpgradeIsometry441Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry441_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (6, 10, 5)) threeSquaresUpgradeIsometry441Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 441 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry441 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 10, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry441Change
  checked := threeSquaresUpgradeIsometry441_checked

/-- The integral matrix for the three squares upgrade isometry 442 change computation. -/
def threeSquaresUpgradeIsometry442Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry442_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (6, 10, 6)) threeSquaresUpgradeIsometry442Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 442 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry442 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (6, 10, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry442Change
  checked := threeSquaresUpgradeIsometry442_checked

/-- The integral matrix for the three squares upgrade isometry 443 change computation. -/
def threeSquaresUpgradeIsometry443Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry443_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 1, 3)) threeSquaresUpgradeIsometry443Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 443 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry443 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 1, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry443Change
  checked := threeSquaresUpgradeIsometry443_checked

/-- The integral matrix for the three squares upgrade isometry 444 change computation. -/
def threeSquaresUpgradeIsometry444Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry444_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 1, 4)) threeSquaresUpgradeIsometry444Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 444 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry444 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 1, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry444Change
  checked := threeSquaresUpgradeIsometry444_checked

/-- The integral matrix for the three squares upgrade isometry 445 change computation. -/
def threeSquaresUpgradeIsometry445Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry445_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (7, 1, 5)) threeSquaresUpgradeIsometry445Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 445 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry445 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 1, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry445Change
  checked := threeSquaresUpgradeIsometry445_checked

/-- The integral matrix for the three squares upgrade isometry 446 change computation. -/
def threeSquaresUpgradeIsometry446Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry446_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 1, 6)) threeSquaresUpgradeIsometry446Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 446 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry446 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 1, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry446Change
  checked := threeSquaresUpgradeIsometry446_checked

/-- The integral matrix for the three squares upgrade isometry 447 change computation. -/
def threeSquaresUpgradeIsometry447Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry447_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 1, 7)) threeSquaresUpgradeIsometry447Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 447 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry447 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 1, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry447Change
  checked := threeSquaresUpgradeIsometry447_checked

/-- The integral matrix for the three squares upgrade isometry 448 change computation. -/
def threeSquaresUpgradeIsometry448Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry448_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (7, 2, 2)) threeSquaresUpgradeIsometry448Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 448 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry448 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry448Change
  checked := threeSquaresUpgradeIsometry448_checked

/-- The integral matrix for the three squares upgrade isometry 449 change computation. -/
def threeSquaresUpgradeIsometry449Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry449_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 2, 3)) threeSquaresUpgradeIsometry449Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 449 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry449 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry449Change
  checked := threeSquaresUpgradeIsometry449_checked

/-- The integral matrix for the three squares upgrade isometry 450 change computation. -/
def threeSquaresUpgradeIsometry450Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry450_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 2, 4)) threeSquaresUpgradeIsometry450Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 450 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry450 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry450Change
  checked := threeSquaresUpgradeIsometry450_checked

/-- The integral matrix for the three squares upgrade isometry 451 change computation. -/
def threeSquaresUpgradeIsometry451Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry451_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (7, 2, 5)) threeSquaresUpgradeIsometry451Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 451 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry451 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry451Change
  checked := threeSquaresUpgradeIsometry451_checked

/-- The integral matrix for the three squares upgrade isometry 452 change computation. -/
def threeSquaresUpgradeIsometry452Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry452_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 2, 6)) threeSquaresUpgradeIsometry452Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 452 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry452 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry452Change
  checked := threeSquaresUpgradeIsometry452_checked

/-- The integral matrix for the three squares upgrade isometry 453 change computation. -/
def threeSquaresUpgradeIsometry453Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry453_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 2, 7)) threeSquaresUpgradeIsometry453Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 453 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry453 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry453Change
  checked := threeSquaresUpgradeIsometry453_checked

/-- The integral matrix for the three squares upgrade isometry 454 change computation. -/
def threeSquaresUpgradeIsometry454Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry454_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (7, 2, 8)) threeSquaresUpgradeIsometry454Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 454 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry454 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 2, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry454Change
  checked := threeSquaresUpgradeIsometry454_checked

/-- The integral matrix for the three squares upgrade isometry 455 change computation. -/
def threeSquaresUpgradeIsometry455Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry455_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 3, 1)) threeSquaresUpgradeIsometry455Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 455 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry455 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 1)
  representative := 28
  change := threeSquaresUpgradeIsometry455Change
  checked := threeSquaresUpgradeIsometry455_checked

/-- The integral matrix for the three squares upgrade isometry 456 change computation. -/
def threeSquaresUpgradeIsometry456Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry456_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 3, 2)) threeSquaresUpgradeIsometry456Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 456 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry456 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 2)
  representative := 27
  change := threeSquaresUpgradeIsometry456Change
  checked := threeSquaresUpgradeIsometry456_checked

/-- The integral matrix for the three squares upgrade isometry 457 change computation. -/
def threeSquaresUpgradeIsometry457Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry457_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (7, 3, 3)) threeSquaresUpgradeIsometry457Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 457 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry457 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 3)
  representative := 26
  change := threeSquaresUpgradeIsometry457Change
  checked := threeSquaresUpgradeIsometry457_checked

/-- The integral matrix for the three squares upgrade isometry 458 change computation. -/
def threeSquaresUpgradeIsometry458Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry458_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 3, 4)) threeSquaresUpgradeIsometry458Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 458 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry458 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 4)
  representative := 21
  change := threeSquaresUpgradeIsometry458Change
  checked := threeSquaresUpgradeIsometry458_checked

/-- The integral matrix for the three squares upgrade isometry 459 change computation. -/
def threeSquaresUpgradeIsometry459Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry459_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (7, 3, 5)) threeSquaresUpgradeIsometry459Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 459 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry459 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 5)
  representative := 11
  change := threeSquaresUpgradeIsometry459Change
  checked := threeSquaresUpgradeIsometry459_checked

/-- The integral matrix for the three squares upgrade isometry 460 change computation. -/
def threeSquaresUpgradeIsometry460Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry460_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 3, 6)) threeSquaresUpgradeIsometry460Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 460 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry460 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 6)
  representative := 21
  change := threeSquaresUpgradeIsometry460Change
  checked := threeSquaresUpgradeIsometry460_checked

/-- The integral matrix for the three squares upgrade isometry 461 change computation. -/
def threeSquaresUpgradeIsometry461Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry461_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (7, 3, 7)) threeSquaresUpgradeIsometry461Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 461 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry461 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 7)
  representative := 26
  change := threeSquaresUpgradeIsometry461Change
  checked := threeSquaresUpgradeIsometry461_checked

/-- The integral matrix for the three squares upgrade isometry 462 change computation. -/
def threeSquaresUpgradeIsometry462Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry462_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 3, 8)) threeSquaresUpgradeIsometry462Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 462 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry462 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 8)
  representative := 27
  change := threeSquaresUpgradeIsometry462Change
  checked := threeSquaresUpgradeIsometry462_checked

/-- The integral matrix for the three squares upgrade isometry 463 change computation. -/
def threeSquaresUpgradeIsometry463Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry463_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 3, 9)) threeSquaresUpgradeIsometry463Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 463 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry463 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 3, 9)
  representative := 28
  change := threeSquaresUpgradeIsometry463Change
  checked := threeSquaresUpgradeIsometry463_checked

/-- The integral matrix for the three squares upgrade isometry 464 change computation. -/
def threeSquaresUpgradeIsometry464Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry464_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 4, 1)) threeSquaresUpgradeIsometry464Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 464 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry464 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry464Change
  checked := threeSquaresUpgradeIsometry464_checked

/-- The integral matrix for the three squares upgrade isometry 465 change computation. -/
def threeSquaresUpgradeIsometry465Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry465_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 4, 2)) threeSquaresUpgradeIsometry465Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 465 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry465 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry465Change
  checked := threeSquaresUpgradeIsometry465_checked

/-- The integral matrix for the three squares upgrade isometry 466 change computation. -/
def threeSquaresUpgradeIsometry466Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry466_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 4, 3)) threeSquaresUpgradeIsometry466Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 466 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry466 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry466Change
  checked := threeSquaresUpgradeIsometry466_checked

/-- The integral matrix for the three squares upgrade isometry 467 change computation. -/
def threeSquaresUpgradeIsometry467Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry467_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (7, 4, 4)) threeSquaresUpgradeIsometry467Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 467 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry467 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry467Change
  checked := threeSquaresUpgradeIsometry467_checked

/-- The integral matrix for the three squares upgrade isometry 468 change computation. -/
def threeSquaresUpgradeIsometry468Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry468_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (7, 4, 5)) threeSquaresUpgradeIsometry468Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 468 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry468 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry468Change
  checked := threeSquaresUpgradeIsometry468_checked

/-- The integral matrix for the three squares upgrade isometry 469 change computation. -/
def threeSquaresUpgradeIsometry469Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry469_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (7, 4, 6)) threeSquaresUpgradeIsometry469Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 469 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry469 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry469Change
  checked := threeSquaresUpgradeIsometry469_checked

/-- The integral matrix for the three squares upgrade isometry 470 change computation. -/
def threeSquaresUpgradeIsometry470Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry470_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 4, 7)) threeSquaresUpgradeIsometry470Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 470 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry470 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry470Change
  checked := threeSquaresUpgradeIsometry470_checked

/-- The integral matrix for the three squares upgrade isometry 471 change computation. -/
def threeSquaresUpgradeIsometry471Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry471_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 4, 8)) threeSquaresUpgradeIsometry471Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 471 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry471 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry471Change
  checked := threeSquaresUpgradeIsometry471_checked

/-- The integral matrix for the three squares upgrade isometry 472 change computation. -/
def threeSquaresUpgradeIsometry472Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry472_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 4, 9)) threeSquaresUpgradeIsometry472Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 472 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry472 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 4, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry472Change
  checked := threeSquaresUpgradeIsometry472_checked

/-- The integral matrix for the three squares upgrade isometry 473 change computation. -/
def threeSquaresUpgradeIsometry473Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry473_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (7, 5, 1)) threeSquaresUpgradeIsometry473Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 473 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry473 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 1)
  representative := 13
  change := threeSquaresUpgradeIsometry473Change
  checked := threeSquaresUpgradeIsometry473_checked

/-- The integral matrix for the three squares upgrade isometry 474 change computation. -/
def threeSquaresUpgradeIsometry474Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry474_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (7, 5, 2)) threeSquaresUpgradeIsometry474Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 474 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry474 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 2)
  representative := 12
  change := threeSquaresUpgradeIsometry474Change
  checked := threeSquaresUpgradeIsometry474_checked

/-- The integral matrix for the three squares upgrade isometry 475 change computation. -/
def threeSquaresUpgradeIsometry475Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry475_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (7, 5, 3)) threeSquaresUpgradeIsometry475Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 475 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry475 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 3)
  representative := 11
  change := threeSquaresUpgradeIsometry475Change
  checked := threeSquaresUpgradeIsometry475_checked

/-- The integral matrix for the three squares upgrade isometry 476 change computation. -/
def threeSquaresUpgradeIsometry476Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry476_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (7, 5, 4)) threeSquaresUpgradeIsometry476Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 476 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry476 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 4)
  representative := 7
  change := threeSquaresUpgradeIsometry476Change
  checked := threeSquaresUpgradeIsometry476_checked

/-- The integral matrix for the three squares upgrade isometry 477 change computation. -/
def threeSquaresUpgradeIsometry477Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry477_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (7, 5, 5)) threeSquaresUpgradeIsometry477Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 477 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry477 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 5)
  representative := 2
  change := threeSquaresUpgradeIsometry477Change
  checked := threeSquaresUpgradeIsometry477_checked

/-- The integral matrix for the three squares upgrade isometry 478 change computation. -/
def threeSquaresUpgradeIsometry478Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry478_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (7, 5, 6)) threeSquaresUpgradeIsometry478Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 478 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry478 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 6)
  representative := 7
  change := threeSquaresUpgradeIsometry478Change
  checked := threeSquaresUpgradeIsometry478_checked

/-- The integral matrix for the three squares upgrade isometry 479 change computation. -/
def threeSquaresUpgradeIsometry479Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry479_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (7, 5, 7)) threeSquaresUpgradeIsometry479Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 479 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry479 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 7)
  representative := 11
  change := threeSquaresUpgradeIsometry479Change
  checked := threeSquaresUpgradeIsometry479_checked

/-- The integral matrix for the three squares upgrade isometry 480 change computation. -/
def threeSquaresUpgradeIsometry480Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry480_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (7, 5, 8)) threeSquaresUpgradeIsometry480Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 480 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry480 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 8)
  representative := 12
  change := threeSquaresUpgradeIsometry480Change
  checked := threeSquaresUpgradeIsometry480_checked

/-- The integral matrix for the three squares upgrade isometry 481 change computation. -/
def threeSquaresUpgradeIsometry481Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

end Freely290
