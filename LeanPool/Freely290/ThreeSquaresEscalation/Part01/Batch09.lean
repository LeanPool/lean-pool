/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch08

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

theorem threeSquaresUpgradeIsometry481_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (7, 5, 9)) threeSquaresUpgradeIsometry481Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 481 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry481 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 5, 9)
  representative := 13
  change := threeSquaresUpgradeIsometry481Change
  checked := threeSquaresUpgradeIsometry481_checked

/-- The integral matrix for the three squares upgrade isometry 482 change computation. -/
def threeSquaresUpgradeIsometry482Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry482_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 6, 1)) threeSquaresUpgradeIsometry482Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 482 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry482 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry482Change
  checked := threeSquaresUpgradeIsometry482_checked

/-- The integral matrix for the three squares upgrade isometry 483 change computation. -/
def threeSquaresUpgradeIsometry483Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry483_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 6, 2)) threeSquaresUpgradeIsometry483Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 483 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry483 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry483Change
  checked := threeSquaresUpgradeIsometry483_checked

/-- The integral matrix for the three squares upgrade isometry 484 change computation. -/
def threeSquaresUpgradeIsometry484Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry484_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 6, 3)) threeSquaresUpgradeIsometry484Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 484 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry484 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry484Change
  checked := threeSquaresUpgradeIsometry484_checked

/-- The integral matrix for the three squares upgrade isometry 485 change computation. -/
def threeSquaresUpgradeIsometry485Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry485_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (7, 6, 4)) threeSquaresUpgradeIsometry485Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 485 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry485 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry485Change
  checked := threeSquaresUpgradeIsometry485_checked

/-- The integral matrix for the three squares upgrade isometry 486 change computation. -/
def threeSquaresUpgradeIsometry486Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry486_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (7, 6, 5)) threeSquaresUpgradeIsometry486Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 486 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry486 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry486Change
  checked := threeSquaresUpgradeIsometry486_checked

/-- The integral matrix for the three squares upgrade isometry 487 change computation. -/
def threeSquaresUpgradeIsometry487Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry487_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (7, 6, 6)) threeSquaresUpgradeIsometry487Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 487 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry487 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry487Change
  checked := threeSquaresUpgradeIsometry487_checked

/-- The integral matrix for the three squares upgrade isometry 488 change computation. -/
def threeSquaresUpgradeIsometry488Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry488_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 6, 7)) threeSquaresUpgradeIsometry488Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 488 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry488 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry488Change
  checked := threeSquaresUpgradeIsometry488_checked

/-- The integral matrix for the three squares upgrade isometry 489 change computation. -/
def threeSquaresUpgradeIsometry489Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry489_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 6, 8)) threeSquaresUpgradeIsometry489Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 489 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry489 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry489Change
  checked := threeSquaresUpgradeIsometry489_checked

/-- The integral matrix for the three squares upgrade isometry 490 change computation. -/
def threeSquaresUpgradeIsometry490Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry490_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 6, 9)) threeSquaresUpgradeIsometry490Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 490 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry490 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 6, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry490Change
  checked := threeSquaresUpgradeIsometry490_checked

/-- The integral matrix for the three squares upgrade isometry 491 change computation. -/
def threeSquaresUpgradeIsometry491Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry491_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 7, 1)) threeSquaresUpgradeIsometry491Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 491 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry491 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 1)
  representative := 28
  change := threeSquaresUpgradeIsometry491Change
  checked := threeSquaresUpgradeIsometry491_checked

/-- The integral matrix for the three squares upgrade isometry 492 change computation. -/
def threeSquaresUpgradeIsometry492Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry492_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 7, 2)) threeSquaresUpgradeIsometry492Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 492 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry492 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 2)
  representative := 27
  change := threeSquaresUpgradeIsometry492Change
  checked := threeSquaresUpgradeIsometry492_checked

/-- The integral matrix for the three squares upgrade isometry 493 change computation. -/
def threeSquaresUpgradeIsometry493Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry493_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (7, 7, 3)) threeSquaresUpgradeIsometry493Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 493 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry493 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 3)
  representative := 26
  change := threeSquaresUpgradeIsometry493Change
  checked := threeSquaresUpgradeIsometry493_checked

/-- The integral matrix for the three squares upgrade isometry 494 change computation. -/
def threeSquaresUpgradeIsometry494Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry494_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 7, 4)) threeSquaresUpgradeIsometry494Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 494 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry494 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 4)
  representative := 21
  change := threeSquaresUpgradeIsometry494Change
  checked := threeSquaresUpgradeIsometry494_checked

/-- The integral matrix for the three squares upgrade isometry 495 change computation. -/
def threeSquaresUpgradeIsometry495Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry495_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (7, 7, 5)) threeSquaresUpgradeIsometry495Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 495 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry495 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 5)
  representative := 11
  change := threeSquaresUpgradeIsometry495Change
  checked := threeSquaresUpgradeIsometry495_checked

/-- The integral matrix for the three squares upgrade isometry 496 change computation. -/
def threeSquaresUpgradeIsometry496Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry496_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (7, 7, 6)) threeSquaresUpgradeIsometry496Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 496 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry496 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 6)
  representative := 21
  change := threeSquaresUpgradeIsometry496Change
  checked := threeSquaresUpgradeIsometry496_checked

/-- The integral matrix for the three squares upgrade isometry 497 change computation. -/
def threeSquaresUpgradeIsometry497Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry497_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (7, 7, 7)) threeSquaresUpgradeIsometry497Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 497 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry497 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 7)
  representative := 26
  change := threeSquaresUpgradeIsometry497Change
  checked := threeSquaresUpgradeIsometry497_checked

/-- The integral matrix for the three squares upgrade isometry 498 change computation. -/
def threeSquaresUpgradeIsometry498Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry498_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 7, 8)) threeSquaresUpgradeIsometry498Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 498 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry498 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 8)
  representative := 27
  change := threeSquaresUpgradeIsometry498Change
  checked := threeSquaresUpgradeIsometry498_checked

/-- The integral matrix for the three squares upgrade isometry 499 change computation. -/
def threeSquaresUpgradeIsometry499Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry499_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 7, 9)) threeSquaresUpgradeIsometry499Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 499 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry499 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 7, 9)
  representative := 28
  change := threeSquaresUpgradeIsometry499Change
  checked := threeSquaresUpgradeIsometry499_checked

/-- The integral matrix for the three squares upgrade isometry 500 change computation. -/
def threeSquaresUpgradeIsometry500Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry500_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (7, 8, 2)) threeSquaresUpgradeIsometry500Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 500 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry500 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry500Change
  checked := threeSquaresUpgradeIsometry500_checked

/-- The integral matrix for the three squares upgrade isometry 501 change computation. -/
def threeSquaresUpgradeIsometry501Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry501_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 8, 3)) threeSquaresUpgradeIsometry501Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 501 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry501 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry501Change
  checked := threeSquaresUpgradeIsometry501_checked

/-- The integral matrix for the three squares upgrade isometry 502 change computation. -/
def threeSquaresUpgradeIsometry502Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry502_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 8, 4)) threeSquaresUpgradeIsometry502Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 502 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry502 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry502Change
  checked := threeSquaresUpgradeIsometry502_checked

/-- The integral matrix for the three squares upgrade isometry 503 change computation. -/
def threeSquaresUpgradeIsometry503Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry503_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (7, 8, 5)) threeSquaresUpgradeIsometry503Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 503 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry503 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry503Change
  checked := threeSquaresUpgradeIsometry503_checked

/-- The integral matrix for the three squares upgrade isometry 504 change computation. -/
def threeSquaresUpgradeIsometry504Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry504_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (7, 8, 6)) threeSquaresUpgradeIsometry504Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 504 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry504 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry504Change
  checked := threeSquaresUpgradeIsometry504_checked

/-- The integral matrix for the three squares upgrade isometry 505 change computation. -/
def threeSquaresUpgradeIsometry505Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry505_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (7, 8, 7)) threeSquaresUpgradeIsometry505Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 505 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry505 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry505Change
  checked := threeSquaresUpgradeIsometry505_checked

/-- The integral matrix for the three squares upgrade isometry 506 change computation. -/
def threeSquaresUpgradeIsometry506Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry506_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (7, 8, 8)) threeSquaresUpgradeIsometry506Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 506 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry506 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 8, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry506Change
  checked := threeSquaresUpgradeIsometry506_checked

/-- The integral matrix for the three squares upgrade isometry 507 change computation. -/
def threeSquaresUpgradeIsometry507Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry507_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 9, 3)) threeSquaresUpgradeIsometry507Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 507 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry507 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 9, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry507Change
  checked := threeSquaresUpgradeIsometry507_checked

/-- The integral matrix for the three squares upgrade isometry 508 change computation. -/
def threeSquaresUpgradeIsometry508Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry508_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 9, 4)) threeSquaresUpgradeIsometry508Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 508 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry508 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 9, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry508Change
  checked := threeSquaresUpgradeIsometry508_checked

/-- The integral matrix for the three squares upgrade isometry 509 change computation. -/
def threeSquaresUpgradeIsometry509Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

end Freely290
