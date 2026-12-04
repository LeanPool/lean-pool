/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01

public import LeanPool.Freely290.ThreeSquaresTail

/-! # Universal positive truant-seven extensions of the three-square seed

There are 619 positive raw codes in the stated finite coefficient box.
Signed permutations cover them by 31 representatives. Each representative
has a checked `diag(1,1,1,m)` subform and checked finite initial witnesses;
the three-square tail theorem then proves its full universality.
-/


@[expose] public section

namespace Freely290

theorem threeSquaresUpgradeIsometry509_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (7, 9, 5)) threeSquaresUpgradeIsometry509Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 509 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry509 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 9, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry509Change
  checked := threeSquaresUpgradeIsometry509_checked

/-- The integral matrix for the three squares upgrade isometry 510 change computation. -/
def threeSquaresUpgradeIsometry510Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry510_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (7, 9, 6)) threeSquaresUpgradeIsometry510Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 510 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry510 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 9, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry510Change
  checked := threeSquaresUpgradeIsometry510_checked

/-- The integral matrix for the three squares upgrade isometry 511 change computation. -/
def threeSquaresUpgradeIsometry511Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry511_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (7, 9, 7)) threeSquaresUpgradeIsometry511Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 511 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry511 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (7, 9, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry511Change
  checked := threeSquaresUpgradeIsometry511_checked

/-- The integral matrix for the three squares upgrade isometry 512 change computation. -/
def threeSquaresUpgradeIsometry512Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry512_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 1, 4)) threeSquaresUpgradeIsometry512Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 512 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry512 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 1, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry512Change
  checked := threeSquaresUpgradeIsometry512_checked

/-- The integral matrix for the three squares upgrade isometry 513 change computation. -/
def threeSquaresUpgradeIsometry513Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry513_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (8, 1, 5)) threeSquaresUpgradeIsometry513Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 513 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry513 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 1, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry513Change
  checked := threeSquaresUpgradeIsometry513_checked

/-- The integral matrix for the three squares upgrade isometry 514 change computation. -/
def threeSquaresUpgradeIsometry514Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry514_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 1, 6)) threeSquaresUpgradeIsometry514Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 514 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry514 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 1, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry514Change
  checked := threeSquaresUpgradeIsometry514_checked

/-- The integral matrix for the three squares upgrade isometry 515 change computation. -/
def threeSquaresUpgradeIsometry515Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry515_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (8, 2, 2)) threeSquaresUpgradeIsometry515Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 515 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry515 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 2)
  representative := 30
  change := threeSquaresUpgradeIsometry515Change
  checked := threeSquaresUpgradeIsometry515_checked

/-- The integral matrix for the three squares upgrade isometry 516 change computation. -/
def threeSquaresUpgradeIsometry516Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry516_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 2, 3)) threeSquaresUpgradeIsometry516Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 516 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry516 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 3)
  representative := 29
  change := threeSquaresUpgradeIsometry516Change
  checked := threeSquaresUpgradeIsometry516_checked

/-- The integral matrix for the three squares upgrade isometry 517 change computation. -/
def threeSquaresUpgradeIsometry517Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry517_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 2, 4)) threeSquaresUpgradeIsometry517Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 517 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry517 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 4)
  representative := 24
  change := threeSquaresUpgradeIsometry517Change
  checked := threeSquaresUpgradeIsometry517_checked

/-- The integral matrix for the three squares upgrade isometry 518 change computation. -/
def threeSquaresUpgradeIsometry518Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry518_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (8, 2, 5)) threeSquaresUpgradeIsometry518Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 518 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry518 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 5)
  representative := 14
  change := threeSquaresUpgradeIsometry518Change
  checked := threeSquaresUpgradeIsometry518_checked

/-- The integral matrix for the three squares upgrade isometry 519 change computation. -/
def threeSquaresUpgradeIsometry519Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry519_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 2, 6)) threeSquaresUpgradeIsometry519Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 519 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry519 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 6)
  representative := 24
  change := threeSquaresUpgradeIsometry519Change
  checked := threeSquaresUpgradeIsometry519_checked

/-- The integral matrix for the three squares upgrade isometry 520 change computation. -/
def threeSquaresUpgradeIsometry520Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry520_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 2, 7)) threeSquaresUpgradeIsometry520Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 520 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry520 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 7)
  representative := 29
  change := threeSquaresUpgradeIsometry520Change
  checked := threeSquaresUpgradeIsometry520_checked

/-- The integral matrix for the three squares upgrade isometry 521 change computation. -/
def threeSquaresUpgradeIsometry521Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry521_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (8, 2, 8)) threeSquaresUpgradeIsometry521Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 521 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry521 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 2, 8)
  representative := 30
  change := threeSquaresUpgradeIsometry521Change
  checked := threeSquaresUpgradeIsometry521_checked

/-- The integral matrix for the three squares upgrade isometry 522 change computation. -/
def threeSquaresUpgradeIsometry522Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry522_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 3, 2)) threeSquaresUpgradeIsometry522Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 522 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry522 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry522Change
  checked := threeSquaresUpgradeIsometry522_checked

/-- The integral matrix for the three squares upgrade isometry 523 change computation. -/
def threeSquaresUpgradeIsometry523Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry523_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (8, 3, 3)) threeSquaresUpgradeIsometry523Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 523 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry523 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry523Change
  checked := threeSquaresUpgradeIsometry523_checked

/-- The integral matrix for the three squares upgrade isometry 524 change computation. -/
def threeSquaresUpgradeIsometry524Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry524_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 3, 4)) threeSquaresUpgradeIsometry524Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 524 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry524 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry524Change
  checked := threeSquaresUpgradeIsometry524_checked

/-- The integral matrix for the three squares upgrade isometry 525 change computation. -/
def threeSquaresUpgradeIsometry525Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry525_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (8, 3, 5)) threeSquaresUpgradeIsometry525Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 525 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry525 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry525Change
  checked := threeSquaresUpgradeIsometry525_checked

/-- The integral matrix for the three squares upgrade isometry 526 change computation. -/
def threeSquaresUpgradeIsometry526Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry526_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 3, 6)) threeSquaresUpgradeIsometry526Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 526 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry526 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry526Change
  checked := threeSquaresUpgradeIsometry526_checked

/-- The integral matrix for the three squares upgrade isometry 527 change computation. -/
def threeSquaresUpgradeIsometry527Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry527_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (8, 3, 7)) threeSquaresUpgradeIsometry527Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 527 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry527 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry527Change
  checked := threeSquaresUpgradeIsometry527_checked

/-- The integral matrix for the three squares upgrade isometry 528 change computation. -/
def threeSquaresUpgradeIsometry528Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry528_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 3, 8)) threeSquaresUpgradeIsometry528Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 528 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry528 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 3, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry528Change
  checked := threeSquaresUpgradeIsometry528_checked

/-- The integral matrix for the three squares upgrade isometry 529 change computation. -/
def threeSquaresUpgradeIsometry529Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry529_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 4, 1)) threeSquaresUpgradeIsometry529Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 529 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry529 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry529Change
  checked := threeSquaresUpgradeIsometry529_checked

/-- The integral matrix for the three squares upgrade isometry 530 change computation. -/
def threeSquaresUpgradeIsometry530Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry530_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 4, 2)) threeSquaresUpgradeIsometry530Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 530 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry530 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry530Change
  checked := threeSquaresUpgradeIsometry530_checked

/-- The integral matrix for the three squares upgrade isometry 531 change computation. -/
def threeSquaresUpgradeIsometry531Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry531_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 4, 3)) threeSquaresUpgradeIsometry531Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 531 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry531 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry531Change
  checked := threeSquaresUpgradeIsometry531_checked

/-- The integral matrix for the three squares upgrade isometry 532 change computation. -/
def threeSquaresUpgradeIsometry532Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry532_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (8, 4, 4)) threeSquaresUpgradeIsometry532Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 532 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry532 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry532Change
  checked := threeSquaresUpgradeIsometry532_checked

/-- The integral matrix for the three squares upgrade isometry 533 change computation. -/
def threeSquaresUpgradeIsometry533Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry533_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (8, 4, 5)) threeSquaresUpgradeIsometry533Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 533 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry533 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry533Change
  checked := threeSquaresUpgradeIsometry533_checked

/-- The integral matrix for the three squares upgrade isometry 534 change computation. -/
def threeSquaresUpgradeIsometry534Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry534_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (8, 4, 6)) threeSquaresUpgradeIsometry534Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 534 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry534 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry534Change
  checked := threeSquaresUpgradeIsometry534_checked

/-- The integral matrix for the three squares upgrade isometry 535 change computation. -/
def threeSquaresUpgradeIsometry535Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry535_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 4, 7)) threeSquaresUpgradeIsometry535Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 535 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry535 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry535Change
  checked := threeSquaresUpgradeIsometry535_checked

/-- The integral matrix for the three squares upgrade isometry 536 change computation. -/
def threeSquaresUpgradeIsometry536Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry536_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 4, 8)) threeSquaresUpgradeIsometry536Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 536 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry536 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry536Change
  checked := threeSquaresUpgradeIsometry536_checked

/-- The integral matrix for the three squares upgrade isometry 537 change computation. -/
def threeSquaresUpgradeIsometry537Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry537_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 4, 9)) threeSquaresUpgradeIsometry537Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 537 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry537 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 4, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry537Change
  checked := threeSquaresUpgradeIsometry537_checked

/-- The integral matrix for the three squares upgrade isometry 538 change computation. -/
def threeSquaresUpgradeIsometry538Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry538_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (8, 5, 1)) threeSquaresUpgradeIsometry538Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 538 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry538 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 1)
  representative := 15
  change := threeSquaresUpgradeIsometry538Change
  checked := threeSquaresUpgradeIsometry538_checked

/-- The integral matrix for the three squares upgrade isometry 539 change computation. -/
def threeSquaresUpgradeIsometry539Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry539_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (8, 5, 2)) threeSquaresUpgradeIsometry539Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 539 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry539 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 2)
  representative := 14
  change := threeSquaresUpgradeIsometry539Change
  checked := threeSquaresUpgradeIsometry539_checked

/-- The integral matrix for the three squares upgrade isometry 540 change computation. -/
def threeSquaresUpgradeIsometry540Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry540_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (8, 5, 3)) threeSquaresUpgradeIsometry540Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 540 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry540 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 3)
  representative := 12
  change := threeSquaresUpgradeIsometry540Change
  checked := threeSquaresUpgradeIsometry540_checked

/-- The integral matrix for the three squares upgrade isometry 541 change computation. -/
def threeSquaresUpgradeIsometry541Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry541_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (8, 5, 4)) threeSquaresUpgradeIsometry541Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 541 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry541 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 4)
  representative := 8
  change := threeSquaresUpgradeIsometry541Change
  checked := threeSquaresUpgradeIsometry541_checked

/-- The integral matrix for the three squares upgrade isometry 542 change computation. -/
def threeSquaresUpgradeIsometry542Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry542_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (8, 5, 5)) threeSquaresUpgradeIsometry542Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 542 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry542 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 5)
  representative := 3
  change := threeSquaresUpgradeIsometry542Change
  checked := threeSquaresUpgradeIsometry542_checked

/-- The integral matrix for the three squares upgrade isometry 543 change computation. -/
def threeSquaresUpgradeIsometry543Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry543_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (8, 5, 6)) threeSquaresUpgradeIsometry543Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 543 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry543 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 6)
  representative := 8
  change := threeSquaresUpgradeIsometry543Change
  checked := threeSquaresUpgradeIsometry543_checked

/-- The integral matrix for the three squares upgrade isometry 544 change computation. -/
def threeSquaresUpgradeIsometry544Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry544_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (8, 5, 7)) threeSquaresUpgradeIsometry544Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 544 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry544 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 7)
  representative := 12
  change := threeSquaresUpgradeIsometry544Change
  checked := threeSquaresUpgradeIsometry544_checked

/-- The integral matrix for the three squares upgrade isometry 545 change computation. -/
def threeSquaresUpgradeIsometry545Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry545_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (8, 5, 8)) threeSquaresUpgradeIsometry545Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 545 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry545 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 8)
  representative := 14
  change := threeSquaresUpgradeIsometry545Change
  checked := threeSquaresUpgradeIsometry545_checked

/-- The integral matrix for the three squares upgrade isometry 546 change computation. -/
def threeSquaresUpgradeIsometry546Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry546_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (8, 5, 9)) threeSquaresUpgradeIsometry546Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 546 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry546 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 5, 9)
  representative := 15
  change := threeSquaresUpgradeIsometry546Change
  checked := threeSquaresUpgradeIsometry546_checked

/-- The integral matrix for the three squares upgrade isometry 547 change computation. -/
def threeSquaresUpgradeIsometry547Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry547_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 6, 1)) threeSquaresUpgradeIsometry547Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 547 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry547 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry547Change
  checked := threeSquaresUpgradeIsometry547_checked

/-- The integral matrix for the three squares upgrade isometry 548 change computation. -/
def threeSquaresUpgradeIsometry548Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry548_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 6, 2)) threeSquaresUpgradeIsometry548Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 548 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry548 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry548Change
  checked := threeSquaresUpgradeIsometry548_checked

/-- The integral matrix for the three squares upgrade isometry 549 change computation. -/
def threeSquaresUpgradeIsometry549Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry549_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 6, 3)) threeSquaresUpgradeIsometry549Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 549 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry549 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry549Change
  checked := threeSquaresUpgradeIsometry549_checked

/-- The integral matrix for the three squares upgrade isometry 550 change computation. -/
def threeSquaresUpgradeIsometry550Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry550_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (8, 6, 4)) threeSquaresUpgradeIsometry550Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 550 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry550 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry550Change
  checked := threeSquaresUpgradeIsometry550_checked

/-- The integral matrix for the three squares upgrade isometry 551 change computation. -/
def threeSquaresUpgradeIsometry551Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry551_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (8, 6, 5)) threeSquaresUpgradeIsometry551Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 551 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry551 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry551Change
  checked := threeSquaresUpgradeIsometry551_checked

/-- The integral matrix for the three squares upgrade isometry 552 change computation. -/
def threeSquaresUpgradeIsometry552Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry552_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (8, 6, 6)) threeSquaresUpgradeIsometry552Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 552 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry552 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry552Change
  checked := threeSquaresUpgradeIsometry552_checked

/-- The integral matrix for the three squares upgrade isometry 553 change computation. -/
def threeSquaresUpgradeIsometry553Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry553_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 6, 7)) threeSquaresUpgradeIsometry553Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 553 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry553 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry553Change
  checked := threeSquaresUpgradeIsometry553_checked

/-- The integral matrix for the three squares upgrade isometry 554 change computation. -/
def threeSquaresUpgradeIsometry554Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry554_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 6, 8)) threeSquaresUpgradeIsometry554Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 554 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry554 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry554Change
  checked := threeSquaresUpgradeIsometry554_checked

/-- The integral matrix for the three squares upgrade isometry 555 change computation. -/
def threeSquaresUpgradeIsometry555Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry555_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 6, 9)) threeSquaresUpgradeIsometry555Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 555 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry555 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 6, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry555Change
  checked := threeSquaresUpgradeIsometry555_checked

/-- The integral matrix for the three squares upgrade isometry 556 change computation. -/
def threeSquaresUpgradeIsometry556Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry556_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 7, 2)) threeSquaresUpgradeIsometry556Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 556 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry556 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry556Change
  checked := threeSquaresUpgradeIsometry556_checked

/-- The integral matrix for the three squares upgrade isometry 557 change computation. -/
def threeSquaresUpgradeIsometry557Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry557_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (8, 7, 3)) threeSquaresUpgradeIsometry557Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 557 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry557 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry557Change
  checked := threeSquaresUpgradeIsometry557_checked

/-- The integral matrix for the three squares upgrade isometry 558 change computation. -/
def threeSquaresUpgradeIsometry558Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry558_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 7, 4)) threeSquaresUpgradeIsometry558Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 558 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry558 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry558Change
  checked := threeSquaresUpgradeIsometry558_checked

/-- The integral matrix for the three squares upgrade isometry 559 change computation. -/
def threeSquaresUpgradeIsometry559Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry559_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (8, 7, 5)) threeSquaresUpgradeIsometry559Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 559 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry559 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry559Change
  checked := threeSquaresUpgradeIsometry559_checked

/-- The integral matrix for the three squares upgrade isometry 560 change computation. -/
def threeSquaresUpgradeIsometry560Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry560_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (8, 7, 6)) threeSquaresUpgradeIsometry560Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 560 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry560 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry560Change
  checked := threeSquaresUpgradeIsometry560_checked

/-- The integral matrix for the three squares upgrade isometry 561 change computation. -/
def threeSquaresUpgradeIsometry561Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry561_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (8, 7, 7)) threeSquaresUpgradeIsometry561Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 561 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry561 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry561Change
  checked := threeSquaresUpgradeIsometry561_checked

/-- The integral matrix for the three squares upgrade isometry 562 change computation. -/
def threeSquaresUpgradeIsometry562Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry562_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 7, 8)) threeSquaresUpgradeIsometry562Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 562 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry562 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 7, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry562Change
  checked := threeSquaresUpgradeIsometry562_checked

/-- The integral matrix for the three squares upgrade isometry 563 change computation. -/
def threeSquaresUpgradeIsometry563Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry563_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (8, 8, 2)) threeSquaresUpgradeIsometry563Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 563 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry563 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 2)
  representative := 30
  change := threeSquaresUpgradeIsometry563Change
  checked := threeSquaresUpgradeIsometry563_checked

/-- The integral matrix for the three squares upgrade isometry 564 change computation. -/
def threeSquaresUpgradeIsometry564Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry564_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 8, 3)) threeSquaresUpgradeIsometry564Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 564 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry564 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 3)
  representative := 29
  change := threeSquaresUpgradeIsometry564Change
  checked := threeSquaresUpgradeIsometry564_checked

/-- The integral matrix for the three squares upgrade isometry 565 change computation. -/
def threeSquaresUpgradeIsometry565Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry565_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 8, 4)) threeSquaresUpgradeIsometry565Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 565 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry565 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 4)
  representative := 24
  change := threeSquaresUpgradeIsometry565Change
  checked := threeSquaresUpgradeIsometry565_checked

/-- The integral matrix for the three squares upgrade isometry 566 change computation. -/
def threeSquaresUpgradeIsometry566Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry566_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (8, 8, 5)) threeSquaresUpgradeIsometry566Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 566 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry566 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 5)
  representative := 14
  change := threeSquaresUpgradeIsometry566Change
  checked := threeSquaresUpgradeIsometry566_checked

/-- The integral matrix for the three squares upgrade isometry 567 change computation. -/
def threeSquaresUpgradeIsometry567Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry567_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (8, 8, 6)) threeSquaresUpgradeIsometry567Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 567 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry567 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 6)
  representative := 24
  change := threeSquaresUpgradeIsometry567Change
  checked := threeSquaresUpgradeIsometry567_checked

/-- The integral matrix for the three squares upgrade isometry 568 change computation. -/
def threeSquaresUpgradeIsometry568Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry568_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (8, 8, 7)) threeSquaresUpgradeIsometry568Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 568 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry568 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 7)
  representative := 29
  change := threeSquaresUpgradeIsometry568Change
  checked := threeSquaresUpgradeIsometry568_checked

/-- The integral matrix for the three squares upgrade isometry 569 change computation. -/
def threeSquaresUpgradeIsometry569Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry569_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (8, 8, 8)) threeSquaresUpgradeIsometry569Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 569 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry569 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 8, 8)
  representative := 30
  change := threeSquaresUpgradeIsometry569Change
  checked := threeSquaresUpgradeIsometry569_checked

/-- The integral matrix for the three squares upgrade isometry 570 change computation. -/
def threeSquaresUpgradeIsometry570Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry570_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 9, 4)) threeSquaresUpgradeIsometry570Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 570 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry570 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 9, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry570Change
  checked := threeSquaresUpgradeIsometry570_checked

/-- The integral matrix for the three squares upgrade isometry 571 change computation. -/
def threeSquaresUpgradeIsometry571Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry571_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (8, 9, 5)) threeSquaresUpgradeIsometry571Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 571 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry571 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 9, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry571Change
  checked := threeSquaresUpgradeIsometry571_checked

/-- The integral matrix for the three squares upgrade isometry 572 change computation. -/
def threeSquaresUpgradeIsometry572Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry572_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (8, 9, 6)) threeSquaresUpgradeIsometry572Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 572 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry572 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (8, 9, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry572Change
  checked := threeSquaresUpgradeIsometry572_checked

/-- The integral matrix for the three squares upgrade isometry 573 change computation. -/
def threeSquaresUpgradeIsometry573Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry573_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 2, 4)) threeSquaresUpgradeIsometry573Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 573 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry573 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 2, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry573Change
  checked := threeSquaresUpgradeIsometry573_checked

/-- The integral matrix for the three squares upgrade isometry 574 change computation. -/
def threeSquaresUpgradeIsometry574Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry574_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (9, 2, 5)) threeSquaresUpgradeIsometry574Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 574 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry574 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 2, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry574Change
  checked := threeSquaresUpgradeIsometry574_checked

/-- The integral matrix for the three squares upgrade isometry 575 change computation. -/
def threeSquaresUpgradeIsometry575Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry575_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 2, 6)) threeSquaresUpgradeIsometry575Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 575 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry575 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 2, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry575Change
  checked := threeSquaresUpgradeIsometry575_checked

/-- The integral matrix for the three squares upgrade isometry 576 change computation. -/
def threeSquaresUpgradeIsometry576Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry576_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (9, 3, 3)) threeSquaresUpgradeIsometry576Change =
      true :=
  by decide +kernel

end Freely290
