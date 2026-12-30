/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.ThreeSquaresEscalation.Part02.Batch01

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

/-- The three squares upgrade isometry 576 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry576 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 3, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry576Change
  checked := threeSquaresUpgradeIsometry576_checked

/-- The integral matrix for the three squares upgrade isometry 577 change computation. -/
def threeSquaresUpgradeIsometry577Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry577_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 3, 4)) threeSquaresUpgradeIsometry577Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 577 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry577 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 3, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry577Change
  checked := threeSquaresUpgradeIsometry577_checked

/-- The integral matrix for the three squares upgrade isometry 578 change computation. -/
def threeSquaresUpgradeIsometry578Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry578_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (9, 3, 5)) threeSquaresUpgradeIsometry578Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 578 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry578 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 3, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry578Change
  checked := threeSquaresUpgradeIsometry578_checked

/-- The integral matrix for the three squares upgrade isometry 579 change computation. -/
def threeSquaresUpgradeIsometry579Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry579_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 3, 6)) threeSquaresUpgradeIsometry579Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 579 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry579 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 3, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry579Change
  checked := threeSquaresUpgradeIsometry579_checked

/-- The integral matrix for the three squares upgrade isometry 580 change computation. -/
def threeSquaresUpgradeIsometry580Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry580_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (9, 3, 7)) threeSquaresUpgradeIsometry580Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 580 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry580 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 3, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry580Change
  checked := threeSquaresUpgradeIsometry580_checked

/-- The integral matrix for the three squares upgrade isometry 581 change computation. -/
def threeSquaresUpgradeIsometry581Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry581_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 4, 2)) threeSquaresUpgradeIsometry581Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 581 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry581 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry581Change
  checked := threeSquaresUpgradeIsometry581_checked

/-- The integral matrix for the three squares upgrade isometry 582 change computation. -/
def threeSquaresUpgradeIsometry582Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry582_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 4, 3)) threeSquaresUpgradeIsometry582Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 582 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry582 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry582Change
  checked := threeSquaresUpgradeIsometry582_checked

/-- The integral matrix for the three squares upgrade isometry 583 change computation. -/
def threeSquaresUpgradeIsometry583Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry583_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (9, 4, 4)) threeSquaresUpgradeIsometry583Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 583 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry583 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry583Change
  checked := threeSquaresUpgradeIsometry583_checked

/-- The integral matrix for the three squares upgrade isometry 584 change computation. -/
def threeSquaresUpgradeIsometry584Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry584_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (9, 4, 5)) threeSquaresUpgradeIsometry584Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 584 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry584 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry584Change
  checked := threeSquaresUpgradeIsometry584_checked

/-- The integral matrix for the three squares upgrade isometry 585 change computation. -/
def threeSquaresUpgradeIsometry585Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry585_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (9, 4, 6)) threeSquaresUpgradeIsometry585Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 585 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry585 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry585Change
  checked := threeSquaresUpgradeIsometry585_checked

/-- The integral matrix for the three squares upgrade isometry 586 change computation. -/
def threeSquaresUpgradeIsometry586Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry586_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 4, 7)) threeSquaresUpgradeIsometry586Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 586 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry586 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry586Change
  checked := threeSquaresUpgradeIsometry586_checked

/-- The integral matrix for the three squares upgrade isometry 587 change computation. -/
def threeSquaresUpgradeIsometry587Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry587_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 4, 8)) threeSquaresUpgradeIsometry587Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 587 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry587 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 4, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry587Change
  checked := threeSquaresUpgradeIsometry587_checked

/-- The integral matrix for the three squares upgrade isometry 588 change computation. -/
def threeSquaresUpgradeIsometry588Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry588_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (9, 5, 2)) threeSquaresUpgradeIsometry588Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 588 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry588 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 2)
  representative := 15
  change := threeSquaresUpgradeIsometry588Change
  checked := threeSquaresUpgradeIsometry588_checked

/-- The integral matrix for the three squares upgrade isometry 589 change computation. -/
def threeSquaresUpgradeIsometry589Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry589_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (9, 5, 3)) threeSquaresUpgradeIsometry589Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 589 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry589 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 3)
  representative := 13
  change := threeSquaresUpgradeIsometry589Change
  checked := threeSquaresUpgradeIsometry589_checked

/-- The integral matrix for the three squares upgrade isometry 590 change computation. -/
def threeSquaresUpgradeIsometry590Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry590_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (9, 5, 4)) threeSquaresUpgradeIsometry590Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 590 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry590 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 4)
  representative := 9
  change := threeSquaresUpgradeIsometry590Change
  checked := threeSquaresUpgradeIsometry590_checked

/-- The integral matrix for the three squares upgrade isometry 591 change computation. -/
def threeSquaresUpgradeIsometry591Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry591_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (9, 5, 5)) threeSquaresUpgradeIsometry591Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 591 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry591 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 5)
  representative := 4
  change := threeSquaresUpgradeIsometry591Change
  checked := threeSquaresUpgradeIsometry591_checked

/-- The integral matrix for the three squares upgrade isometry 592 change computation. -/
def threeSquaresUpgradeIsometry592Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry592_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (9, 5, 6)) threeSquaresUpgradeIsometry592Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 592 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry592 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 6)
  representative := 9
  change := threeSquaresUpgradeIsometry592Change
  checked := threeSquaresUpgradeIsometry592_checked

/-- The integral matrix for the three squares upgrade isometry 593 change computation. -/
def threeSquaresUpgradeIsometry593Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry593_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (9, 5, 7)) threeSquaresUpgradeIsometry593Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 593 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry593 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 7)
  representative := 13
  change := threeSquaresUpgradeIsometry593Change
  checked := threeSquaresUpgradeIsometry593_checked

/-- The integral matrix for the three squares upgrade isometry 594 change computation. -/
def threeSquaresUpgradeIsometry594Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry594_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (9, 5, 8)) threeSquaresUpgradeIsometry594Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 594 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry594 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 5, 8)
  representative := 15
  change := threeSquaresUpgradeIsometry594Change
  checked := threeSquaresUpgradeIsometry594_checked

/-- The integral matrix for the three squares upgrade isometry 595 change computation. -/
def threeSquaresUpgradeIsometry595Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry595_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 6, 2)) threeSquaresUpgradeIsometry595Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 595 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry595 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry595Change
  checked := threeSquaresUpgradeIsometry595_checked

/-- The integral matrix for the three squares upgrade isometry 596 change computation. -/
def threeSquaresUpgradeIsometry596Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry596_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 6, 3)) threeSquaresUpgradeIsometry596Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 596 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry596 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry596Change
  checked := threeSquaresUpgradeIsometry596_checked

/-- The integral matrix for the three squares upgrade isometry 597 change computation. -/
def threeSquaresUpgradeIsometry597Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry597_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (9, 6, 4)) threeSquaresUpgradeIsometry597Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 597 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry597 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry597Change
  checked := threeSquaresUpgradeIsometry597_checked

/-- The integral matrix for the three squares upgrade isometry 598 change computation. -/
def threeSquaresUpgradeIsometry598Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry598_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (9, 6, 5)) threeSquaresUpgradeIsometry598Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 598 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry598 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry598Change
  checked := threeSquaresUpgradeIsometry598_checked

/-- The integral matrix for the three squares upgrade isometry 599 change computation. -/
def threeSquaresUpgradeIsometry599Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry599_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (9, 6, 6)) threeSquaresUpgradeIsometry599Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 599 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry599 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry599Change
  checked := threeSquaresUpgradeIsometry599_checked

/-- The integral matrix for the three squares upgrade isometry 600 change computation. -/
def threeSquaresUpgradeIsometry600Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry600_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 6, 7)) threeSquaresUpgradeIsometry600Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 600 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry600 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry600Change
  checked := threeSquaresUpgradeIsometry600_checked

/-- The integral matrix for the three squares upgrade isometry 601 change computation. -/
def threeSquaresUpgradeIsometry601Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry601_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 6, 8)) threeSquaresUpgradeIsometry601Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 601 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry601 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 6, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry601Change
  checked := threeSquaresUpgradeIsometry601_checked

/-- The integral matrix for the three squares upgrade isometry 602 change computation. -/
def threeSquaresUpgradeIsometry602Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry602_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (9, 7, 3)) threeSquaresUpgradeIsometry602Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 602 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry602 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 7, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry602Change
  checked := threeSquaresUpgradeIsometry602_checked

/-- The integral matrix for the three squares upgrade isometry 603 change computation. -/
def threeSquaresUpgradeIsometry603Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry603_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 7, 4)) threeSquaresUpgradeIsometry603Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 603 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry603 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 7, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry603Change
  checked := threeSquaresUpgradeIsometry603_checked

/-- The integral matrix for the three squares upgrade isometry 604 change computation. -/
def threeSquaresUpgradeIsometry604Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry604_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (9, 7, 5)) threeSquaresUpgradeIsometry604Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 604 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry604 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 7, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry604Change
  checked := threeSquaresUpgradeIsometry604_checked

/-- The integral matrix for the three squares upgrade isometry 605 change computation. -/
def threeSquaresUpgradeIsometry605Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry605_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (9, 7, 6)) threeSquaresUpgradeIsometry605Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 605 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry605 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 7, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry605Change
  checked := threeSquaresUpgradeIsometry605_checked

/-- The integral matrix for the three squares upgrade isometry 606 change computation. -/
def threeSquaresUpgradeIsometry606Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry606_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (9, 7, 7)) threeSquaresUpgradeIsometry606Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 606 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry606 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 7, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry606Change
  checked := threeSquaresUpgradeIsometry606_checked

/-- The integral matrix for the three squares upgrade isometry 607 change computation. -/
def threeSquaresUpgradeIsometry607Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry607_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 8, 4)) threeSquaresUpgradeIsometry607Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 607 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry607 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 8, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry607Change
  checked := threeSquaresUpgradeIsometry607_checked

/-- The integral matrix for the three squares upgrade isometry 608 change computation. -/
def threeSquaresUpgradeIsometry608Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry608_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (9, 8, 5)) threeSquaresUpgradeIsometry608Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 608 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry608 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 8, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry608Change
  checked := threeSquaresUpgradeIsometry608_checked

/-- The integral matrix for the three squares upgrade isometry 609 change computation. -/
def threeSquaresUpgradeIsometry609Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry609_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (9, 8, 6)) threeSquaresUpgradeIsometry609Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 609 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry609 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (9, 8, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry609Change
  checked := threeSquaresUpgradeIsometry609_checked

/-- The integral matrix for the three squares upgrade isometry 610 change computation. -/
def threeSquaresUpgradeIsometry610Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry610_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (10, 4, 4)) threeSquaresUpgradeIsometry610Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 610 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry610 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 4, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry610Change
  checked := threeSquaresUpgradeIsometry610_checked

/-- The integral matrix for the three squares upgrade isometry 611 change computation. -/
def threeSquaresUpgradeIsometry611Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry611_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (10, 4, 5)) threeSquaresUpgradeIsometry611Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 611 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry611 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 4, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry611Change
  checked := threeSquaresUpgradeIsometry611_checked

/-- The integral matrix for the three squares upgrade isometry 612 change computation. -/
def threeSquaresUpgradeIsometry612Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry612_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (10, 4, 6)) threeSquaresUpgradeIsometry612Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 612 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry612 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 4, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry612Change
  checked := threeSquaresUpgradeIsometry612_checked

/-- The integral matrix for the three squares upgrade isometry 613 change computation. -/
def threeSquaresUpgradeIsometry613Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry613_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (10, 5, 4)) threeSquaresUpgradeIsometry613Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 613 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry613 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 5, 4)
  representative := 10
  change := threeSquaresUpgradeIsometry613Change
  checked := threeSquaresUpgradeIsometry613_checked

/-- The integral matrix for the three squares upgrade isometry 614 change computation. -/
def threeSquaresUpgradeIsometry614Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry614_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (10, 5, 5)) threeSquaresUpgradeIsometry614Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 614 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry614 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 5, 5)
  representative := 5
  change := threeSquaresUpgradeIsometry614Change
  checked := threeSquaresUpgradeIsometry614_checked

/-- The integral matrix for the three squares upgrade isometry 615 change computation. -/
def threeSquaresUpgradeIsometry615Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry615_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (10, 5, 6)) threeSquaresUpgradeIsometry615Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 615 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry615 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 5, 6)
  representative := 10
  change := threeSquaresUpgradeIsometry615Change
  checked := threeSquaresUpgradeIsometry615_checked

/-- The integral matrix for the three squares upgrade isometry 616 change computation. -/
def threeSquaresUpgradeIsometry616Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry616_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (10, 6, 4)) threeSquaresUpgradeIsometry616Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 616 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry616 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 6, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry616Change
  checked := threeSquaresUpgradeIsometry616_checked

/-- The integral matrix for the three squares upgrade isometry 617 change computation. -/
def threeSquaresUpgradeIsometry617Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry617_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (10, 6, 5)) threeSquaresUpgradeIsometry617Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 617 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry617 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 6, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry617Change
  checked := threeSquaresUpgradeIsometry617_checked

/-- The integral matrix for the three squares upgrade isometry 618 change computation. -/
def threeSquaresUpgradeIsometry618Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry618_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (10, 6, 6)) threeSquaresUpgradeIsometry618Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 618 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry618 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (10, 6, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry618Change
  checked := threeSquaresUpgradeIsometry618_checked

/-- Chunk 0 of the table `threeSquaresUpgradeIsometries`. -/
def threeSquaresUpgradeIsometriesChunk0 : List ThreeSquaresUpgradeIsometryCertificate :=
  [threeSquaresUpgradeIsometry000, threeSquaresUpgradeIsometry001,
    threeSquaresUpgradeIsometry002, threeSquaresUpgradeIsometry003,
    threeSquaresUpgradeIsometry004, threeSquaresUpgradeIsometry005,
    threeSquaresUpgradeIsometry006, threeSquaresUpgradeIsometry007,
    threeSquaresUpgradeIsometry008, threeSquaresUpgradeIsometry009,
    threeSquaresUpgradeIsometry010, threeSquaresUpgradeIsometry011,
    threeSquaresUpgradeIsometry012, threeSquaresUpgradeIsometry013,
    threeSquaresUpgradeIsometry014, threeSquaresUpgradeIsometry015,
    threeSquaresUpgradeIsometry016, threeSquaresUpgradeIsometry017,
    threeSquaresUpgradeIsometry018, threeSquaresUpgradeIsometry019,
    threeSquaresUpgradeIsometry020, threeSquaresUpgradeIsometry021,
    threeSquaresUpgradeIsometry022, threeSquaresUpgradeIsometry023,
    threeSquaresUpgradeIsometry024, threeSquaresUpgradeIsometry025,
    threeSquaresUpgradeIsometry026, threeSquaresUpgradeIsometry027,
    threeSquaresUpgradeIsometry028, threeSquaresUpgradeIsometry029,
    threeSquaresUpgradeIsometry030, threeSquaresUpgradeIsometry031,
    threeSquaresUpgradeIsometry032, threeSquaresUpgradeIsometry033,
    threeSquaresUpgradeIsometry034, threeSquaresUpgradeIsometry035,
    threeSquaresUpgradeIsometry036, threeSquaresUpgradeIsometry037,
    threeSquaresUpgradeIsometry038, threeSquaresUpgradeIsometry039,
    threeSquaresUpgradeIsometry040, threeSquaresUpgradeIsometry041,
    threeSquaresUpgradeIsometry042, threeSquaresUpgradeIsometry043,
    threeSquaresUpgradeIsometry044, threeSquaresUpgradeIsometry045,
    threeSquaresUpgradeIsometry046, threeSquaresUpgradeIsometry047,
    threeSquaresUpgradeIsometry048, threeSquaresUpgradeIsometry049,
    threeSquaresUpgradeIsometry050, threeSquaresUpgradeIsometry051,
    threeSquaresUpgradeIsometry052, threeSquaresUpgradeIsometry053,
    threeSquaresUpgradeIsometry054, threeSquaresUpgradeIsometry055,
    threeSquaresUpgradeIsometry056, threeSquaresUpgradeIsometry057,
    threeSquaresUpgradeIsometry058, threeSquaresUpgradeIsometry059,
    threeSquaresUpgradeIsometry060, threeSquaresUpgradeIsometry061,
    threeSquaresUpgradeIsometry062, threeSquaresUpgradeIsometry063,
    threeSquaresUpgradeIsometry064, threeSquaresUpgradeIsometry065,
    threeSquaresUpgradeIsometry066, threeSquaresUpgradeIsometry067,
    threeSquaresUpgradeIsometry068, threeSquaresUpgradeIsometry069,
    threeSquaresUpgradeIsometry070, threeSquaresUpgradeIsometry071,
    threeSquaresUpgradeIsometry072, threeSquaresUpgradeIsometry073,
    threeSquaresUpgradeIsometry074, threeSquaresUpgradeIsometry075,
    threeSquaresUpgradeIsometry076, threeSquaresUpgradeIsometry077,
    threeSquaresUpgradeIsometry078, threeSquaresUpgradeIsometry079,
    threeSquaresUpgradeIsometry080, threeSquaresUpgradeIsometry081,
    threeSquaresUpgradeIsometry082, threeSquaresUpgradeIsometry083,
    threeSquaresUpgradeIsometry084, threeSquaresUpgradeIsometry085,
    threeSquaresUpgradeIsometry086, threeSquaresUpgradeIsometry087,
    threeSquaresUpgradeIsometry088, threeSquaresUpgradeIsometry089,
    threeSquaresUpgradeIsometry090, threeSquaresUpgradeIsometry091,
    threeSquaresUpgradeIsometry092, threeSquaresUpgradeIsometry093,
    threeSquaresUpgradeIsometry094, threeSquaresUpgradeIsometry095,
    threeSquaresUpgradeIsometry096, threeSquaresUpgradeIsometry097,
    threeSquaresUpgradeIsometry098, threeSquaresUpgradeIsometry099,
    threeSquaresUpgradeIsometry100, threeSquaresUpgradeIsometry101,
    threeSquaresUpgradeIsometry102, threeSquaresUpgradeIsometry103,
    threeSquaresUpgradeIsometry104, threeSquaresUpgradeIsometry105,
    threeSquaresUpgradeIsometry106, threeSquaresUpgradeIsometry107,
    threeSquaresUpgradeIsometry108, threeSquaresUpgradeIsometry109,
    threeSquaresUpgradeIsometry110, threeSquaresUpgradeIsometry111,
    threeSquaresUpgradeIsometry112, threeSquaresUpgradeIsometry113,
    threeSquaresUpgradeIsometry114, threeSquaresUpgradeIsometry115,
    threeSquaresUpgradeIsometry116, threeSquaresUpgradeIsometry117,
    threeSquaresUpgradeIsometry118, threeSquaresUpgradeIsometry119,
    threeSquaresUpgradeIsometry120, threeSquaresUpgradeIsometry121,
    threeSquaresUpgradeIsometry122, threeSquaresUpgradeIsometry123,
    threeSquaresUpgradeIsometry124, threeSquaresUpgradeIsometry125,
    threeSquaresUpgradeIsometry126, threeSquaresUpgradeIsometry127,
    threeSquaresUpgradeIsometry128, threeSquaresUpgradeIsometry129,
    threeSquaresUpgradeIsometry130, threeSquaresUpgradeIsometry131,
    threeSquaresUpgradeIsometry132, threeSquaresUpgradeIsometry133,
    threeSquaresUpgradeIsometry134, threeSquaresUpgradeIsometry135,
    threeSquaresUpgradeIsometry136, threeSquaresUpgradeIsometry137,
    threeSquaresUpgradeIsometry138, threeSquaresUpgradeIsometry139,
    threeSquaresUpgradeIsometry140, threeSquaresUpgradeIsometry141,
    threeSquaresUpgradeIsometry142, threeSquaresUpgradeIsometry143,
    threeSquaresUpgradeIsometry144, threeSquaresUpgradeIsometry145,
    threeSquaresUpgradeIsometry146, threeSquaresUpgradeIsometry147,
    threeSquaresUpgradeIsometry148, threeSquaresUpgradeIsometry149,
    threeSquaresUpgradeIsometry150, threeSquaresUpgradeIsometry151,
    threeSquaresUpgradeIsometry152, threeSquaresUpgradeIsometry153,
    threeSquaresUpgradeIsometry154, threeSquaresUpgradeIsometry155,
    threeSquaresUpgradeIsometry156, threeSquaresUpgradeIsometry157,
    threeSquaresUpgradeIsometry158, threeSquaresUpgradeIsometry159,
    threeSquaresUpgradeIsometry160, threeSquaresUpgradeIsometry161,
    threeSquaresUpgradeIsometry162, threeSquaresUpgradeIsometry163,
    threeSquaresUpgradeIsometry164, threeSquaresUpgradeIsometry165,
    threeSquaresUpgradeIsometry166, threeSquaresUpgradeIsometry167,
    threeSquaresUpgradeIsometry168, threeSquaresUpgradeIsometry169,
    threeSquaresUpgradeIsometry170, threeSquaresUpgradeIsometry171,
    threeSquaresUpgradeIsometry172, threeSquaresUpgradeIsometry173,
    threeSquaresUpgradeIsometry174, threeSquaresUpgradeIsometry175,
    threeSquaresUpgradeIsometry176, threeSquaresUpgradeIsometry177,
    threeSquaresUpgradeIsometry178, threeSquaresUpgradeIsometry179,
    threeSquaresUpgradeIsometry180, threeSquaresUpgradeIsometry181,
    threeSquaresUpgradeIsometry182, threeSquaresUpgradeIsometry183,
    threeSquaresUpgradeIsometry184, threeSquaresUpgradeIsometry185,
    threeSquaresUpgradeIsometry186, threeSquaresUpgradeIsometry187,
    threeSquaresUpgradeIsometry188, threeSquaresUpgradeIsometry189,
    threeSquaresUpgradeIsometry190, threeSquaresUpgradeIsometry191,
    threeSquaresUpgradeIsometry192, threeSquaresUpgradeIsometry193,
    threeSquaresUpgradeIsometry194, threeSquaresUpgradeIsometry195,
    threeSquaresUpgradeIsometry196, threeSquaresUpgradeIsometry197,
    threeSquaresUpgradeIsometry198, threeSquaresUpgradeIsometry199,
    threeSquaresUpgradeIsometry200, threeSquaresUpgradeIsometry201,
    threeSquaresUpgradeIsometry202, threeSquaresUpgradeIsometry203,
    threeSquaresUpgradeIsometry204, threeSquaresUpgradeIsometry205,
    threeSquaresUpgradeIsometry206, threeSquaresUpgradeIsometry207,
    threeSquaresUpgradeIsometry208, threeSquaresUpgradeIsometry209,
    threeSquaresUpgradeIsometry210, threeSquaresUpgradeIsometry211,
    threeSquaresUpgradeIsometry212, threeSquaresUpgradeIsometry213,
    threeSquaresUpgradeIsometry214, threeSquaresUpgradeIsometry215,
    threeSquaresUpgradeIsometry216, threeSquaresUpgradeIsometry217,
    threeSquaresUpgradeIsometry218, threeSquaresUpgradeIsometry219,
    threeSquaresUpgradeIsometry220, threeSquaresUpgradeIsometry221,
    threeSquaresUpgradeIsometry222, threeSquaresUpgradeIsometry223,
    threeSquaresUpgradeIsometry224, threeSquaresUpgradeIsometry225,
    threeSquaresUpgradeIsometry226, threeSquaresUpgradeIsometry227,
    threeSquaresUpgradeIsometry228, threeSquaresUpgradeIsometry229,
    threeSquaresUpgradeIsometry230, threeSquaresUpgradeIsometry231,
    threeSquaresUpgradeIsometry232, threeSquaresUpgradeIsometry233,
    threeSquaresUpgradeIsometry234, threeSquaresUpgradeIsometry235,
    threeSquaresUpgradeIsometry236, threeSquaresUpgradeIsometry237,
    threeSquaresUpgradeIsometry238, threeSquaresUpgradeIsometry239,
    threeSquaresUpgradeIsometry240, threeSquaresUpgradeIsometry241,
    threeSquaresUpgradeIsometry242, threeSquaresUpgradeIsometry243,
    threeSquaresUpgradeIsometry244, threeSquaresUpgradeIsometry245,
    threeSquaresUpgradeIsometry246, threeSquaresUpgradeIsometry247,
    threeSquaresUpgradeIsometry248, threeSquaresUpgradeIsometry249,
    threeSquaresUpgradeIsometry250, threeSquaresUpgradeIsometry251,
    threeSquaresUpgradeIsometry252, threeSquaresUpgradeIsometry253,
    threeSquaresUpgradeIsometry254, threeSquaresUpgradeIsometry255,
    threeSquaresUpgradeIsometry256, threeSquaresUpgradeIsometry257,
    threeSquaresUpgradeIsometry258, threeSquaresUpgradeIsometry259,
    threeSquaresUpgradeIsometry260, threeSquaresUpgradeIsometry261,
    threeSquaresUpgradeIsometry262, threeSquaresUpgradeIsometry263,
    threeSquaresUpgradeIsometry264, threeSquaresUpgradeIsometry265,
    threeSquaresUpgradeIsometry266, threeSquaresUpgradeIsometry267,
    threeSquaresUpgradeIsometry268, threeSquaresUpgradeIsometry269,
    threeSquaresUpgradeIsometry270, threeSquaresUpgradeIsometry271,
    threeSquaresUpgradeIsometry272, threeSquaresUpgradeIsometry273,
    threeSquaresUpgradeIsometry274, threeSquaresUpgradeIsometry275,
    threeSquaresUpgradeIsometry276, threeSquaresUpgradeIsometry277,
    threeSquaresUpgradeIsometry278, threeSquaresUpgradeIsometry279,
    threeSquaresUpgradeIsometry280, threeSquaresUpgradeIsometry281,
    threeSquaresUpgradeIsometry282, threeSquaresUpgradeIsometry283,
    threeSquaresUpgradeIsometry284, threeSquaresUpgradeIsometry285,
    threeSquaresUpgradeIsometry286, threeSquaresUpgradeIsometry287,
    threeSquaresUpgradeIsometry288, threeSquaresUpgradeIsometry289,
    threeSquaresUpgradeIsometry290, threeSquaresUpgradeIsometry291,
    threeSquaresUpgradeIsometry292, threeSquaresUpgradeIsometry293,
    threeSquaresUpgradeIsometry294, threeSquaresUpgradeIsometry295,
    threeSquaresUpgradeIsometry296, threeSquaresUpgradeIsometry297,
    threeSquaresUpgradeIsometry298, threeSquaresUpgradeIsometry299,
    threeSquaresUpgradeIsometry300, threeSquaresUpgradeIsometry301,
    threeSquaresUpgradeIsometry302, threeSquaresUpgradeIsometry303,
    threeSquaresUpgradeIsometry304, threeSquaresUpgradeIsometry305,
    threeSquaresUpgradeIsometry306, threeSquaresUpgradeIsometry307,
    threeSquaresUpgradeIsometry308, threeSquaresUpgradeIsometry309]

/-- Chunk 1 of the table `threeSquaresUpgradeIsometries`. -/
def threeSquaresUpgradeIsometriesChunk1 : List ThreeSquaresUpgradeIsometryCertificate :=
  [threeSquaresUpgradeIsometry310, threeSquaresUpgradeIsometry311,
    threeSquaresUpgradeIsometry312, threeSquaresUpgradeIsometry313,
    threeSquaresUpgradeIsometry314, threeSquaresUpgradeIsometry315,
    threeSquaresUpgradeIsometry316, threeSquaresUpgradeIsometry317,
    threeSquaresUpgradeIsometry318, threeSquaresUpgradeIsometry319,
    threeSquaresUpgradeIsometry320, threeSquaresUpgradeIsometry321,
    threeSquaresUpgradeIsometry322, threeSquaresUpgradeIsometry323,
    threeSquaresUpgradeIsometry324, threeSquaresUpgradeIsometry325,
    threeSquaresUpgradeIsometry326, threeSquaresUpgradeIsometry327,
    threeSquaresUpgradeIsometry328, threeSquaresUpgradeIsometry329,
    threeSquaresUpgradeIsometry330, threeSquaresUpgradeIsometry331,
    threeSquaresUpgradeIsometry332, threeSquaresUpgradeIsometry333,
    threeSquaresUpgradeIsometry334, threeSquaresUpgradeIsometry335,
    threeSquaresUpgradeIsometry336, threeSquaresUpgradeIsometry337,
    threeSquaresUpgradeIsometry338, threeSquaresUpgradeIsometry339,
    threeSquaresUpgradeIsometry340, threeSquaresUpgradeIsometry341,
    threeSquaresUpgradeIsometry342, threeSquaresUpgradeIsometry343,
    threeSquaresUpgradeIsometry344, threeSquaresUpgradeIsometry345,
    threeSquaresUpgradeIsometry346, threeSquaresUpgradeIsometry347,
    threeSquaresUpgradeIsometry348, threeSquaresUpgradeIsometry349,
    threeSquaresUpgradeIsometry350, threeSquaresUpgradeIsometry351,
    threeSquaresUpgradeIsometry352, threeSquaresUpgradeIsometry353,
    threeSquaresUpgradeIsometry354, threeSquaresUpgradeIsometry355,
    threeSquaresUpgradeIsometry356, threeSquaresUpgradeIsometry357,
    threeSquaresUpgradeIsometry358, threeSquaresUpgradeIsometry359,
    threeSquaresUpgradeIsometry360, threeSquaresUpgradeIsometry361,
    threeSquaresUpgradeIsometry362, threeSquaresUpgradeIsometry363,
    threeSquaresUpgradeIsometry364, threeSquaresUpgradeIsometry365,
    threeSquaresUpgradeIsometry366, threeSquaresUpgradeIsometry367,
    threeSquaresUpgradeIsometry368, threeSquaresUpgradeIsometry369,
    threeSquaresUpgradeIsometry370, threeSquaresUpgradeIsometry371,
    threeSquaresUpgradeIsometry372, threeSquaresUpgradeIsometry373,
    threeSquaresUpgradeIsometry374, threeSquaresUpgradeIsometry375,
    threeSquaresUpgradeIsometry376, threeSquaresUpgradeIsometry377,
    threeSquaresUpgradeIsometry378, threeSquaresUpgradeIsometry379,
    threeSquaresUpgradeIsometry380, threeSquaresUpgradeIsometry381,
    threeSquaresUpgradeIsometry382, threeSquaresUpgradeIsometry383,
    threeSquaresUpgradeIsometry384, threeSquaresUpgradeIsometry385,
    threeSquaresUpgradeIsometry386, threeSquaresUpgradeIsometry387,
    threeSquaresUpgradeIsometry388, threeSquaresUpgradeIsometry389,
    threeSquaresUpgradeIsometry390, threeSquaresUpgradeIsometry391,
    threeSquaresUpgradeIsometry392, threeSquaresUpgradeIsometry393,
    threeSquaresUpgradeIsometry394, threeSquaresUpgradeIsometry395,
    threeSquaresUpgradeIsometry396, threeSquaresUpgradeIsometry397,
    threeSquaresUpgradeIsometry398, threeSquaresUpgradeIsometry399,
    threeSquaresUpgradeIsometry400, threeSquaresUpgradeIsometry401,
    threeSquaresUpgradeIsometry402, threeSquaresUpgradeIsometry403,
    threeSquaresUpgradeIsometry404, threeSquaresUpgradeIsometry405,
    threeSquaresUpgradeIsometry406, threeSquaresUpgradeIsometry407,
    threeSquaresUpgradeIsometry408, threeSquaresUpgradeIsometry409,
    threeSquaresUpgradeIsometry410, threeSquaresUpgradeIsometry411,
    threeSquaresUpgradeIsometry412, threeSquaresUpgradeIsometry413,
    threeSquaresUpgradeIsometry414, threeSquaresUpgradeIsometry415,
    threeSquaresUpgradeIsometry416, threeSquaresUpgradeIsometry417,
    threeSquaresUpgradeIsometry418, threeSquaresUpgradeIsometry419,
    threeSquaresUpgradeIsometry420, threeSquaresUpgradeIsometry421,
    threeSquaresUpgradeIsometry422, threeSquaresUpgradeIsometry423,
    threeSquaresUpgradeIsometry424, threeSquaresUpgradeIsometry425,
    threeSquaresUpgradeIsometry426, threeSquaresUpgradeIsometry427,
    threeSquaresUpgradeIsometry428, threeSquaresUpgradeIsometry429,
    threeSquaresUpgradeIsometry430, threeSquaresUpgradeIsometry431,
    threeSquaresUpgradeIsometry432, threeSquaresUpgradeIsometry433,
    threeSquaresUpgradeIsometry434, threeSquaresUpgradeIsometry435,
    threeSquaresUpgradeIsometry436, threeSquaresUpgradeIsometry437,
    threeSquaresUpgradeIsometry438, threeSquaresUpgradeIsometry439,
    threeSquaresUpgradeIsometry440, threeSquaresUpgradeIsometry441,
    threeSquaresUpgradeIsometry442, threeSquaresUpgradeIsometry443,
    threeSquaresUpgradeIsometry444, threeSquaresUpgradeIsometry445,
    threeSquaresUpgradeIsometry446, threeSquaresUpgradeIsometry447,
    threeSquaresUpgradeIsometry448, threeSquaresUpgradeIsometry449,
    threeSquaresUpgradeIsometry450, threeSquaresUpgradeIsometry451,
    threeSquaresUpgradeIsometry452, threeSquaresUpgradeIsometry453,
    threeSquaresUpgradeIsometry454, threeSquaresUpgradeIsometry455,
    threeSquaresUpgradeIsometry456, threeSquaresUpgradeIsometry457,
    threeSquaresUpgradeIsometry458, threeSquaresUpgradeIsometry459,
    threeSquaresUpgradeIsometry460, threeSquaresUpgradeIsometry461,
    threeSquaresUpgradeIsometry462, threeSquaresUpgradeIsometry463,
    threeSquaresUpgradeIsometry464, threeSquaresUpgradeIsometry465,
    threeSquaresUpgradeIsometry466, threeSquaresUpgradeIsometry467,
    threeSquaresUpgradeIsometry468, threeSquaresUpgradeIsometry469,
    threeSquaresUpgradeIsometry470, threeSquaresUpgradeIsometry471,
    threeSquaresUpgradeIsometry472, threeSquaresUpgradeIsometry473,
    threeSquaresUpgradeIsometry474, threeSquaresUpgradeIsometry475,
    threeSquaresUpgradeIsometry476, threeSquaresUpgradeIsometry477,
    threeSquaresUpgradeIsometry478, threeSquaresUpgradeIsometry479,
    threeSquaresUpgradeIsometry480, threeSquaresUpgradeIsometry481,
    threeSquaresUpgradeIsometry482, threeSquaresUpgradeIsometry483,
    threeSquaresUpgradeIsometry484, threeSquaresUpgradeIsometry485,
    threeSquaresUpgradeIsometry486, threeSquaresUpgradeIsometry487,
    threeSquaresUpgradeIsometry488, threeSquaresUpgradeIsometry489,
    threeSquaresUpgradeIsometry490, threeSquaresUpgradeIsometry491,
    threeSquaresUpgradeIsometry492, threeSquaresUpgradeIsometry493,
    threeSquaresUpgradeIsometry494, threeSquaresUpgradeIsometry495,
    threeSquaresUpgradeIsometry496, threeSquaresUpgradeIsometry497,
    threeSquaresUpgradeIsometry498, threeSquaresUpgradeIsometry499,
    threeSquaresUpgradeIsometry500, threeSquaresUpgradeIsometry501,
    threeSquaresUpgradeIsometry502, threeSquaresUpgradeIsometry503,
    threeSquaresUpgradeIsometry504, threeSquaresUpgradeIsometry505,
    threeSquaresUpgradeIsometry506, threeSquaresUpgradeIsometry507,
    threeSquaresUpgradeIsometry508, threeSquaresUpgradeIsometry509,
    threeSquaresUpgradeIsometry510, threeSquaresUpgradeIsometry511,
    threeSquaresUpgradeIsometry512, threeSquaresUpgradeIsometry513,
    threeSquaresUpgradeIsometry514, threeSquaresUpgradeIsometry515,
    threeSquaresUpgradeIsometry516, threeSquaresUpgradeIsometry517,
    threeSquaresUpgradeIsometry518, threeSquaresUpgradeIsometry519,
    threeSquaresUpgradeIsometry520, threeSquaresUpgradeIsometry521,
    threeSquaresUpgradeIsometry522, threeSquaresUpgradeIsometry523,
    threeSquaresUpgradeIsometry524, threeSquaresUpgradeIsometry525,
    threeSquaresUpgradeIsometry526, threeSquaresUpgradeIsometry527,
    threeSquaresUpgradeIsometry528, threeSquaresUpgradeIsometry529,
    threeSquaresUpgradeIsometry530, threeSquaresUpgradeIsometry531,
    threeSquaresUpgradeIsometry532, threeSquaresUpgradeIsometry533,
    threeSquaresUpgradeIsometry534, threeSquaresUpgradeIsometry535,
    threeSquaresUpgradeIsometry536, threeSquaresUpgradeIsometry537,
    threeSquaresUpgradeIsometry538, threeSquaresUpgradeIsometry539,
    threeSquaresUpgradeIsometry540, threeSquaresUpgradeIsometry541,
    threeSquaresUpgradeIsometry542, threeSquaresUpgradeIsometry543,
    threeSquaresUpgradeIsometry544, threeSquaresUpgradeIsometry545,
    threeSquaresUpgradeIsometry546, threeSquaresUpgradeIsometry547,
    threeSquaresUpgradeIsometry548, threeSquaresUpgradeIsometry549,
    threeSquaresUpgradeIsometry550, threeSquaresUpgradeIsometry551,
    threeSquaresUpgradeIsometry552, threeSquaresUpgradeIsometry553,
    threeSquaresUpgradeIsometry554, threeSquaresUpgradeIsometry555,
    threeSquaresUpgradeIsometry556, threeSquaresUpgradeIsometry557,
    threeSquaresUpgradeIsometry558, threeSquaresUpgradeIsometry559,
    threeSquaresUpgradeIsometry560, threeSquaresUpgradeIsometry561,
    threeSquaresUpgradeIsometry562, threeSquaresUpgradeIsometry563,
    threeSquaresUpgradeIsometry564, threeSquaresUpgradeIsometry565,
    threeSquaresUpgradeIsometry566, threeSquaresUpgradeIsometry567,
    threeSquaresUpgradeIsometry568, threeSquaresUpgradeIsometry569,
    threeSquaresUpgradeIsometry570, threeSquaresUpgradeIsometry571,
    threeSquaresUpgradeIsometry572, threeSquaresUpgradeIsometry573,
    threeSquaresUpgradeIsometry574, threeSquaresUpgradeIsometry575,
    threeSquaresUpgradeIsometry576, threeSquaresUpgradeIsometry577,
    threeSquaresUpgradeIsometry578, threeSquaresUpgradeIsometry579,
    threeSquaresUpgradeIsometry580, threeSquaresUpgradeIsometry581,
    threeSquaresUpgradeIsometry582, threeSquaresUpgradeIsometry583,
    threeSquaresUpgradeIsometry584, threeSquaresUpgradeIsometry585,
    threeSquaresUpgradeIsometry586, threeSquaresUpgradeIsometry587,
    threeSquaresUpgradeIsometry588, threeSquaresUpgradeIsometry589,
    threeSquaresUpgradeIsometry590, threeSquaresUpgradeIsometry591,
    threeSquaresUpgradeIsometry592, threeSquaresUpgradeIsometry593,
    threeSquaresUpgradeIsometry594, threeSquaresUpgradeIsometry595,
    threeSquaresUpgradeIsometry596, threeSquaresUpgradeIsometry597,
    threeSquaresUpgradeIsometry598, threeSquaresUpgradeIsometry599,
    threeSquaresUpgradeIsometry600, threeSquaresUpgradeIsometry601,
    threeSquaresUpgradeIsometry602, threeSquaresUpgradeIsometry603,
    threeSquaresUpgradeIsometry604, threeSquaresUpgradeIsometry605,
    threeSquaresUpgradeIsometry606, threeSquaresUpgradeIsometry607,
    threeSquaresUpgradeIsometry608, threeSquaresUpgradeIsometry609,
    threeSquaresUpgradeIsometry610, threeSquaresUpgradeIsometry611,
    threeSquaresUpgradeIsometry612, threeSquaresUpgradeIsometry613,
    threeSquaresUpgradeIsometry614, threeSquaresUpgradeIsometry615,
    threeSquaresUpgradeIsometry616, threeSquaresUpgradeIsometry617,
    threeSquaresUpgradeIsometry618]

/-- The three squares upgrade isometries data used in the quadratic-form certificates. -/
def threeSquaresUpgradeIsometries : List ThreeSquaresUpgradeIsometryCertificate :=
  threeSquaresUpgradeIsometriesChunk0 ++ threeSquaresUpgradeIsometriesChunk1

/-- The signed-permutation certificates cover every positive code in the coefficient box.
-/
private def threeSquaresUpgradeIndex (code : ThreeSquaresUpgradeCode) : ℕ :=
  (code.1.val * 11 + code.2.1.val) * 11 + code.2.2.val

private theorem threeSquaresUpgradeIndex_injective :
    Function.Injective threeSquaresUpgradeIndex := by
  rintro ⟨first, second, third⟩ ⟨first', second', third'⟩ equal
  change (first.val * 11 + second.val) * 11 + third.val =
    (first'.val * 11 + second'.val) * 11 + third'.val at equal
  have thirdEqual : third = third' := Fin.ext (by omega)
  have secondEqual : second = second' := Fin.ext (by omega)
  have firstEqual : first = first' := Fin.ext (by omega)
  rw [firstEqual, secondEqual, thirdEqual]

private def threeSquaresUpgradeIsometriesMask : ℕ :=
  freelyPackedNat%[
    0x7,
    0xe01c000000000000000000e03e0fe1fc3f83e038000000000381fc3f8ff9ff,
    0x3fe3f87f0380000003e0fe3fe7fcff9ff3fe3f83e0000703f8ff9ff7fffffffd,
    0xff3fe3f81c0381fc7fcffbfffffffeff9ff1fc0e01c0fe3fe7fdffffffff7fcf,
    0xf8fe0700003e0fe3fe7fcff9ff3fe3f83e0000000e07f0fe3fe7fcff8fe1fc0e,
    0xe03e0fe1fc3f83e038000000000000000001c03807000000000000]

private theorem threeSquaresUpgradeIsometriesMask_eq :
    tableMask threeSquaresUpgradeIndex (threeSquaresUpgradeIsometries.map (·.target)) =
      threeSquaresUpgradeIsometriesMask := by decide +kernel

private theorem threeSquaresUpgradeIsometriesMask_valid :
    ∀ code : ThreeSquaresUpgradeCode, ThreeSquaresUpgradeValid code →
      threeSquaresUpgradeIsometriesMask.testBit (threeSquaresUpgradeIndex code) = true := by
  rintro ⟨first, second, third⟩
  fin_cases first <;> revert second third <;> decide +kernel

theorem threeSquaresUpgradeIsometries_cover :
    ∀ c : ThreeSquaresUpgradeCode,
      ThreeSquaresUpgradeValid c → c ∈ threeSquaresUpgradeIsometries.map (·.target) :=
  by
  intro code valid
  apply (tableMask_testBit_eq_true threeSquaresUpgradeIndex_injective _ _).mp
  rw [threeSquaresUpgradeIsometriesMask_eq]
  exact threeSquaresUpgradeIsometriesMask_valid code valid

/-- All positive truant-seven upgrades of this particular three-square seed are universal.
-/
theorem threeSquaresUpgrade_universal (c : ThreeSquaresUpgradeCode)
    (hc : ThreeSquaresUpgradeValid c) : Universal (threeSquaresUpgradeForm c) :=
  by
  obtain ⟨C, _, hC⟩ := List.mem_map.mp (threeSquaresUpgradeIsometries_cover c hc)
  rw [← hC]
  exact C.universal

end Freely290
