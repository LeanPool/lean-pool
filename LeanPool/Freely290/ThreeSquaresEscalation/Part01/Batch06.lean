/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch05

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

/-- The three squares upgrade isometry 278 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry278 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 4)
  representative := 8
  change := threeSquaresUpgradeIsometry278Change
  checked := threeSquaresUpgradeIsometry278_checked

/-- The integral matrix for the three squares upgrade isometry 279 change computation. -/
def threeSquaresUpgradeIsometry279Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry279_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (5, 2, 5)) threeSquaresUpgradeIsometry279Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 279 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry279 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 5)
  representative := 3
  change := threeSquaresUpgradeIsometry279Change
  checked := threeSquaresUpgradeIsometry279_checked

/-- The integral matrix for the three squares upgrade isometry 280 change computation. -/
def threeSquaresUpgradeIsometry280Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry280_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 2, 6)) threeSquaresUpgradeIsometry280Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 280 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry280 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 6)
  representative := 8
  change := threeSquaresUpgradeIsometry280Change
  checked := threeSquaresUpgradeIsometry280_checked

/-- The integral matrix for the three squares upgrade isometry 281 change computation. -/
def threeSquaresUpgradeIsometry281Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry281_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 2, 7)) threeSquaresUpgradeIsometry281Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 281 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry281 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 7)
  representative := 12
  change := threeSquaresUpgradeIsometry281Change
  checked := threeSquaresUpgradeIsometry281_checked

/-- The integral matrix for the three squares upgrade isometry 282 change computation. -/
def threeSquaresUpgradeIsometry282Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry282_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (5, 2, 8)) threeSquaresUpgradeIsometry282Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 282 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry282 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 8)
  representative := 14
  change := threeSquaresUpgradeIsometry282Change
  checked := threeSquaresUpgradeIsometry282_checked

/-- The integral matrix for the three squares upgrade isometry 283 change computation. -/
def threeSquaresUpgradeIsometry283Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry283_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 2, 9)) threeSquaresUpgradeIsometry283Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 283 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry283 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 9)
  representative := 15
  change := threeSquaresUpgradeIsometry283Change
  checked := threeSquaresUpgradeIsometry283_checked

/-- The integral matrix for the three squares upgrade isometry 284 change computation. -/
def threeSquaresUpgradeIsometry284Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry284_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 3, 1)) threeSquaresUpgradeIsometry284Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 284 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry284 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 1)
  representative := 13
  change := threeSquaresUpgradeIsometry284Change
  checked := threeSquaresUpgradeIsometry284_checked

/-- The integral matrix for the three squares upgrade isometry 285 change computation. -/
def threeSquaresUpgradeIsometry285Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry285_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 3, 2)) threeSquaresUpgradeIsometry285Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 285 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry285 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 2)
  representative := 12
  change := threeSquaresUpgradeIsometry285Change
  checked := threeSquaresUpgradeIsometry285_checked

/-- The integral matrix for the three squares upgrade isometry 286 change computation. -/
def threeSquaresUpgradeIsometry286Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry286_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (5, 3, 3)) threeSquaresUpgradeIsometry286Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 286 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry286 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 3)
  representative := 11
  change := threeSquaresUpgradeIsometry286Change
  checked := threeSquaresUpgradeIsometry286_checked

/-- The integral matrix for the three squares upgrade isometry 287 change computation. -/
def threeSquaresUpgradeIsometry287Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry287_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 3, 4)) threeSquaresUpgradeIsometry287Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 287 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry287 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 4)
  representative := 7
  change := threeSquaresUpgradeIsometry287Change
  checked := threeSquaresUpgradeIsometry287_checked

/-- The integral matrix for the three squares upgrade isometry 288 change computation. -/
def threeSquaresUpgradeIsometry288Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry288_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (5, 3, 5)) threeSquaresUpgradeIsometry288Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 288 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry288 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 5)
  representative := 2
  change := threeSquaresUpgradeIsometry288Change
  checked := threeSquaresUpgradeIsometry288_checked

/-- The integral matrix for the three squares upgrade isometry 289 change computation. -/
def threeSquaresUpgradeIsometry289Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry289_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 3, 6)) threeSquaresUpgradeIsometry289Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 289 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry289 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 6)
  representative := 7
  change := threeSquaresUpgradeIsometry289Change
  checked := threeSquaresUpgradeIsometry289_checked

/-- The integral matrix for the three squares upgrade isometry 290 change computation. -/
def threeSquaresUpgradeIsometry290Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry290_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (5, 3, 7)) threeSquaresUpgradeIsometry290Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 290 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry290 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 7)
  representative := 11
  change := threeSquaresUpgradeIsometry290Change
  checked := threeSquaresUpgradeIsometry290_checked

/-- The integral matrix for the three squares upgrade isometry 291 change computation. -/
def threeSquaresUpgradeIsometry291Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry291_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 3, 8)) threeSquaresUpgradeIsometry291Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 291 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry291 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 8)
  representative := 12
  change := threeSquaresUpgradeIsometry291Change
  checked := threeSquaresUpgradeIsometry291_checked

/-- The integral matrix for the three squares upgrade isometry 292 change computation. -/
def threeSquaresUpgradeIsometry292Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry292_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 3, 9)) threeSquaresUpgradeIsometry292Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 292 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry292 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 3, 9)
  representative := 13
  change := threeSquaresUpgradeIsometry292Change
  checked := threeSquaresUpgradeIsometry292_checked

/-- The integral matrix for the three squares upgrade isometry 293 change computation. -/
def threeSquaresUpgradeIsometry293Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry293_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 4, 0)) threeSquaresUpgradeIsometry293Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 293 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry293 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 0)
  representative := 10
  change := threeSquaresUpgradeIsometry293Change
  checked := threeSquaresUpgradeIsometry293_checked

/-- The integral matrix for the three squares upgrade isometry 294 change computation. -/
def threeSquaresUpgradeIsometry294Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry294_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 4, 1)) threeSquaresUpgradeIsometry294Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 294 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry294 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 1)
  representative := 9
  change := threeSquaresUpgradeIsometry294Change
  checked := threeSquaresUpgradeIsometry294_checked

/-- The integral matrix for the three squares upgrade isometry 295 change computation. -/
def threeSquaresUpgradeIsometry295Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry295_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 4, 2)) threeSquaresUpgradeIsometry295Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 295 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry295 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 2)
  representative := 8
  change := threeSquaresUpgradeIsometry295Change
  checked := threeSquaresUpgradeIsometry295_checked

/-- The integral matrix for the three squares upgrade isometry 296 change computation. -/
def threeSquaresUpgradeIsometry296Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry296_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 4, 3)) threeSquaresUpgradeIsometry296Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 296 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry296 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 3)
  representative := 7
  change := threeSquaresUpgradeIsometry296Change
  checked := threeSquaresUpgradeIsometry296_checked

/-- The integral matrix for the three squares upgrade isometry 297 change computation. -/
def threeSquaresUpgradeIsometry297Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry297_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (5, 4, 4)) threeSquaresUpgradeIsometry297Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 297 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry297 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 4)
  representative := 6
  change := threeSquaresUpgradeIsometry297Change
  checked := threeSquaresUpgradeIsometry297_checked

/-- The integral matrix for the three squares upgrade isometry 298 change computation. -/
def threeSquaresUpgradeIsometry298Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry298_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (5, 4, 5)) threeSquaresUpgradeIsometry298Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 298 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry298 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 5)
  representative := 1
  change := threeSquaresUpgradeIsometry298Change
  checked := threeSquaresUpgradeIsometry298_checked

/-- The integral matrix for the three squares upgrade isometry 299 change computation. -/
def threeSquaresUpgradeIsometry299Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry299_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (5, 4, 6)) threeSquaresUpgradeIsometry299Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 299 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry299 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 6)
  representative := 6
  change := threeSquaresUpgradeIsometry299Change
  checked := threeSquaresUpgradeIsometry299_checked

/-- The integral matrix for the three squares upgrade isometry 300 change computation. -/
def threeSquaresUpgradeIsometry300Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry300_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 4, 7)) threeSquaresUpgradeIsometry300Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 300 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry300 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 7)
  representative := 7
  change := threeSquaresUpgradeIsometry300Change
  checked := threeSquaresUpgradeIsometry300_checked

/-- The integral matrix for the three squares upgrade isometry 301 change computation. -/
def threeSquaresUpgradeIsometry301Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry301_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 4, 8)) threeSquaresUpgradeIsometry301Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 301 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry301 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 8)
  representative := 8
  change := threeSquaresUpgradeIsometry301Change
  checked := threeSquaresUpgradeIsometry301_checked

/-- The integral matrix for the three squares upgrade isometry 302 change computation. -/
def threeSquaresUpgradeIsometry302Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry302_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 4, 9)) threeSquaresUpgradeIsometry302Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 302 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry302 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 9)
  representative := 9
  change := threeSquaresUpgradeIsometry302Change
  checked := threeSquaresUpgradeIsometry302_checked

/-- The integral matrix for the three squares upgrade isometry 303 change computation. -/
def threeSquaresUpgradeIsometry303Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry303_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 4, 10)) threeSquaresUpgradeIsometry303Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 303 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry303 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 4, 10)
  representative := 10
  change := threeSquaresUpgradeIsometry303Change
  checked := threeSquaresUpgradeIsometry303_checked

/-- The integral matrix for the three squares upgrade isometry 304 change computation. -/
def threeSquaresUpgradeIsometry304Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry304_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (5, 5, 0)) threeSquaresUpgradeIsometry304Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 304 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry304 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 0)
  representative := 5
  change := threeSquaresUpgradeIsometry304Change
  checked := threeSquaresUpgradeIsometry304_checked

/-- The integral matrix for the three squares upgrade isometry 305 change computation. -/
def threeSquaresUpgradeIsometry305Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry305_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (5, 5, 1)) threeSquaresUpgradeIsometry305Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 305 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry305 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 1)
  representative := 4
  change := threeSquaresUpgradeIsometry305Change
  checked := threeSquaresUpgradeIsometry305_checked

/-- The integral matrix for the three squares upgrade isometry 306 change computation. -/
def threeSquaresUpgradeIsometry306Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry306_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (5, 5, 2)) threeSquaresUpgradeIsometry306Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 306 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry306 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 2)
  representative := 3
  change := threeSquaresUpgradeIsometry306Change
  checked := threeSquaresUpgradeIsometry306_checked

/-- The integral matrix for the three squares upgrade isometry 307 change computation. -/
def threeSquaresUpgradeIsometry307Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry307_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (5, 5, 3)) threeSquaresUpgradeIsometry307Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 307 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry307 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 3)
  representative := 2
  change := threeSquaresUpgradeIsometry307Change
  checked := threeSquaresUpgradeIsometry307_checked

/-- The integral matrix for the three squares upgrade isometry 308 change computation. -/
def threeSquaresUpgradeIsometry308Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry308_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (5, 5, 4)) threeSquaresUpgradeIsometry308Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 308 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry308 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 4)
  representative := 1
  change := threeSquaresUpgradeIsometry308Change
  checked := threeSquaresUpgradeIsometry308_checked

/-- The integral matrix for the three squares upgrade isometry 309 change computation. -/
def threeSquaresUpgradeIsometry309Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry309_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 0).code)
        (threeSquaresUpgradeMatrix (5, 5, 5)) threeSquaresUpgradeIsometry309Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 309 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry309 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 5)
  representative := 0
  change := threeSquaresUpgradeIsometry309Change
  checked := threeSquaresUpgradeIsometry309_checked

/-- The integral matrix for the three squares upgrade isometry 310 change computation. -/
def threeSquaresUpgradeIsometry310Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry310_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (5, 5, 6)) threeSquaresUpgradeIsometry310Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 310 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry310 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 6)
  representative := 1
  change := threeSquaresUpgradeIsometry310Change
  checked := threeSquaresUpgradeIsometry310_checked

/-- The integral matrix for the three squares upgrade isometry 311 change computation. -/
def threeSquaresUpgradeIsometry311Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry311_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (5, 5, 7)) threeSquaresUpgradeIsometry311Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 311 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry311 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 7)
  representative := 2
  change := threeSquaresUpgradeIsometry311Change
  checked := threeSquaresUpgradeIsometry311_checked

/-- The integral matrix for the three squares upgrade isometry 312 change computation. -/
def threeSquaresUpgradeIsometry312Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry312_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (5, 5, 8)) threeSquaresUpgradeIsometry312Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 312 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry312 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 8)
  representative := 3
  change := threeSquaresUpgradeIsometry312Change
  checked := threeSquaresUpgradeIsometry312_checked

/-- The integral matrix for the three squares upgrade isometry 313 change computation. -/
def threeSquaresUpgradeIsometry313Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry313_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (5, 5, 9)) threeSquaresUpgradeIsometry313Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 313 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry313 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 9)
  representative := 4
  change := threeSquaresUpgradeIsometry313Change
  checked := threeSquaresUpgradeIsometry313_checked

/-- The integral matrix for the three squares upgrade isometry 314 change computation. -/
def threeSquaresUpgradeIsometry314Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry314_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (5, 5, 10)) threeSquaresUpgradeIsometry314Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 314 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry314 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 5, 10)
  representative := 5
  change := threeSquaresUpgradeIsometry314Change
  checked := threeSquaresUpgradeIsometry314_checked

/-- The integral matrix for the three squares upgrade isometry 315 change computation. -/
def threeSquaresUpgradeIsometry315Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry315_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 6, 0)) threeSquaresUpgradeIsometry315Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 315 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry315 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 0)
  representative := 10
  change := threeSquaresUpgradeIsometry315Change
  checked := threeSquaresUpgradeIsometry315_checked

/-- The integral matrix for the three squares upgrade isometry 316 change computation. -/
def threeSquaresUpgradeIsometry316Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry316_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 6, 1)) threeSquaresUpgradeIsometry316Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 316 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry316 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 1)
  representative := 9
  change := threeSquaresUpgradeIsometry316Change
  checked := threeSquaresUpgradeIsometry316_checked

/-- The integral matrix for the three squares upgrade isometry 317 change computation. -/
def threeSquaresUpgradeIsometry317Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry317_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 6, 2)) threeSquaresUpgradeIsometry317Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 317 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry317 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 2)
  representative := 8
  change := threeSquaresUpgradeIsometry317Change
  checked := threeSquaresUpgradeIsometry317_checked

/-- The integral matrix for the three squares upgrade isometry 318 change computation. -/
def threeSquaresUpgradeIsometry318Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry318_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 6, 3)) threeSquaresUpgradeIsometry318Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 318 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry318 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 3)
  representative := 7
  change := threeSquaresUpgradeIsometry318Change
  checked := threeSquaresUpgradeIsometry318_checked

/-- The integral matrix for the three squares upgrade isometry 319 change computation. -/
def threeSquaresUpgradeIsometry319Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry319_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (5, 6, 4)) threeSquaresUpgradeIsometry319Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 319 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry319 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 4)
  representative := 6
  change := threeSquaresUpgradeIsometry319Change
  checked := threeSquaresUpgradeIsometry319_checked

/-- The integral matrix for the three squares upgrade isometry 320 change computation. -/
def threeSquaresUpgradeIsometry320Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry320_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (5, 6, 5)) threeSquaresUpgradeIsometry320Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 320 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry320 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 5)
  representative := 1
  change := threeSquaresUpgradeIsometry320Change
  checked := threeSquaresUpgradeIsometry320_checked

/-- The integral matrix for the three squares upgrade isometry 321 change computation. -/
def threeSquaresUpgradeIsometry321Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry321_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (5, 6, 6)) threeSquaresUpgradeIsometry321Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 321 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry321 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 6)
  representative := 6
  change := threeSquaresUpgradeIsometry321Change
  checked := threeSquaresUpgradeIsometry321_checked

/-- The integral matrix for the three squares upgrade isometry 322 change computation. -/
def threeSquaresUpgradeIsometry322Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry322_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 6, 7)) threeSquaresUpgradeIsometry322Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 322 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry322 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 7)
  representative := 7
  change := threeSquaresUpgradeIsometry322Change
  checked := threeSquaresUpgradeIsometry322_checked

/-- The integral matrix for the three squares upgrade isometry 323 change computation. -/
def threeSquaresUpgradeIsometry323Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry323_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 6, 8)) threeSquaresUpgradeIsometry323Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 323 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry323 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 8)
  representative := 8
  change := threeSquaresUpgradeIsometry323Change
  checked := threeSquaresUpgradeIsometry323_checked

/-- The integral matrix for the three squares upgrade isometry 324 change computation. -/
def threeSquaresUpgradeIsometry324Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry324_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 6, 9)) threeSquaresUpgradeIsometry324Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 324 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry324 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 9)
  representative := 9
  change := threeSquaresUpgradeIsometry324Change
  checked := threeSquaresUpgradeIsometry324_checked

/-- The integral matrix for the three squares upgrade isometry 325 change computation. -/
def threeSquaresUpgradeIsometry325Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry325_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 6, 10)) threeSquaresUpgradeIsometry325Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 325 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry325 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 6, 10)
  representative := 10
  change := threeSquaresUpgradeIsometry325Change
  checked := threeSquaresUpgradeIsometry325_checked

/-- The integral matrix for the three squares upgrade isometry 326 change computation. -/
def threeSquaresUpgradeIsometry326Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry326_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 7, 1)) threeSquaresUpgradeIsometry326Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 326 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry326 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 1)
  representative := 13
  change := threeSquaresUpgradeIsometry326Change
  checked := threeSquaresUpgradeIsometry326_checked

/-- The integral matrix for the three squares upgrade isometry 327 change computation. -/
def threeSquaresUpgradeIsometry327Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry327_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 7, 2)) threeSquaresUpgradeIsometry327Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 327 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry327 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 2)
  representative := 12
  change := threeSquaresUpgradeIsometry327Change
  checked := threeSquaresUpgradeIsometry327_checked

/-- The integral matrix for the three squares upgrade isometry 328 change computation. -/
def threeSquaresUpgradeIsometry328Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry328_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (5, 7, 3)) threeSquaresUpgradeIsometry328Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 328 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry328 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 3)
  representative := 11
  change := threeSquaresUpgradeIsometry328Change
  checked := threeSquaresUpgradeIsometry328_checked

/-- The integral matrix for the three squares upgrade isometry 329 change computation. -/
def threeSquaresUpgradeIsometry329Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry329_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 7, 4)) threeSquaresUpgradeIsometry329Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 329 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry329 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 4)
  representative := 7
  change := threeSquaresUpgradeIsometry329Change
  checked := threeSquaresUpgradeIsometry329_checked

/-- The integral matrix for the three squares upgrade isometry 330 change computation. -/
def threeSquaresUpgradeIsometry330Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry330_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (5, 7, 5)) threeSquaresUpgradeIsometry330Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 330 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry330 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 5)
  representative := 2
  change := threeSquaresUpgradeIsometry330Change
  checked := threeSquaresUpgradeIsometry330_checked

/-- The integral matrix for the three squares upgrade isometry 331 change computation. -/
def threeSquaresUpgradeIsometry331Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry331_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (5, 7, 6)) threeSquaresUpgradeIsometry331Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 331 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry331 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 6)
  representative := 7
  change := threeSquaresUpgradeIsometry331Change
  checked := threeSquaresUpgradeIsometry331_checked

/-- The integral matrix for the three squares upgrade isometry 332 change computation. -/
def threeSquaresUpgradeIsometry332Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry332_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (5, 7, 7)) threeSquaresUpgradeIsometry332Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 332 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry332 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 7)
  representative := 11
  change := threeSquaresUpgradeIsometry332Change
  checked := threeSquaresUpgradeIsometry332_checked

/-- The integral matrix for the three squares upgrade isometry 333 change computation. -/
def threeSquaresUpgradeIsometry333Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry333_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 7, 8)) threeSquaresUpgradeIsometry333Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 333 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry333 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 8)
  representative := 12
  change := threeSquaresUpgradeIsometry333Change
  checked := threeSquaresUpgradeIsometry333_checked

/-- The integral matrix for the three squares upgrade isometry 334 change computation. -/
def threeSquaresUpgradeIsometry334Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry334_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 7, 9)) threeSquaresUpgradeIsometry334Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 334 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry334 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 7, 9)
  representative := 13
  change := threeSquaresUpgradeIsometry334Change
  checked := threeSquaresUpgradeIsometry334_checked

/-- The integral matrix for the three squares upgrade isometry 335 change computation. -/
def threeSquaresUpgradeIsometry335Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry335_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 8, 1)) threeSquaresUpgradeIsometry335Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 335 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry335 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 1)
  representative := 15
  change := threeSquaresUpgradeIsometry335Change
  checked := threeSquaresUpgradeIsometry335_checked

/-- The integral matrix for the three squares upgrade isometry 336 change computation. -/
def threeSquaresUpgradeIsometry336Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry336_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (5, 8, 2)) threeSquaresUpgradeIsometry336Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 336 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry336 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 2)
  representative := 14
  change := threeSquaresUpgradeIsometry336Change
  checked := threeSquaresUpgradeIsometry336_checked

/-- The integral matrix for the three squares upgrade isometry 337 change computation. -/
def threeSquaresUpgradeIsometry337Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry337_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 8, 3)) threeSquaresUpgradeIsometry337Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 337 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry337 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 3)
  representative := 12
  change := threeSquaresUpgradeIsometry337Change
  checked := threeSquaresUpgradeIsometry337_checked

/-- The integral matrix for the three squares upgrade isometry 338 change computation. -/
def threeSquaresUpgradeIsometry338Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry338_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 8, 4)) threeSquaresUpgradeIsometry338Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 338 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry338 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 4)
  representative := 8
  change := threeSquaresUpgradeIsometry338Change
  checked := threeSquaresUpgradeIsometry338_checked

/-- The integral matrix for the three squares upgrade isometry 339 change computation. -/
def threeSquaresUpgradeIsometry339Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry339_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (5, 8, 5)) threeSquaresUpgradeIsometry339Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 339 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry339 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 5)
  representative := 3
  change := threeSquaresUpgradeIsometry339Change
  checked := threeSquaresUpgradeIsometry339_checked

/-- The integral matrix for the three squares upgrade isometry 340 change computation. -/
def threeSquaresUpgradeIsometry340Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry340_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 8, 6)) threeSquaresUpgradeIsometry340Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 340 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry340 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 6)
  representative := 8
  change := threeSquaresUpgradeIsometry340Change
  checked := threeSquaresUpgradeIsometry340_checked

/-- The integral matrix for the three squares upgrade isometry 341 change computation. -/
def threeSquaresUpgradeIsometry341Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry341_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 8, 7)) threeSquaresUpgradeIsometry341Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 341 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry341 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 7)
  representative := 12
  change := threeSquaresUpgradeIsometry341Change
  checked := threeSquaresUpgradeIsometry341_checked

/-- The integral matrix for the three squares upgrade isometry 342 change computation. -/
def threeSquaresUpgradeIsometry342Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry342_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (5, 8, 8)) threeSquaresUpgradeIsometry342Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 342 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry342 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 8)
  representative := 14
  change := threeSquaresUpgradeIsometry342Change
  checked := threeSquaresUpgradeIsometry342_checked

/-- The integral matrix for the three squares upgrade isometry 343 change computation. -/
def threeSquaresUpgradeIsometry343Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry343_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 8, 9)) threeSquaresUpgradeIsometry343Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 343 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry343 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 8, 9)
  representative := 15
  change := threeSquaresUpgradeIsometry343Change
  checked := threeSquaresUpgradeIsometry343_checked

/-- The integral matrix for the three squares upgrade isometry 344 change computation. -/
def threeSquaresUpgradeIsometry344Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry344_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 9, 2)) threeSquaresUpgradeIsometry344Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 344 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry344 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 2)
  representative := 15
  change := threeSquaresUpgradeIsometry344Change
  checked := threeSquaresUpgradeIsometry344_checked

/-- The integral matrix for the three squares upgrade isometry 345 change computation. -/
def threeSquaresUpgradeIsometry345Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry345_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 9, 3)) threeSquaresUpgradeIsometry345Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 345 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry345 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 9, 3)
  representative := 13
  change := threeSquaresUpgradeIsometry345Change
  checked := threeSquaresUpgradeIsometry345_checked

/-- The integral matrix for the three squares upgrade isometry 346 change computation. -/
def threeSquaresUpgradeIsometry346Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

end Freely290
