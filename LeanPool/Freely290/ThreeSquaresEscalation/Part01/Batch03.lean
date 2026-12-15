/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch02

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

theorem threeSquaresUpgradeIsometry076_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 3).code)
        (threeSquaresUpgradeMatrix (2, 5, 5)) threeSquaresUpgradeIsometry076Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 076 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry076 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 5)
  representative := 3
  change := threeSquaresUpgradeIsometry076Change
  checked := threeSquaresUpgradeIsometry076_checked

/-- The integral matrix for the three squares upgrade isometry 077 change computation. -/
def threeSquaresUpgradeIsometry077Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry077_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (2, 5, 6)) threeSquaresUpgradeIsometry077Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 077 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry077 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 6)
  representative := 8
  change := threeSquaresUpgradeIsometry077Change
  checked := threeSquaresUpgradeIsometry077_checked

/-- The integral matrix for the three squares upgrade isometry 078 change computation. -/
def threeSquaresUpgradeIsometry078Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry078_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (2, 5, 7)) threeSquaresUpgradeIsometry078Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 078 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry078 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 7)
  representative := 12
  change := threeSquaresUpgradeIsometry078Change
  checked := threeSquaresUpgradeIsometry078_checked

/-- The integral matrix for the three squares upgrade isometry 079 change computation. -/
def threeSquaresUpgradeIsometry079Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry079_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (2, 5, 8)) threeSquaresUpgradeIsometry079Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 079 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry079 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 8)
  representative := 14
  change := threeSquaresUpgradeIsometry079Change
  checked := threeSquaresUpgradeIsometry079_checked

/-- The integral matrix for the three squares upgrade isometry 080 change computation. -/
def threeSquaresUpgradeIsometry080Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry080_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (2, 5, 9)) threeSquaresUpgradeIsometry080Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 080 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry080 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 9)
  representative := 15
  change := threeSquaresUpgradeIsometry080Change
  checked := threeSquaresUpgradeIsometry080_checked

/-- The integral matrix for the three squares upgrade isometry 081 change computation. -/
def threeSquaresUpgradeIsometry081Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry081_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 6, 1)) threeSquaresUpgradeIsometry081Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 081 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry081 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry081Change
  checked := threeSquaresUpgradeIsometry081_checked

/-- The integral matrix for the three squares upgrade isometry 082 change computation. -/
def threeSquaresUpgradeIsometry082Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry082_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 6, 2)) threeSquaresUpgradeIsometry082Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 082 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry082 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry082Change
  checked := threeSquaresUpgradeIsometry082_checked

/-- The integral matrix for the three squares upgrade isometry 083 change computation. -/
def threeSquaresUpgradeIsometry083Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry083_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 6, 3)) threeSquaresUpgradeIsometry083Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 083 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry083 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry083Change
  checked := threeSquaresUpgradeIsometry083_checked

/-- The integral matrix for the three squares upgrade isometry 084 change computation. -/
def threeSquaresUpgradeIsometry084Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry084_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (2, 6, 4)) threeSquaresUpgradeIsometry084Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 084 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry084 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry084Change
  checked := threeSquaresUpgradeIsometry084_checked

/-- The integral matrix for the three squares upgrade isometry 085 change computation. -/
def threeSquaresUpgradeIsometry085Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry085_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (2, 6, 5)) threeSquaresUpgradeIsometry085Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 085 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry085 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry085Change
  checked := threeSquaresUpgradeIsometry085_checked

/-- The integral matrix for the three squares upgrade isometry 086 change computation. -/
def threeSquaresUpgradeIsometry086Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry086_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (2, 6, 6)) threeSquaresUpgradeIsometry086Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 086 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry086 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry086Change
  checked := threeSquaresUpgradeIsometry086_checked

/-- The integral matrix for the three squares upgrade isometry 087 change computation. -/
def threeSquaresUpgradeIsometry087Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry087_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 6, 7)) threeSquaresUpgradeIsometry087Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 087 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry087 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry087Change
  checked := threeSquaresUpgradeIsometry087_checked

/-- The integral matrix for the three squares upgrade isometry 088 change computation. -/
def threeSquaresUpgradeIsometry088Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry088_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 6, 8)) threeSquaresUpgradeIsometry088Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 088 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry088 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry088Change
  checked := threeSquaresUpgradeIsometry088_checked

/-- The integral matrix for the three squares upgrade isometry 089 change computation. -/
def threeSquaresUpgradeIsometry089Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry089_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 6, 9)) threeSquaresUpgradeIsometry089Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 089 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry089 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 6, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry089Change
  checked := threeSquaresUpgradeIsometry089_checked

/-- The integral matrix for the three squares upgrade isometry 090 change computation. -/
def threeSquaresUpgradeIsometry090Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry090_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 7, 2)) threeSquaresUpgradeIsometry090Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 090 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry090 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry090Change
  checked := threeSquaresUpgradeIsometry090_checked

/-- The integral matrix for the three squares upgrade isometry 091 change computation. -/
def threeSquaresUpgradeIsometry091Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry091_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (2, 7, 3)) threeSquaresUpgradeIsometry091Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 091 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry091 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry091Change
  checked := threeSquaresUpgradeIsometry091_checked

/-- The integral matrix for the three squares upgrade isometry 092 change computation. -/
def threeSquaresUpgradeIsometry092Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry092_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 7, 4)) threeSquaresUpgradeIsometry092Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 092 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry092 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry092Change
  checked := threeSquaresUpgradeIsometry092_checked

/-- The integral matrix for the three squares upgrade isometry 093 change computation. -/
def threeSquaresUpgradeIsometry093Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry093_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (2, 7, 5)) threeSquaresUpgradeIsometry093Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 093 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry093 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry093Change
  checked := threeSquaresUpgradeIsometry093_checked

/-- The integral matrix for the three squares upgrade isometry 094 change computation. -/
def threeSquaresUpgradeIsometry094Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry094_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 7, 6)) threeSquaresUpgradeIsometry094Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 094 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry094 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry094Change
  checked := threeSquaresUpgradeIsometry094_checked

/-- The integral matrix for the three squares upgrade isometry 095 change computation. -/
def threeSquaresUpgradeIsometry095Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry095_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (2, 7, 7)) threeSquaresUpgradeIsometry095Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 095 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry095 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry095Change
  checked := threeSquaresUpgradeIsometry095_checked

/-- The integral matrix for the three squares upgrade isometry 096 change computation. -/
def threeSquaresUpgradeIsometry096Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry096_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 7, 8)) threeSquaresUpgradeIsometry096Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 096 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry096 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 7, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry096Change
  checked := threeSquaresUpgradeIsometry096_checked

/-- The integral matrix for the three squares upgrade isometry 097 change computation. -/
def threeSquaresUpgradeIsometry097Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry097_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (2, 8, 2)) threeSquaresUpgradeIsometry097Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 097 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry097 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 2)
  representative := 30
  change := threeSquaresUpgradeIsometry097Change
  checked := threeSquaresUpgradeIsometry097_checked

/-- The integral matrix for the three squares upgrade isometry 098 change computation. -/
def threeSquaresUpgradeIsometry098Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry098_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 8, 3)) threeSquaresUpgradeIsometry098Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 098 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry098 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 3)
  representative := 29
  change := threeSquaresUpgradeIsometry098Change
  checked := threeSquaresUpgradeIsometry098_checked

/-- The integral matrix for the three squares upgrade isometry 099 change computation. -/
def threeSquaresUpgradeIsometry099Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry099_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 8, 4)) threeSquaresUpgradeIsometry099Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 099 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry099 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 4)
  representative := 24
  change := threeSquaresUpgradeIsometry099Change
  checked := threeSquaresUpgradeIsometry099_checked

/-- The integral matrix for the three squares upgrade isometry 100 change computation. -/
def threeSquaresUpgradeIsometry100Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry100_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (2, 8, 5)) threeSquaresUpgradeIsometry100Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 100 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry100 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 5)
  representative := 14
  change := threeSquaresUpgradeIsometry100Change
  checked := threeSquaresUpgradeIsometry100_checked

/-- The integral matrix for the three squares upgrade isometry 101 change computation. -/
def threeSquaresUpgradeIsometry101Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry101_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 8, 6)) threeSquaresUpgradeIsometry101Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 101 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry101 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 6)
  representative := 24
  change := threeSquaresUpgradeIsometry101Change
  checked := threeSquaresUpgradeIsometry101_checked

/-- The integral matrix for the three squares upgrade isometry 102 change computation. -/
def threeSquaresUpgradeIsometry102Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry102_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 8, 7)) threeSquaresUpgradeIsometry102Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 102 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry102 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 7)
  representative := 29
  change := threeSquaresUpgradeIsometry102Change
  checked := threeSquaresUpgradeIsometry102_checked

/-- The integral matrix for the three squares upgrade isometry 103 change computation. -/
def threeSquaresUpgradeIsometry103Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry103_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (2, 8, 8)) threeSquaresUpgradeIsometry103Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 103 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry103 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 8, 8)
  representative := 30
  change := threeSquaresUpgradeIsometry103Change
  checked := threeSquaresUpgradeIsometry103_checked

/-- The integral matrix for the three squares upgrade isometry 104 change computation. -/
def threeSquaresUpgradeIsometry104Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry104_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 9, 4)) threeSquaresUpgradeIsometry104Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 104 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry104 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 9, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry104Change
  checked := threeSquaresUpgradeIsometry104_checked

/-- The integral matrix for the three squares upgrade isometry 105 change computation. -/
def threeSquaresUpgradeIsometry105Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry105_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (2, 9, 5)) threeSquaresUpgradeIsometry105Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 105 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry105 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 9, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry105Change
  checked := threeSquaresUpgradeIsometry105_checked

/-- The integral matrix for the three squares upgrade isometry 106 change computation. -/
def threeSquaresUpgradeIsometry106Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry106_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 9, 6)) threeSquaresUpgradeIsometry106Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 106 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry106 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 9, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry106Change
  checked := threeSquaresUpgradeIsometry106_checked

/-- The integral matrix for the three squares upgrade isometry 107 change computation. -/
def threeSquaresUpgradeIsometry107Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry107_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 1, 3)) threeSquaresUpgradeIsometry107Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 107 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry107 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 1, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry107Change
  checked := threeSquaresUpgradeIsometry107_checked

/-- The integral matrix for the three squares upgrade isometry 108 change computation. -/
def threeSquaresUpgradeIsometry108Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry108_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 1, 4)) threeSquaresUpgradeIsometry108Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 108 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry108 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 1, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry108Change
  checked := threeSquaresUpgradeIsometry108_checked

/-- The integral matrix for the three squares upgrade isometry 109 change computation. -/
def threeSquaresUpgradeIsometry109Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry109_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (3, 1, 5)) threeSquaresUpgradeIsometry109Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 109 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry109 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 1, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry109Change
  checked := threeSquaresUpgradeIsometry109_checked

/-- The integral matrix for the three squares upgrade isometry 110 change computation. -/
def threeSquaresUpgradeIsometry110Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry110_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 1, 6)) threeSquaresUpgradeIsometry110Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 110 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry110 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 1, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry110Change
  checked := threeSquaresUpgradeIsometry110_checked

/-- The integral matrix for the three squares upgrade isometry 111 change computation. -/
def threeSquaresUpgradeIsometry111Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry111_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 1, 7)) threeSquaresUpgradeIsometry111Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 111 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry111 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 1, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry111Change
  checked := threeSquaresUpgradeIsometry111_checked

/-- The integral matrix for the three squares upgrade isometry 112 change computation. -/
def threeSquaresUpgradeIsometry112Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry112_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (3, 2, 2)) threeSquaresUpgradeIsometry112Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 112 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry112 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry112Change
  checked := threeSquaresUpgradeIsometry112_checked

/-- The integral matrix for the three squares upgrade isometry 113 change computation. -/
def threeSquaresUpgradeIsometry113Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry113_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 2, 3)) threeSquaresUpgradeIsometry113Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 113 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry113 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry113Change
  checked := threeSquaresUpgradeIsometry113_checked

/-- The integral matrix for the three squares upgrade isometry 114 change computation. -/
def threeSquaresUpgradeIsometry114Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry114_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 2, 4)) threeSquaresUpgradeIsometry114Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 114 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry114 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry114Change
  checked := threeSquaresUpgradeIsometry114_checked

/-- The integral matrix for the three squares upgrade isometry 115 change computation. -/
def threeSquaresUpgradeIsometry115Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry115_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (3, 2, 5)) threeSquaresUpgradeIsometry115Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 115 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry115 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry115Change
  checked := threeSquaresUpgradeIsometry115_checked

/-- The integral matrix for the three squares upgrade isometry 116 change computation. -/
def threeSquaresUpgradeIsometry116Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry116_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 2, 6)) threeSquaresUpgradeIsometry116Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 116 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry116 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry116Change
  checked := threeSquaresUpgradeIsometry116_checked

/-- The integral matrix for the three squares upgrade isometry 117 change computation. -/
def threeSquaresUpgradeIsometry117Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry117_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 2, 7)) threeSquaresUpgradeIsometry117Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 117 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry117 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry117Change
  checked := threeSquaresUpgradeIsometry117_checked

/-- The integral matrix for the three squares upgrade isometry 118 change computation. -/
def threeSquaresUpgradeIsometry118Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry118_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (3, 2, 8)) threeSquaresUpgradeIsometry118Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 118 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry118 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 2, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry118Change
  checked := threeSquaresUpgradeIsometry118_checked

/-- The integral matrix for the three squares upgrade isometry 119 change computation. -/
def threeSquaresUpgradeIsometry119Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry119_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 3, 1)) threeSquaresUpgradeIsometry119Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 119 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry119 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 1)
  representative := 28
  change := threeSquaresUpgradeIsometry119Change
  checked := threeSquaresUpgradeIsometry119_checked

/-- The integral matrix for the three squares upgrade isometry 120 change computation. -/
def threeSquaresUpgradeIsometry120Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry120_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 3, 2)) threeSquaresUpgradeIsometry120Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 120 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry120 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 2)
  representative := 27
  change := threeSquaresUpgradeIsometry120Change
  checked := threeSquaresUpgradeIsometry120_checked

/-- The integral matrix for the three squares upgrade isometry 121 change computation. -/
def threeSquaresUpgradeIsometry121Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry121_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (3, 3, 3)) threeSquaresUpgradeIsometry121Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 121 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry121 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 3)
  representative := 26
  change := threeSquaresUpgradeIsometry121Change
  checked := threeSquaresUpgradeIsometry121_checked

/-- The integral matrix for the three squares upgrade isometry 122 change computation. -/
def threeSquaresUpgradeIsometry122Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry122_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 3, 4)) threeSquaresUpgradeIsometry122Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 122 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry122 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 4)
  representative := 21
  change := threeSquaresUpgradeIsometry122Change
  checked := threeSquaresUpgradeIsometry122_checked

/-- The integral matrix for the three squares upgrade isometry 123 change computation. -/
def threeSquaresUpgradeIsometry123Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry123_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (3, 3, 5)) threeSquaresUpgradeIsometry123Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 123 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry123 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 5)
  representative := 11
  change := threeSquaresUpgradeIsometry123Change
  checked := threeSquaresUpgradeIsometry123_checked

/-- The integral matrix for the three squares upgrade isometry 124 change computation. -/
def threeSquaresUpgradeIsometry124Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry124_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 3, 6)) threeSquaresUpgradeIsometry124Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 124 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry124 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 6)
  representative := 21
  change := threeSquaresUpgradeIsometry124Change
  checked := threeSquaresUpgradeIsometry124_checked

/-- The integral matrix for the three squares upgrade isometry 125 change computation. -/
def threeSquaresUpgradeIsometry125Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry125_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (3, 3, 7)) threeSquaresUpgradeIsometry125Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 125 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry125 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 7)
  representative := 26
  change := threeSquaresUpgradeIsometry125Change
  checked := threeSquaresUpgradeIsometry125_checked

/-- The integral matrix for the three squares upgrade isometry 126 change computation. -/
def threeSquaresUpgradeIsometry126Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry126_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 3, 8)) threeSquaresUpgradeIsometry126Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 126 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry126 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 8)
  representative := 27
  change := threeSquaresUpgradeIsometry126Change
  checked := threeSquaresUpgradeIsometry126_checked

/-- The integral matrix for the three squares upgrade isometry 127 change computation. -/
def threeSquaresUpgradeIsometry127Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry127_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 3, 9)) threeSquaresUpgradeIsometry127Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 127 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry127 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 3, 9)
  representative := 28
  change := threeSquaresUpgradeIsometry127Change
  checked := threeSquaresUpgradeIsometry127_checked

/-- The integral matrix for the three squares upgrade isometry 128 change computation. -/
def threeSquaresUpgradeIsometry128Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry128_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 4, 1)) threeSquaresUpgradeIsometry128Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 128 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry128 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry128Change
  checked := threeSquaresUpgradeIsometry128_checked

/-- The integral matrix for the three squares upgrade isometry 129 change computation. -/
def threeSquaresUpgradeIsometry129Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry129_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 4, 2)) threeSquaresUpgradeIsometry129Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 129 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry129 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry129Change
  checked := threeSquaresUpgradeIsometry129_checked

/-- The integral matrix for the three squares upgrade isometry 130 change computation. -/
def threeSquaresUpgradeIsometry130Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry130_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 4, 3)) threeSquaresUpgradeIsometry130Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 130 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry130 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry130Change
  checked := threeSquaresUpgradeIsometry130_checked

/-- The integral matrix for the three squares upgrade isometry 131 change computation. -/
def threeSquaresUpgradeIsometry131Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry131_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (3, 4, 4)) threeSquaresUpgradeIsometry131Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 131 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry131 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry131Change
  checked := threeSquaresUpgradeIsometry131_checked

/-- The integral matrix for the three squares upgrade isometry 132 change computation. -/
def threeSquaresUpgradeIsometry132Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry132_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (3, 4, 5)) threeSquaresUpgradeIsometry132Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 132 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry132 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry132Change
  checked := threeSquaresUpgradeIsometry132_checked

/-- The integral matrix for the three squares upgrade isometry 133 change computation. -/
def threeSquaresUpgradeIsometry133Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry133_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (3, 4, 6)) threeSquaresUpgradeIsometry133Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 133 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry133 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry133Change
  checked := threeSquaresUpgradeIsometry133_checked

/-- The integral matrix for the three squares upgrade isometry 134 change computation. -/
def threeSquaresUpgradeIsometry134Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry134_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 4, 7)) threeSquaresUpgradeIsometry134Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 134 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry134 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry134Change
  checked := threeSquaresUpgradeIsometry134_checked

/-- The integral matrix for the three squares upgrade isometry 135 change computation. -/
def threeSquaresUpgradeIsometry135Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry135_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 4, 8)) threeSquaresUpgradeIsometry135Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 135 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry135 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry135Change
  checked := threeSquaresUpgradeIsometry135_checked

/-- The integral matrix for the three squares upgrade isometry 136 change computation. -/
def threeSquaresUpgradeIsometry136Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry136_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 4, 9)) threeSquaresUpgradeIsometry136Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 136 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry136 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 4, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry136Change
  checked := threeSquaresUpgradeIsometry136_checked

/-- The integral matrix for the three squares upgrade isometry 137 change computation. -/
def threeSquaresUpgradeIsometry137Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry137_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (3, 5, 1)) threeSquaresUpgradeIsometry137Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 137 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry137 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 1)
  representative := 13
  change := threeSquaresUpgradeIsometry137Change
  checked := threeSquaresUpgradeIsometry137_checked

/-- The integral matrix for the three squares upgrade isometry 138 change computation. -/
def threeSquaresUpgradeIsometry138Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry138_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (3, 5, 2)) threeSquaresUpgradeIsometry138Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 138 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry138 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 2)
  representative := 12
  change := threeSquaresUpgradeIsometry138Change
  checked := threeSquaresUpgradeIsometry138_checked

/-- The integral matrix for the three squares upgrade isometry 139 change computation. -/
def threeSquaresUpgradeIsometry139Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry139_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (3, 5, 3)) threeSquaresUpgradeIsometry139Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 139 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry139 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 3)
  representative := 11
  change := threeSquaresUpgradeIsometry139Change
  checked := threeSquaresUpgradeIsometry139_checked

/-- The integral matrix for the three squares upgrade isometry 140 change computation. -/
def threeSquaresUpgradeIsometry140Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry140_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (3, 5, 4)) threeSquaresUpgradeIsometry140Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 140 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry140 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 4)
  representative := 7
  change := threeSquaresUpgradeIsometry140Change
  checked := threeSquaresUpgradeIsometry140_checked

/-- The integral matrix for the three squares upgrade isometry 141 change computation. -/
def threeSquaresUpgradeIsometry141Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry141_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 2).code)
        (threeSquaresUpgradeMatrix (3, 5, 5)) threeSquaresUpgradeIsometry141Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 141 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry141 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 5)
  representative := 2
  change := threeSquaresUpgradeIsometry141Change
  checked := threeSquaresUpgradeIsometry141_checked

/-- The integral matrix for the three squares upgrade isometry 142 change computation. -/
def threeSquaresUpgradeIsometry142Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry142_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (3, 5, 6)) threeSquaresUpgradeIsometry142Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 142 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry142 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 6)
  representative := 7
  change := threeSquaresUpgradeIsometry142Change
  checked := threeSquaresUpgradeIsometry142_checked

/-- The integral matrix for the three squares upgrade isometry 143 change computation. -/
def threeSquaresUpgradeIsometry143Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry143_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (3, 5, 7)) threeSquaresUpgradeIsometry143Change =
      true :=
  by decide +kernel

end Freely290
