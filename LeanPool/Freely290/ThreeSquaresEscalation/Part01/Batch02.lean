/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01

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

/-- The three squares upgrade isometry 008 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry008 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 6, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry008Change
  checked := threeSquaresUpgradeIsometry008_checked

/-- The integral matrix for the three squares upgrade isometry 009 change computation. -/
def threeSquaresUpgradeIsometry009Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry009_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 2, 4)) threeSquaresUpgradeIsometry009Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 009 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry009 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 2, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry009Change
  checked := threeSquaresUpgradeIsometry009_checked

/-- The integral matrix for the three squares upgrade isometry 010 change computation. -/
def threeSquaresUpgradeIsometry010Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry010_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (1, 2, 5)) threeSquaresUpgradeIsometry010Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 010 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry010 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 2, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry010Change
  checked := threeSquaresUpgradeIsometry010_checked

/-- The integral matrix for the three squares upgrade isometry 011 change computation. -/
def threeSquaresUpgradeIsometry011Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry011_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 2, 6)) threeSquaresUpgradeIsometry011Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 011 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry011 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 2, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry011Change
  checked := threeSquaresUpgradeIsometry011_checked

/-- The integral matrix for the three squares upgrade isometry 012 change computation. -/
def threeSquaresUpgradeIsometry012Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry012_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (1, 3, 3)) threeSquaresUpgradeIsometry012Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 012 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry012 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 3, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry012Change
  checked := threeSquaresUpgradeIsometry012_checked

/-- The integral matrix for the three squares upgrade isometry 013 change computation. -/
def threeSquaresUpgradeIsometry013Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry013_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 3, 4)) threeSquaresUpgradeIsometry013Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 013 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry013 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 3, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry013Change
  checked := threeSquaresUpgradeIsometry013_checked

/-- The integral matrix for the three squares upgrade isometry 014 change computation. -/
def threeSquaresUpgradeIsometry014Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry014_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (1, 3, 5)) threeSquaresUpgradeIsometry014Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 014 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry014 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 3, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry014Change
  checked := threeSquaresUpgradeIsometry014_checked

/-- The integral matrix for the three squares upgrade isometry 015 change computation. -/
def threeSquaresUpgradeIsometry015Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry015_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 3, 6)) threeSquaresUpgradeIsometry015Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 015 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry015 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 3, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry015Change
  checked := threeSquaresUpgradeIsometry015_checked

/-- The integral matrix for the three squares upgrade isometry 016 change computation. -/
def threeSquaresUpgradeIsometry016Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry016_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (1, 3, 7)) threeSquaresUpgradeIsometry016Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 016 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry016 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 3, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry016Change
  checked := threeSquaresUpgradeIsometry016_checked

/-- The integral matrix for the three squares upgrade isometry 017 change computation. -/
def threeSquaresUpgradeIsometry017Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry017_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 4, 2)) threeSquaresUpgradeIsometry017Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 017 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry017 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry017Change
  checked := threeSquaresUpgradeIsometry017_checked

/-- The integral matrix for the three squares upgrade isometry 018 change computation. -/
def threeSquaresUpgradeIsometry018Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry018_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 4, 3)) threeSquaresUpgradeIsometry018Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 018 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry018 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry018Change
  checked := threeSquaresUpgradeIsometry018_checked

/-- The integral matrix for the three squares upgrade isometry 019 change computation. -/
def threeSquaresUpgradeIsometry019Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry019_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (1, 4, 4)) threeSquaresUpgradeIsometry019Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 019 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry019 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry019Change
  checked := threeSquaresUpgradeIsometry019_checked

/-- The integral matrix for the three squares upgrade isometry 020 change computation. -/
def threeSquaresUpgradeIsometry020Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry020_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (1, 4, 5)) threeSquaresUpgradeIsometry020Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 020 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry020 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry020Change
  checked := threeSquaresUpgradeIsometry020_checked

/-- The integral matrix for the three squares upgrade isometry 021 change computation. -/
def threeSquaresUpgradeIsometry021Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry021_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (1, 4, 6)) threeSquaresUpgradeIsometry021Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 021 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry021 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry021Change
  checked := threeSquaresUpgradeIsometry021_checked

/-- The integral matrix for the three squares upgrade isometry 022 change computation. -/
def threeSquaresUpgradeIsometry022Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry022_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 4, 7)) threeSquaresUpgradeIsometry022Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 022 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry022 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry022Change
  checked := threeSquaresUpgradeIsometry022_checked

/-- The integral matrix for the three squares upgrade isometry 023 change computation. -/
def threeSquaresUpgradeIsometry023Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry023_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 4, 8)) threeSquaresUpgradeIsometry023Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 023 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry023 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 4, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry023Change
  checked := threeSquaresUpgradeIsometry023_checked

/-- The integral matrix for the three squares upgrade isometry 024 change computation. -/
def threeSquaresUpgradeIsometry024Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry024_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (1, 5, 2)) threeSquaresUpgradeIsometry024Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 024 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry024 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 2)
  representative := 15
  change := threeSquaresUpgradeIsometry024Change
  checked := threeSquaresUpgradeIsometry024_checked

/-- The integral matrix for the three squares upgrade isometry 025 change computation. -/
def threeSquaresUpgradeIsometry025Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry025_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (1, 5, 3)) threeSquaresUpgradeIsometry025Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 025 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry025 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 3)
  representative := 13
  change := threeSquaresUpgradeIsometry025Change
  checked := threeSquaresUpgradeIsometry025_checked

/-- The integral matrix for the three squares upgrade isometry 026 change computation. -/
def threeSquaresUpgradeIsometry026Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry026_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (1, 5, 4)) threeSquaresUpgradeIsometry026Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 026 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry026 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 4)
  representative := 9
  change := threeSquaresUpgradeIsometry026Change
  checked := threeSquaresUpgradeIsometry026_checked

/-- The integral matrix for the three squares upgrade isometry 027 change computation. -/
def threeSquaresUpgradeIsometry027Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry027_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (1, 5, 5)) threeSquaresUpgradeIsometry027Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 027 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry027 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 5)
  representative := 4
  change := threeSquaresUpgradeIsometry027Change
  checked := threeSquaresUpgradeIsometry027_checked

/-- The integral matrix for the three squares upgrade isometry 028 change computation. -/
def threeSquaresUpgradeIsometry028Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry028_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (1, 5, 6)) threeSquaresUpgradeIsometry028Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 028 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry028 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 6)
  representative := 9
  change := threeSquaresUpgradeIsometry028Change
  checked := threeSquaresUpgradeIsometry028_checked

/-- The integral matrix for the three squares upgrade isometry 029 change computation. -/
def threeSquaresUpgradeIsometry029Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry029_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (1, 5, 7)) threeSquaresUpgradeIsometry029Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 029 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry029 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 7)
  representative := 13
  change := threeSquaresUpgradeIsometry029Change
  checked := threeSquaresUpgradeIsometry029_checked

/-- The integral matrix for the three squares upgrade isometry 030 change computation. -/
def threeSquaresUpgradeIsometry030Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry030_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (1, 5, 8)) threeSquaresUpgradeIsometry030Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 030 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry030 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 5, 8)
  representative := 15
  change := threeSquaresUpgradeIsometry030Change
  checked := threeSquaresUpgradeIsometry030_checked

/-- The integral matrix for the three squares upgrade isometry 031 change computation. -/
def threeSquaresUpgradeIsometry031Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry031_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 6, 2)) threeSquaresUpgradeIsometry031Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 031 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry031 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry031Change
  checked := threeSquaresUpgradeIsometry031_checked

/-- The integral matrix for the three squares upgrade isometry 032 change computation. -/
def threeSquaresUpgradeIsometry032Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry032_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 6, 3)) threeSquaresUpgradeIsometry032Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 032 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry032 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry032Change
  checked := threeSquaresUpgradeIsometry032_checked

/-- The integral matrix for the three squares upgrade isometry 033 change computation. -/
def threeSquaresUpgradeIsometry033Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry033_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (1, 6, 4)) threeSquaresUpgradeIsometry033Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 033 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry033 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry033Change
  checked := threeSquaresUpgradeIsometry033_checked

/-- The integral matrix for the three squares upgrade isometry 034 change computation. -/
def threeSquaresUpgradeIsometry034Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry034_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (1, 6, 5)) threeSquaresUpgradeIsometry034Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 034 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry034 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry034Change
  checked := threeSquaresUpgradeIsometry034_checked

/-- The integral matrix for the three squares upgrade isometry 035 change computation. -/
def threeSquaresUpgradeIsometry035Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry035_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (1, 6, 6)) threeSquaresUpgradeIsometry035Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 035 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry035 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry035Change
  checked := threeSquaresUpgradeIsometry035_checked

/-- The integral matrix for the three squares upgrade isometry 036 change computation. -/
def threeSquaresUpgradeIsometry036Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry036_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 6, 7)) threeSquaresUpgradeIsometry036Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 036 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry036 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry036Change
  checked := threeSquaresUpgradeIsometry036_checked

/-- The integral matrix for the three squares upgrade isometry 037 change computation. -/
def threeSquaresUpgradeIsometry037Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry037_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 6, 8)) threeSquaresUpgradeIsometry037Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 037 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry037 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 6, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry037Change
  checked := threeSquaresUpgradeIsometry037_checked

/-- The integral matrix for the three squares upgrade isometry 038 change computation. -/
def threeSquaresUpgradeIsometry038Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry038_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (1, 7, 3)) threeSquaresUpgradeIsometry038Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 038 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry038 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 7, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry038Change
  checked := threeSquaresUpgradeIsometry038_checked

/-- The integral matrix for the three squares upgrade isometry 039 change computation. -/
def threeSquaresUpgradeIsometry039Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry039_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 7, 4)) threeSquaresUpgradeIsometry039Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 039 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry039 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 7, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry039Change
  checked := threeSquaresUpgradeIsometry039_checked

/-- The integral matrix for the three squares upgrade isometry 040 change computation. -/
def threeSquaresUpgradeIsometry040Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry040_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (1, 7, 5)) threeSquaresUpgradeIsometry040Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 040 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry040 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 7, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry040Change
  checked := threeSquaresUpgradeIsometry040_checked

/-- The integral matrix for the three squares upgrade isometry 041 change computation. -/
def threeSquaresUpgradeIsometry041Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry041_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (1, 7, 6)) threeSquaresUpgradeIsometry041Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 041 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry041 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 7, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry041Change
  checked := threeSquaresUpgradeIsometry041_checked

/-- The integral matrix for the three squares upgrade isometry 042 change computation. -/
def threeSquaresUpgradeIsometry042Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry042_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (1, 7, 7)) threeSquaresUpgradeIsometry042Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 042 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry042 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 7, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry042Change
  checked := threeSquaresUpgradeIsometry042_checked

/-- The integral matrix for the three squares upgrade isometry 043 change computation. -/
def threeSquaresUpgradeIsometry043Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry043_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 8, 4)) threeSquaresUpgradeIsometry043Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 043 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry043 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 8, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry043Change
  checked := threeSquaresUpgradeIsometry043_checked

/-- The integral matrix for the three squares upgrade isometry 044 change computation. -/
def threeSquaresUpgradeIsometry044Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry044_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (1, 8, 5)) threeSquaresUpgradeIsometry044Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 044 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry044 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 8, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry044Change
  checked := threeSquaresUpgradeIsometry044_checked

/-- The integral matrix for the three squares upgrade isometry 045 change computation. -/
def threeSquaresUpgradeIsometry045Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry045_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (1, 8, 6)) threeSquaresUpgradeIsometry045Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 045 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry045 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (1, 8, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry045Change
  checked := threeSquaresUpgradeIsometry045_checked

/-- The integral matrix for the three squares upgrade isometry 046 change computation. -/
def threeSquaresUpgradeIsometry046Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry046_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 1, 4)) threeSquaresUpgradeIsometry046Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 046 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry046 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 1, 4)
  representative := 25
  change := threeSquaresUpgradeIsometry046Change
  checked := threeSquaresUpgradeIsometry046_checked

/-- The integral matrix for the three squares upgrade isometry 047 change computation. -/
def threeSquaresUpgradeIsometry047Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry047_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (2, 1, 5)) threeSquaresUpgradeIsometry047Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 047 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry047 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 1, 5)
  representative := 15
  change := threeSquaresUpgradeIsometry047Change
  checked := threeSquaresUpgradeIsometry047_checked

/-- The integral matrix for the three squares upgrade isometry 048 change computation. -/
def threeSquaresUpgradeIsometry048Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry048_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 1, 6)) threeSquaresUpgradeIsometry048Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 048 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry048 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 1, 6)
  representative := 25
  change := threeSquaresUpgradeIsometry048Change
  checked := threeSquaresUpgradeIsometry048_checked

/-- The integral matrix for the three squares upgrade isometry 049 change computation. -/
def threeSquaresUpgradeIsometry049Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry049_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (2, 2, 2)) threeSquaresUpgradeIsometry049Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 049 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry049 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 2)
  representative := 30
  change := threeSquaresUpgradeIsometry049Change
  checked := threeSquaresUpgradeIsometry049_checked

/-- The integral matrix for the three squares upgrade isometry 050 change computation. -/
def threeSquaresUpgradeIsometry050Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry050_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 2, 3)) threeSquaresUpgradeIsometry050Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 050 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry050 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 3)
  representative := 29
  change := threeSquaresUpgradeIsometry050Change
  checked := threeSquaresUpgradeIsometry050_checked

/-- The integral matrix for the three squares upgrade isometry 051 change computation. -/
def threeSquaresUpgradeIsometry051Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry051_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 2, 4)) threeSquaresUpgradeIsometry051Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 051 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry051 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 4)
  representative := 24
  change := threeSquaresUpgradeIsometry051Change
  checked := threeSquaresUpgradeIsometry051_checked

/-- The integral matrix for the three squares upgrade isometry 052 change computation. -/
def threeSquaresUpgradeIsometry052Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry052_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (2, 2, 5)) threeSquaresUpgradeIsometry052Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 052 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry052 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 5)
  representative := 14
  change := threeSquaresUpgradeIsometry052Change
  checked := threeSquaresUpgradeIsometry052_checked

/-- The integral matrix for the three squares upgrade isometry 053 change computation. -/
def threeSquaresUpgradeIsometry053Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry053_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 2, 6)) threeSquaresUpgradeIsometry053Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 053 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry053 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 6)
  representative := 24
  change := threeSquaresUpgradeIsometry053Change
  checked := threeSquaresUpgradeIsometry053_checked

/-- The integral matrix for the three squares upgrade isometry 054 change computation. -/
def threeSquaresUpgradeIsometry054Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry054_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 2, 7)) threeSquaresUpgradeIsometry054Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 054 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry054 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 7)
  representative := 29
  change := threeSquaresUpgradeIsometry054Change
  checked := threeSquaresUpgradeIsometry054_checked

/-- The integral matrix for the three squares upgrade isometry 055 change computation. -/
def threeSquaresUpgradeIsometry055Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry055_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 30).code)
        (threeSquaresUpgradeMatrix (2, 2, 8)) threeSquaresUpgradeIsometry055Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 055 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry055 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 2, 8)
  representative := 30
  change := threeSquaresUpgradeIsometry055Change
  checked := threeSquaresUpgradeIsometry055_checked

/-- The integral matrix for the three squares upgrade isometry 056 change computation. -/
def threeSquaresUpgradeIsometry056Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry056_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 3, 2)) threeSquaresUpgradeIsometry056Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 056 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry056 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry056Change
  checked := threeSquaresUpgradeIsometry056_checked

/-- The integral matrix for the three squares upgrade isometry 057 change computation. -/
def threeSquaresUpgradeIsometry057Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry057_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (2, 3, 3)) threeSquaresUpgradeIsometry057Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 057 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry057 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry057Change
  checked := threeSquaresUpgradeIsometry057_checked

/-- The integral matrix for the three squares upgrade isometry 058 change computation. -/
def threeSquaresUpgradeIsometry058Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry058_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 3, 4)) threeSquaresUpgradeIsometry058Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 058 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry058 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry058Change
  checked := threeSquaresUpgradeIsometry058_checked

/-- The integral matrix for the three squares upgrade isometry 059 change computation. -/
def threeSquaresUpgradeIsometry059Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry059_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (2, 3, 5)) threeSquaresUpgradeIsometry059Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 059 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry059 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry059Change
  checked := threeSquaresUpgradeIsometry059_checked

/-- The integral matrix for the three squares upgrade isometry 060 change computation. -/
def threeSquaresUpgradeIsometry060Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry060_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 3, 6)) threeSquaresUpgradeIsometry060Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 060 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry060 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry060Change
  checked := threeSquaresUpgradeIsometry060_checked

/-- The integral matrix for the three squares upgrade isometry 061 change computation. -/
def threeSquaresUpgradeIsometry061Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry061_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (2, 3, 7)) threeSquaresUpgradeIsometry061Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 061 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry061 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry061Change
  checked := threeSquaresUpgradeIsometry061_checked

/-- The integral matrix for the three squares upgrade isometry 062 change computation. -/
def threeSquaresUpgradeIsometry062Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry062_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (2, 3, 8)) threeSquaresUpgradeIsometry062Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 062 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry062 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 3, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry062Change
  checked := threeSquaresUpgradeIsometry062_checked

/-- The integral matrix for the three squares upgrade isometry 063 change computation. -/
def threeSquaresUpgradeIsometry063Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry063_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 4, 1)) threeSquaresUpgradeIsometry063Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 063 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry063 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry063Change
  checked := threeSquaresUpgradeIsometry063_checked

/-- The integral matrix for the three squares upgrade isometry 064 change computation. -/
def threeSquaresUpgradeIsometry064Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry064_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 4, 2)) threeSquaresUpgradeIsometry064Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 064 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry064 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry064Change
  checked := threeSquaresUpgradeIsometry064_checked

/-- The integral matrix for the three squares upgrade isometry 065 change computation. -/
def threeSquaresUpgradeIsometry065Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry065_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 4, 3)) threeSquaresUpgradeIsometry065Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 065 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry065 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry065Change
  checked := threeSquaresUpgradeIsometry065_checked

/-- The integral matrix for the three squares upgrade isometry 066 change computation. -/
def threeSquaresUpgradeIsometry066Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry066_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (2, 4, 4)) threeSquaresUpgradeIsometry066Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 066 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry066 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry066Change
  checked := threeSquaresUpgradeIsometry066_checked

/-- The integral matrix for the three squares upgrade isometry 067 change computation. -/
def threeSquaresUpgradeIsometry067Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry067_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (2, 4, 5)) threeSquaresUpgradeIsometry067Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 067 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry067 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry067Change
  checked := threeSquaresUpgradeIsometry067_checked

/-- The integral matrix for the three squares upgrade isometry 068 change computation. -/
def threeSquaresUpgradeIsometry068Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry068_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (2, 4, 6)) threeSquaresUpgradeIsometry068Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 068 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry068 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry068Change
  checked := threeSquaresUpgradeIsometry068_checked

/-- The integral matrix for the three squares upgrade isometry 069 change computation. -/
def threeSquaresUpgradeIsometry069Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry069_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (2, 4, 7)) threeSquaresUpgradeIsometry069Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 069 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry069 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry069Change
  checked := threeSquaresUpgradeIsometry069_checked

/-- The integral matrix for the three squares upgrade isometry 070 change computation. -/
def threeSquaresUpgradeIsometry070Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry070_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (2, 4, 8)) threeSquaresUpgradeIsometry070Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 070 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry070 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry070Change
  checked := threeSquaresUpgradeIsometry070_checked

/-- The integral matrix for the three squares upgrade isometry 071 change computation. -/
def threeSquaresUpgradeIsometry071Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry071_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (2, 4, 9)) threeSquaresUpgradeIsometry071Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 071 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry071 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 4, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry071Change
  checked := threeSquaresUpgradeIsometry071_checked

/-- The integral matrix for the three squares upgrade isometry 072 change computation. -/
def threeSquaresUpgradeIsometry072Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry072_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (2, 5, 1)) threeSquaresUpgradeIsometry072Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 072 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry072 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 1)
  representative := 15
  change := threeSquaresUpgradeIsometry072Change
  checked := threeSquaresUpgradeIsometry072_checked

/-- The integral matrix for the three squares upgrade isometry 073 change computation. -/
def threeSquaresUpgradeIsometry073Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry073_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (2, 5, 2)) threeSquaresUpgradeIsometry073Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 073 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry073 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 2)
  representative := 14
  change := threeSquaresUpgradeIsometry073Change
  checked := threeSquaresUpgradeIsometry073_checked

/-- The integral matrix for the three squares upgrade isometry 074 change computation. -/
def threeSquaresUpgradeIsometry074Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry074_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (2, 5, 3)) threeSquaresUpgradeIsometry074Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 074 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry074 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 3)
  representative := 12
  change := threeSquaresUpgradeIsometry074Change
  checked := threeSquaresUpgradeIsometry074_checked

/-- The integral matrix for the three squares upgrade isometry 075 change computation. -/
def threeSquaresUpgradeIsometry075Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry075_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (2, 5, 4)) threeSquaresUpgradeIsometry075Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 075 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry075 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (2, 5, 4)
  representative := 8
  change := threeSquaresUpgradeIsometry075Change
  checked := threeSquaresUpgradeIsometry075_checked

/-- The integral matrix for the three squares upgrade isometry 076 change computation. -/
def threeSquaresUpgradeIsometry076Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

end Freely290
