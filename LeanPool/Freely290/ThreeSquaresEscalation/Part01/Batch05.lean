/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch04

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

theorem threeSquaresUpgradeIsometry211_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 4, 7)) threeSquaresUpgradeIsometry211Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 211 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry211 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 7)
  representative := 17
  change := threeSquaresUpgradeIsometry211Change
  checked := threeSquaresUpgradeIsometry211_checked

/-- The integral matrix for the three squares upgrade isometry 212 change computation. -/
def threeSquaresUpgradeIsometry212Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry212_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 4, 8)) threeSquaresUpgradeIsometry212Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 212 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry212 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 8)
  representative := 18
  change := threeSquaresUpgradeIsometry212Change
  checked := threeSquaresUpgradeIsometry212_checked

/-- The integral matrix for the three squares upgrade isometry 213 change computation. -/
def threeSquaresUpgradeIsometry213Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry213_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 4, 9)) threeSquaresUpgradeIsometry213Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 213 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry213 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 9)
  representative := 19
  change := threeSquaresUpgradeIsometry213Change
  checked := threeSquaresUpgradeIsometry213_checked

/-- The integral matrix for the three squares upgrade isometry 214 change computation. -/
def threeSquaresUpgradeIsometry214Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry214_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 4, 10)) threeSquaresUpgradeIsometry214Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 214 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry214 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 10)
  representative := 20
  change := threeSquaresUpgradeIsometry214Change
  checked := threeSquaresUpgradeIsometry214_checked

/-- The integral matrix for the three squares upgrade isometry 215 change computation. -/
def threeSquaresUpgradeIsometry215Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry215_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (4, 5, 0)) threeSquaresUpgradeIsometry215Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 215 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry215 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 0)
  representative := 10
  change := threeSquaresUpgradeIsometry215Change
  checked := threeSquaresUpgradeIsometry215_checked

/-- The integral matrix for the three squares upgrade isometry 216 change computation. -/
def threeSquaresUpgradeIsometry216Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry216_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (4, 5, 1)) threeSquaresUpgradeIsometry216Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 216 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry216 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 1)
  representative := 9
  change := threeSquaresUpgradeIsometry216Change
  checked := threeSquaresUpgradeIsometry216_checked

/-- The integral matrix for the three squares upgrade isometry 217 change computation. -/
def threeSquaresUpgradeIsometry217Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry217_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (4, 5, 2)) threeSquaresUpgradeIsometry217Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 217 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry217 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 2)
  representative := 8
  change := threeSquaresUpgradeIsometry217Change
  checked := threeSquaresUpgradeIsometry217_checked

/-- The integral matrix for the three squares upgrade isometry 218 change computation. -/
def threeSquaresUpgradeIsometry218Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry218_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (4, 5, 3)) threeSquaresUpgradeIsometry218Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 218 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry218 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 3)
  representative := 7
  change := threeSquaresUpgradeIsometry218Change
  checked := threeSquaresUpgradeIsometry218_checked

/-- The integral matrix for the three squares upgrade isometry 219 change computation. -/
def threeSquaresUpgradeIsometry219Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry219_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (4, 5, 4)) threeSquaresUpgradeIsometry219Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 219 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry219 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 4)
  representative := 6
  change := threeSquaresUpgradeIsometry219Change
  checked := threeSquaresUpgradeIsometry219_checked

/-- The integral matrix for the three squares upgrade isometry 220 change computation. -/
def threeSquaresUpgradeIsometry220Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry220_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 1).code)
        (threeSquaresUpgradeMatrix (4, 5, 5)) threeSquaresUpgradeIsometry220Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 220 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry220 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 5)
  representative := 1
  change := threeSquaresUpgradeIsometry220Change
  checked := threeSquaresUpgradeIsometry220_checked

/-- The integral matrix for the three squares upgrade isometry 221 change computation. -/
def threeSquaresUpgradeIsometry221Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry221_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (4, 5, 6)) threeSquaresUpgradeIsometry221Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 221 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry221 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 6)
  representative := 6
  change := threeSquaresUpgradeIsometry221Change
  checked := threeSquaresUpgradeIsometry221_checked

/-- The integral matrix for the three squares upgrade isometry 222 change computation. -/
def threeSquaresUpgradeIsometry222Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry222_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (4, 5, 7)) threeSquaresUpgradeIsometry222Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 222 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry222 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 7)
  representative := 7
  change := threeSquaresUpgradeIsometry222Change
  checked := threeSquaresUpgradeIsometry222_checked

/-- The integral matrix for the three squares upgrade isometry 223 change computation. -/
def threeSquaresUpgradeIsometry223Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry223_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (4, 5, 8)) threeSquaresUpgradeIsometry223Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 223 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry223 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 8)
  representative := 8
  change := threeSquaresUpgradeIsometry223Change
  checked := threeSquaresUpgradeIsometry223_checked

/-- The integral matrix for the three squares upgrade isometry 224 change computation. -/
def threeSquaresUpgradeIsometry224Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry224_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (4, 5, 9)) threeSquaresUpgradeIsometry224Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 224 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry224 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 9)
  representative := 9
  change := threeSquaresUpgradeIsometry224Change
  checked := threeSquaresUpgradeIsometry224_checked

/-- The integral matrix for the three squares upgrade isometry 225 change computation. -/
def threeSquaresUpgradeIsometry225Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry225_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (4, 5, 10)) threeSquaresUpgradeIsometry225Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 225 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry225 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 5, 10)
  representative := 10
  change := threeSquaresUpgradeIsometry225Change
  checked := threeSquaresUpgradeIsometry225_checked

/-- The integral matrix for the three squares upgrade isometry 226 change computation. -/
def threeSquaresUpgradeIsometry226Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry226_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 6, 0)) threeSquaresUpgradeIsometry226Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 226 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry226 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 0)
  representative := 20
  change := threeSquaresUpgradeIsometry226Change
  checked := threeSquaresUpgradeIsometry226_checked

/-- The integral matrix for the three squares upgrade isometry 227 change computation. -/
def threeSquaresUpgradeIsometry227Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry227_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 6, 1)) threeSquaresUpgradeIsometry227Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 227 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry227 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 1)
  representative := 19
  change := threeSquaresUpgradeIsometry227Change
  checked := threeSquaresUpgradeIsometry227_checked

/-- The integral matrix for the three squares upgrade isometry 228 change computation. -/
def threeSquaresUpgradeIsometry228Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry228_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 6, 2)) threeSquaresUpgradeIsometry228Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 228 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry228 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 2)
  representative := 18
  change := threeSquaresUpgradeIsometry228Change
  checked := threeSquaresUpgradeIsometry228_checked

/-- The integral matrix for the three squares upgrade isometry 229 change computation. -/
def threeSquaresUpgradeIsometry229Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry229_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 6, 3)) threeSquaresUpgradeIsometry229Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 229 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry229 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 3)
  representative := 17
  change := threeSquaresUpgradeIsometry229Change
  checked := threeSquaresUpgradeIsometry229_checked

/-- The integral matrix for the three squares upgrade isometry 230 change computation. -/
def threeSquaresUpgradeIsometry230Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry230_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (4, 6, 4)) threeSquaresUpgradeIsometry230Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 230 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry230 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 4)
  representative := 16
  change := threeSquaresUpgradeIsometry230Change
  checked := threeSquaresUpgradeIsometry230_checked

/-- The integral matrix for the three squares upgrade isometry 231 change computation. -/
def threeSquaresUpgradeIsometry231Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry231_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (4, 6, 5)) threeSquaresUpgradeIsometry231Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 231 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry231 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 5)
  representative := 6
  change := threeSquaresUpgradeIsometry231Change
  checked := threeSquaresUpgradeIsometry231_checked

/-- The integral matrix for the three squares upgrade isometry 232 change computation. -/
def threeSquaresUpgradeIsometry232Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry232_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (4, 6, 6)) threeSquaresUpgradeIsometry232Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 232 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry232 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 6)
  representative := 16
  change := threeSquaresUpgradeIsometry232Change
  checked := threeSquaresUpgradeIsometry232_checked

/-- The integral matrix for the three squares upgrade isometry 233 change computation. -/
def threeSquaresUpgradeIsometry233Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry233_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 6, 7)) threeSquaresUpgradeIsometry233Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 233 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry233 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 7)
  representative := 17
  change := threeSquaresUpgradeIsometry233Change
  checked := threeSquaresUpgradeIsometry233_checked

/-- The integral matrix for the three squares upgrade isometry 234 change computation. -/
def threeSquaresUpgradeIsometry234Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry234_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 6, 8)) threeSquaresUpgradeIsometry234Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 234 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry234 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 8)
  representative := 18
  change := threeSquaresUpgradeIsometry234Change
  checked := threeSquaresUpgradeIsometry234_checked

/-- The integral matrix for the three squares upgrade isometry 235 change computation. -/
def threeSquaresUpgradeIsometry235Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry235_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 6, 9)) threeSquaresUpgradeIsometry235Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 235 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry235 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 9)
  representative := 19
  change := threeSquaresUpgradeIsometry235Change
  checked := threeSquaresUpgradeIsometry235_checked

/-- The integral matrix for the three squares upgrade isometry 236 change computation. -/
def threeSquaresUpgradeIsometry236Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry236_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 6, 10)) threeSquaresUpgradeIsometry236Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 236 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry236 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 6, 10)
  representative := 20
  change := threeSquaresUpgradeIsometry236Change
  checked := threeSquaresUpgradeIsometry236_checked

/-- The integral matrix for the three squares upgrade isometry 237 change computation. -/
def threeSquaresUpgradeIsometry237Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry237_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 7, 1)) threeSquaresUpgradeIsometry237Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 237 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry237 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry237Change
  checked := threeSquaresUpgradeIsometry237_checked

/-- The integral matrix for the three squares upgrade isometry 238 change computation. -/
def threeSquaresUpgradeIsometry238Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry238_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 7, 2)) threeSquaresUpgradeIsometry238Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 238 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry238 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry238Change
  checked := threeSquaresUpgradeIsometry238_checked

/-- The integral matrix for the three squares upgrade isometry 239 change computation. -/
def threeSquaresUpgradeIsometry239Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry239_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (4, 7, 3)) threeSquaresUpgradeIsometry239Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 239 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry239 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry239Change
  checked := threeSquaresUpgradeIsometry239_checked

/-- The integral matrix for the three squares upgrade isometry 240 change computation. -/
def threeSquaresUpgradeIsometry240Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry240_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 7, 4)) threeSquaresUpgradeIsometry240Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 240 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry240 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry240Change
  checked := threeSquaresUpgradeIsometry240_checked

/-- The integral matrix for the three squares upgrade isometry 241 change computation. -/
def threeSquaresUpgradeIsometry241Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry241_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (4, 7, 5)) threeSquaresUpgradeIsometry241Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 241 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry241 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry241Change
  checked := threeSquaresUpgradeIsometry241_checked

/-- The integral matrix for the three squares upgrade isometry 242 change computation. -/
def threeSquaresUpgradeIsometry242Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry242_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 7, 6)) threeSquaresUpgradeIsometry242Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 242 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry242 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry242Change
  checked := threeSquaresUpgradeIsometry242_checked

/-- The integral matrix for the three squares upgrade isometry 243 change computation. -/
def threeSquaresUpgradeIsometry243Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry243_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (4, 7, 7)) threeSquaresUpgradeIsometry243Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 243 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry243 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry243Change
  checked := threeSquaresUpgradeIsometry243_checked

/-- The integral matrix for the three squares upgrade isometry 244 change computation. -/
def threeSquaresUpgradeIsometry244Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry244_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 7, 8)) threeSquaresUpgradeIsometry244Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 244 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry244 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry244Change
  checked := threeSquaresUpgradeIsometry244_checked

/-- The integral matrix for the three squares upgrade isometry 245 change computation. -/
def threeSquaresUpgradeIsometry245Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry245_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 7, 9)) threeSquaresUpgradeIsometry245Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 245 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry245 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 7, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry245Change
  checked := threeSquaresUpgradeIsometry245_checked

/-- The integral matrix for the three squares upgrade isometry 246 change computation. -/
def threeSquaresUpgradeIsometry246Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry246_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 8, 1)) threeSquaresUpgradeIsometry246Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 246 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry246 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry246Change
  checked := threeSquaresUpgradeIsometry246_checked

/-- The integral matrix for the three squares upgrade isometry 247 change computation. -/
def threeSquaresUpgradeIsometry247Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry247_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (4, 8, 2)) threeSquaresUpgradeIsometry247Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 247 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry247 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry247Change
  checked := threeSquaresUpgradeIsometry247_checked

/-- The integral matrix for the three squares upgrade isometry 248 change computation. -/
def threeSquaresUpgradeIsometry248Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry248_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 8, 3)) threeSquaresUpgradeIsometry248Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 248 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry248 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry248Change
  checked := threeSquaresUpgradeIsometry248_checked

/-- The integral matrix for the three squares upgrade isometry 249 change computation. -/
def threeSquaresUpgradeIsometry249Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry249_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 8, 4)) threeSquaresUpgradeIsometry249Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 249 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry249 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry249Change
  checked := threeSquaresUpgradeIsometry249_checked

/-- The integral matrix for the three squares upgrade isometry 250 change computation. -/
def threeSquaresUpgradeIsometry250Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry250_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (4, 8, 5)) threeSquaresUpgradeIsometry250Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 250 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry250 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry250Change
  checked := threeSquaresUpgradeIsometry250_checked

/-- The integral matrix for the three squares upgrade isometry 251 change computation. -/
def threeSquaresUpgradeIsometry251Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry251_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 8, 6)) threeSquaresUpgradeIsometry251Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 251 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry251 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry251Change
  checked := threeSquaresUpgradeIsometry251_checked

/-- The integral matrix for the three squares upgrade isometry 252 change computation. -/
def threeSquaresUpgradeIsometry252Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry252_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 8, 7)) threeSquaresUpgradeIsometry252Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 252 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry252 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry252Change
  checked := threeSquaresUpgradeIsometry252_checked

/-- The integral matrix for the three squares upgrade isometry 253 change computation. -/
def threeSquaresUpgradeIsometry253Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry253_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (4, 8, 8)) threeSquaresUpgradeIsometry253Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 253 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry253 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry253Change
  checked := threeSquaresUpgradeIsometry253_checked

/-- The integral matrix for the three squares upgrade isometry 254 change computation. -/
def threeSquaresUpgradeIsometry254Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry254_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 8, 9)) threeSquaresUpgradeIsometry254Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 254 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry254 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 8, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry254Change
  checked := threeSquaresUpgradeIsometry254_checked

/-- The integral matrix for the three squares upgrade isometry 255 change computation. -/
def threeSquaresUpgradeIsometry255Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry255_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 9, 2)) threeSquaresUpgradeIsometry255Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 255 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry255 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry255Change
  checked := threeSquaresUpgradeIsometry255_checked

/-- The integral matrix for the three squares upgrade isometry 256 change computation. -/
def threeSquaresUpgradeIsometry256Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry256_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 9, 3)) threeSquaresUpgradeIsometry256Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 256 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry256 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry256Change
  checked := threeSquaresUpgradeIsometry256_checked

/-- The integral matrix for the three squares upgrade isometry 257 change computation. -/
def threeSquaresUpgradeIsometry257Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry257_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 9, 4)) threeSquaresUpgradeIsometry257Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 257 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry257 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry257Change
  checked := threeSquaresUpgradeIsometry257_checked

/-- The integral matrix for the three squares upgrade isometry 258 change computation. -/
def threeSquaresUpgradeIsometry258Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry258_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (4, 9, 5)) threeSquaresUpgradeIsometry258Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 258 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry258 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry258Change
  checked := threeSquaresUpgradeIsometry258_checked

/-- The integral matrix for the three squares upgrade isometry 259 change computation. -/
def threeSquaresUpgradeIsometry259Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry259_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 9, 6)) threeSquaresUpgradeIsometry259Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 259 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry259 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry259Change
  checked := threeSquaresUpgradeIsometry259_checked

/-- The integral matrix for the three squares upgrade isometry 260 change computation. -/
def threeSquaresUpgradeIsometry260Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry260_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 9, 7)) threeSquaresUpgradeIsometry260Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 260 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry260 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry260Change
  checked := threeSquaresUpgradeIsometry260_checked

/-- The integral matrix for the three squares upgrade isometry 261 change computation. -/
def threeSquaresUpgradeIsometry261Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry261_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 9, 8)) threeSquaresUpgradeIsometry261Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 261 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry261 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 9, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry261Change
  checked := threeSquaresUpgradeIsometry261_checked

/-- The integral matrix for the three squares upgrade isometry 262 change computation. -/
def threeSquaresUpgradeIsometry262Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry262_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 10, 4)) threeSquaresUpgradeIsometry262Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 262 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry262 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 10, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry262Change
  checked := threeSquaresUpgradeIsometry262_checked

/-- The integral matrix for the three squares upgrade isometry 263 change computation. -/
def threeSquaresUpgradeIsometry263Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry263_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (4, 10, 5)) threeSquaresUpgradeIsometry263Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 263 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry263 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 10, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry263Change
  checked := threeSquaresUpgradeIsometry263_checked

/-- The integral matrix for the three squares upgrade isometry 264 change computation. -/
def threeSquaresUpgradeIsometry264Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry264_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 10, 6)) threeSquaresUpgradeIsometry264Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 264 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry264 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 10, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry264Change
  checked := threeSquaresUpgradeIsometry264_checked

/-- The integral matrix for the three squares upgrade isometry 265 change computation. -/
def threeSquaresUpgradeIsometry265Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry265_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 0, 4)) threeSquaresUpgradeIsometry265Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 265 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry265 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 0, 4)
  representative := 10
  change := threeSquaresUpgradeIsometry265Change
  checked := threeSquaresUpgradeIsometry265_checked

/-- The integral matrix for the three squares upgrade isometry 266 change computation. -/
def threeSquaresUpgradeIsometry266Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry266_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (5, 0, 5)) threeSquaresUpgradeIsometry266Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 266 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry266 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 0, 5)
  representative := 5
  change := threeSquaresUpgradeIsometry266Change
  checked := threeSquaresUpgradeIsometry266_checked

/-- The integral matrix for the three squares upgrade isometry 267 change computation. -/
def threeSquaresUpgradeIsometry267Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry267_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (5, 0, 6)) threeSquaresUpgradeIsometry267Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 267 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry267 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 0, 6)
  representative := 10
  change := threeSquaresUpgradeIsometry267Change
  checked := threeSquaresUpgradeIsometry267_checked

/-- The integral matrix for the three squares upgrade isometry 268 change computation. -/
def threeSquaresUpgradeIsometry268Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry268_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 1, 2)) threeSquaresUpgradeIsometry268Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 268 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry268 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 2)
  representative := 15
  change := threeSquaresUpgradeIsometry268Change
  checked := threeSquaresUpgradeIsometry268_checked

/-- The integral matrix for the three squares upgrade isometry 269 change computation. -/
def threeSquaresUpgradeIsometry269Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry269_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 1, 3)) threeSquaresUpgradeIsometry269Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 269 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry269 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 3)
  representative := 13
  change := threeSquaresUpgradeIsometry269Change
  checked := threeSquaresUpgradeIsometry269_checked

/-- The integral matrix for the three squares upgrade isometry 270 change computation. -/
def threeSquaresUpgradeIsometry270Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry270_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 1, 4)) threeSquaresUpgradeIsometry270Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 270 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry270 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 4)
  representative := 9
  change := threeSquaresUpgradeIsometry270Change
  checked := threeSquaresUpgradeIsometry270_checked

/-- The integral matrix for the three squares upgrade isometry 271 change computation. -/
def threeSquaresUpgradeIsometry271Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry271_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 4).code)
        (threeSquaresUpgradeMatrix (5, 1, 5)) threeSquaresUpgradeIsometry271Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 271 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry271 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 5)
  representative := 4
  change := threeSquaresUpgradeIsometry271Change
  checked := threeSquaresUpgradeIsometry271_checked

/-- The integral matrix for the three squares upgrade isometry 272 change computation. -/
def threeSquaresUpgradeIsometry272Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry272_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (5, 1, 6)) threeSquaresUpgradeIsometry272Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 272 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry272 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 6)
  representative := 9
  change := threeSquaresUpgradeIsometry272Change
  checked := threeSquaresUpgradeIsometry272_checked

/-- The integral matrix for the three squares upgrade isometry 273 change computation. -/
def threeSquaresUpgradeIsometry273Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry273_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (5, 1, 7)) threeSquaresUpgradeIsometry273Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 273 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry273 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 7)
  representative := 13
  change := threeSquaresUpgradeIsometry273Change
  checked := threeSquaresUpgradeIsometry273_checked

/-- The integral matrix for the three squares upgrade isometry 274 change computation. -/
def threeSquaresUpgradeIsometry274Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry274_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 1, 8)) threeSquaresUpgradeIsometry274Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 274 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry274 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 1, 8)
  representative := 15
  change := threeSquaresUpgradeIsometry274Change
  checked := threeSquaresUpgradeIsometry274_checked

/-- The integral matrix for the three squares upgrade isometry 275 change computation. -/
def threeSquaresUpgradeIsometry275Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry275_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 15).code)
        (threeSquaresUpgradeMatrix (5, 2, 1)) threeSquaresUpgradeIsometry275Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 275 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry275 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 1)
  representative := 15
  change := threeSquaresUpgradeIsometry275Change
  checked := threeSquaresUpgradeIsometry275_checked

/-- The integral matrix for the three squares upgrade isometry 276 change computation. -/
def threeSquaresUpgradeIsometry276Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry276_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 14).code)
        (threeSquaresUpgradeMatrix (5, 2, 2)) threeSquaresUpgradeIsometry276Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 276 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry276 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 2)
  representative := 14
  change := threeSquaresUpgradeIsometry276Change
  checked := threeSquaresUpgradeIsometry276_checked

/-- The integral matrix for the three squares upgrade isometry 277 change computation. -/
def threeSquaresUpgradeIsometry277Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry277_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (5, 2, 3)) threeSquaresUpgradeIsometry277Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 277 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry277 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (5, 2, 3)
  representative := 12
  change := threeSquaresUpgradeIsometry277Change
  checked := threeSquaresUpgradeIsometry277_checked

/-- The integral matrix for the three squares upgrade isometry 278 change computation. -/
def threeSquaresUpgradeIsometry278Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry278_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (5, 2, 4)) threeSquaresUpgradeIsometry278Change =
      true :=
  by decide +kernel

end Freely290
