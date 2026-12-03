/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch01
public import LeanPool.Freely290.ThreeSquaresEscalation.Part01.Batch03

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

/-- The three squares upgrade isometry 143 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry143 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 7)
  representative := 11
  change := threeSquaresUpgradeIsometry143Change
  checked := threeSquaresUpgradeIsometry143_checked

/-- The integral matrix for the three squares upgrade isometry 144 change computation. -/
def threeSquaresUpgradeIsometry144Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry144_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (3, 5, 8)) threeSquaresUpgradeIsometry144Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 144 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry144 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 8)
  representative := 12
  change := threeSquaresUpgradeIsometry144Change
  checked := threeSquaresUpgradeIsometry144_checked

/-- The integral matrix for the three squares upgrade isometry 145 change computation. -/
def threeSquaresUpgradeIsometry145Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry145_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (3, 5, 9)) threeSquaresUpgradeIsometry145Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 145 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry145 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 5, 9)
  representative := 13
  change := threeSquaresUpgradeIsometry145Change
  checked := threeSquaresUpgradeIsometry145_checked

/-- The integral matrix for the three squares upgrade isometry 146 change computation. -/
def threeSquaresUpgradeIsometry146Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry146_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 6, 1)) threeSquaresUpgradeIsometry146Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 146 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry146 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry146Change
  checked := threeSquaresUpgradeIsometry146_checked

/-- The integral matrix for the three squares upgrade isometry 147 change computation. -/
def threeSquaresUpgradeIsometry147Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry147_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 6, 2)) threeSquaresUpgradeIsometry147Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 147 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry147 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry147Change
  checked := threeSquaresUpgradeIsometry147_checked

/-- The integral matrix for the three squares upgrade isometry 148 change computation. -/
def threeSquaresUpgradeIsometry148Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry148_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 6, 3)) threeSquaresUpgradeIsometry148Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 148 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry148 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry148Change
  checked := threeSquaresUpgradeIsometry148_checked

/-- The integral matrix for the three squares upgrade isometry 149 change computation. -/
def threeSquaresUpgradeIsometry149Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry149_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (3, 6, 4)) threeSquaresUpgradeIsometry149Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 149 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry149 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry149Change
  checked := threeSquaresUpgradeIsometry149_checked

/-- The integral matrix for the three squares upgrade isometry 150 change computation. -/
def threeSquaresUpgradeIsometry150Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry150_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (3, 6, 5)) threeSquaresUpgradeIsometry150Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 150 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry150 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry150Change
  checked := threeSquaresUpgradeIsometry150_checked

/-- The integral matrix for the three squares upgrade isometry 151 change computation. -/
def threeSquaresUpgradeIsometry151Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry151_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (3, 6, 6)) threeSquaresUpgradeIsometry151Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 151 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry151 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry151Change
  checked := threeSquaresUpgradeIsometry151_checked

/-- The integral matrix for the three squares upgrade isometry 152 change computation. -/
def threeSquaresUpgradeIsometry152Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry152_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 6, 7)) threeSquaresUpgradeIsometry152Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 152 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry152 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry152Change
  checked := threeSquaresUpgradeIsometry152_checked

/-- The integral matrix for the three squares upgrade isometry 153 change computation. -/
def threeSquaresUpgradeIsometry153Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry153_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 6, 8)) threeSquaresUpgradeIsometry153Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 153 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry153 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry153Change
  checked := threeSquaresUpgradeIsometry153_checked

/-- The integral matrix for the three squares upgrade isometry 154 change computation. -/
def threeSquaresUpgradeIsometry154Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry154_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 6, 9)) threeSquaresUpgradeIsometry154Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 154 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry154 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 6, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry154Change
  checked := threeSquaresUpgradeIsometry154_checked

/-- The integral matrix for the three squares upgrade isometry 155 change computation. -/
def threeSquaresUpgradeIsometry155Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry155_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 7, 1)) threeSquaresUpgradeIsometry155Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 155 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry155 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 1)
  representative := 28
  change := threeSquaresUpgradeIsometry155Change
  checked := threeSquaresUpgradeIsometry155_checked

/-- The integral matrix for the three squares upgrade isometry 156 change computation. -/
def threeSquaresUpgradeIsometry156Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry156_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 7, 2)) threeSquaresUpgradeIsometry156Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 156 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry156 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 2)
  representative := 27
  change := threeSquaresUpgradeIsometry156Change
  checked := threeSquaresUpgradeIsometry156_checked

/-- The integral matrix for the three squares upgrade isometry 157 change computation. -/
def threeSquaresUpgradeIsometry157Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry157_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (3, 7, 3)) threeSquaresUpgradeIsometry157Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 157 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry157 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 3)
  representative := 26
  change := threeSquaresUpgradeIsometry157Change
  checked := threeSquaresUpgradeIsometry157_checked

/-- The integral matrix for the three squares upgrade isometry 158 change computation. -/
def threeSquaresUpgradeIsometry158Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry158_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 7, 4)) threeSquaresUpgradeIsometry158Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 158 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry158 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 4)
  representative := 21
  change := threeSquaresUpgradeIsometry158Change
  checked := threeSquaresUpgradeIsometry158_checked

/-- The integral matrix for the three squares upgrade isometry 159 change computation. -/
def threeSquaresUpgradeIsometry159Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry159_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 11).code)
        (threeSquaresUpgradeMatrix (3, 7, 5)) threeSquaresUpgradeIsometry159Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 159 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry159 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 5)
  representative := 11
  change := threeSquaresUpgradeIsometry159Change
  checked := threeSquaresUpgradeIsometry159_checked

/-- The integral matrix for the three squares upgrade isometry 160 change computation. -/
def threeSquaresUpgradeIsometry160Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry160_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (3, 7, 6)) threeSquaresUpgradeIsometry160Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 160 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry160 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 6)
  representative := 21
  change := threeSquaresUpgradeIsometry160Change
  checked := threeSquaresUpgradeIsometry160_checked

/-- The integral matrix for the three squares upgrade isometry 161 change computation. -/
def threeSquaresUpgradeIsometry161Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry161_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 26).code)
        (threeSquaresUpgradeMatrix (3, 7, 7)) threeSquaresUpgradeIsometry161Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 161 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry161 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 7)
  representative := 26
  change := threeSquaresUpgradeIsometry161Change
  checked := threeSquaresUpgradeIsometry161_checked

/-- The integral matrix for the three squares upgrade isometry 162 change computation. -/
def threeSquaresUpgradeIsometry162Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry162_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 7, 8)) threeSquaresUpgradeIsometry162Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 162 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry162 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 8)
  representative := 27
  change := threeSquaresUpgradeIsometry162Change
  checked := threeSquaresUpgradeIsometry162_checked

/-- The integral matrix for the three squares upgrade isometry 163 change computation. -/
def threeSquaresUpgradeIsometry163Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry163_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 7, 9)) threeSquaresUpgradeIsometry163Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 163 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry163 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 7, 9)
  representative := 28
  change := threeSquaresUpgradeIsometry163Change
  checked := threeSquaresUpgradeIsometry163_checked

/-- The integral matrix for the three squares upgrade isometry 164 change computation. -/
def threeSquaresUpgradeIsometry164Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry164_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (3, 8, 2)) threeSquaresUpgradeIsometry164Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 164 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry164 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 2)
  representative := 29
  change := threeSquaresUpgradeIsometry164Change
  checked := threeSquaresUpgradeIsometry164_checked

/-- The integral matrix for the three squares upgrade isometry 165 change computation. -/
def threeSquaresUpgradeIsometry165Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry165_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 8, 3)) threeSquaresUpgradeIsometry165Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 165 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry165 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 3)
  representative := 27
  change := threeSquaresUpgradeIsometry165Change
  checked := threeSquaresUpgradeIsometry165_checked

/-- The integral matrix for the three squares upgrade isometry 166 change computation. -/
def threeSquaresUpgradeIsometry166Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry166_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 8, 4)) threeSquaresUpgradeIsometry166Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 166 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry166 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 4)
  representative := 22
  change := threeSquaresUpgradeIsometry166Change
  checked := threeSquaresUpgradeIsometry166_checked

/-- The integral matrix for the three squares upgrade isometry 167 change computation. -/
def threeSquaresUpgradeIsometry167Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry167_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 12).code)
        (threeSquaresUpgradeMatrix (3, 8, 5)) threeSquaresUpgradeIsometry167Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 167 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry167 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 5)
  representative := 12
  change := threeSquaresUpgradeIsometry167Change
  checked := threeSquaresUpgradeIsometry167_checked

/-- The integral matrix for the three squares upgrade isometry 168 change computation. -/
def threeSquaresUpgradeIsometry168Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry168_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (3, 8, 6)) threeSquaresUpgradeIsometry168Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 168 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry168 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 6)
  representative := 22
  change := threeSquaresUpgradeIsometry168Change
  checked := threeSquaresUpgradeIsometry168_checked

/-- The integral matrix for the three squares upgrade isometry 169 change computation. -/
def threeSquaresUpgradeIsometry169Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry169_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 27).code)
        (threeSquaresUpgradeMatrix (3, 8, 7)) threeSquaresUpgradeIsometry169Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 169 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry169 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 7)
  representative := 27
  change := threeSquaresUpgradeIsometry169Change
  checked := threeSquaresUpgradeIsometry169_checked

/-- The integral matrix for the three squares upgrade isometry 170 change computation. -/
def threeSquaresUpgradeIsometry170Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry170_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 29).code)
        (threeSquaresUpgradeMatrix (3, 8, 8)) threeSquaresUpgradeIsometry170Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 170 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry170 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 8, 8)
  representative := 29
  change := threeSquaresUpgradeIsometry170Change
  checked := threeSquaresUpgradeIsometry170_checked

/-- The integral matrix for the three squares upgrade isometry 171 change computation. -/
def threeSquaresUpgradeIsometry171Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry171_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 9, 3)) threeSquaresUpgradeIsometry171Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 171 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry171 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 9, 3)
  representative := 28
  change := threeSquaresUpgradeIsometry171Change
  checked := threeSquaresUpgradeIsometry171_checked

/-- The integral matrix for the three squares upgrade isometry 172 change computation. -/
def threeSquaresUpgradeIsometry172Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry172_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 9, 4)) threeSquaresUpgradeIsometry172Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 172 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry172 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 9, 4)
  representative := 23
  change := threeSquaresUpgradeIsometry172Change
  checked := threeSquaresUpgradeIsometry172_checked

/-- The integral matrix for the three squares upgrade isometry 173 change computation. -/
def threeSquaresUpgradeIsometry173Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry173_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 13).code)
        (threeSquaresUpgradeMatrix (3, 9, 5)) threeSquaresUpgradeIsometry173Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 173 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry173 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 9, 5)
  representative := 13
  change := threeSquaresUpgradeIsometry173Change
  checked := threeSquaresUpgradeIsometry173_checked

/-- The integral matrix for the three squares upgrade isometry 174 change computation. -/
def threeSquaresUpgradeIsometry174Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry174_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (3, 9, 6)) threeSquaresUpgradeIsometry174Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 174 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry174 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 9, 6)
  representative := 23
  change := threeSquaresUpgradeIsometry174Change
  checked := threeSquaresUpgradeIsometry174_checked

/-- The integral matrix for the three squares upgrade isometry 175 change computation. -/
def threeSquaresUpgradeIsometry175Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry175_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 28).code)
        (threeSquaresUpgradeMatrix (3, 9, 7)) threeSquaresUpgradeIsometry175Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 175 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry175 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (3, 9, 7)
  representative := 28
  change := threeSquaresUpgradeIsometry175Change
  checked := threeSquaresUpgradeIsometry175_checked

/-- The integral matrix for the three squares upgrade isometry 176 change computation. -/
def threeSquaresUpgradeIsometry176Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry176_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 0, 4)) threeSquaresUpgradeIsometry176Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 176 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry176 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 0, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry176Change
  checked := threeSquaresUpgradeIsometry176_checked

/-- The integral matrix for the three squares upgrade isometry 177 change computation. -/
def threeSquaresUpgradeIsometry177Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry177_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (4, 0, 5)) threeSquaresUpgradeIsometry177Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 177 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry177 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 0, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry177Change
  checked := threeSquaresUpgradeIsometry177_checked

/-- The integral matrix for the three squares upgrade isometry 178 change computation. -/
def threeSquaresUpgradeIsometry178Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry178_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 0, 6)) threeSquaresUpgradeIsometry178Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 178 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry178 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 0, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry178Change
  checked := threeSquaresUpgradeIsometry178_checked

/-- The integral matrix for the three squares upgrade isometry 179 change computation. -/
def threeSquaresUpgradeIsometry179Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry179_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 1, 2)) threeSquaresUpgradeIsometry179Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 179 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry179 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 2)
  representative := 25
  change := threeSquaresUpgradeIsometry179Change
  checked := threeSquaresUpgradeIsometry179_checked

/-- The integral matrix for the three squares upgrade isometry 180 change computation. -/
def threeSquaresUpgradeIsometry180Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry180_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 1, 3)) threeSquaresUpgradeIsometry180Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 180 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry180 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 3)
  representative := 23
  change := threeSquaresUpgradeIsometry180Change
  checked := threeSquaresUpgradeIsometry180_checked

/-- The integral matrix for the three squares upgrade isometry 181 change computation. -/
def threeSquaresUpgradeIsometry181Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry181_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 1, 4)) threeSquaresUpgradeIsometry181Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 181 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry181 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 4)
  representative := 19
  change := threeSquaresUpgradeIsometry181Change
  checked := threeSquaresUpgradeIsometry181_checked

/-- The integral matrix for the three squares upgrade isometry 182 change computation. -/
def threeSquaresUpgradeIsometry182Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry182_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 9).code)
        (threeSquaresUpgradeMatrix (4, 1, 5)) threeSquaresUpgradeIsometry182Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 182 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry182 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 5)
  representative := 9
  change := threeSquaresUpgradeIsometry182Change
  checked := threeSquaresUpgradeIsometry182_checked

/-- The integral matrix for the three squares upgrade isometry 183 change computation. -/
def threeSquaresUpgradeIsometry183Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry183_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 1, 6)) threeSquaresUpgradeIsometry183Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 183 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry183 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 6)
  representative := 19
  change := threeSquaresUpgradeIsometry183Change
  checked := threeSquaresUpgradeIsometry183_checked

/-- The integral matrix for the three squares upgrade isometry 184 change computation. -/
def threeSquaresUpgradeIsometry184Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry184_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 1, 7)) threeSquaresUpgradeIsometry184Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 184 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry184 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 7)
  representative := 23
  change := threeSquaresUpgradeIsometry184Change
  checked := threeSquaresUpgradeIsometry184_checked

/-- The integral matrix for the three squares upgrade isometry 185 change computation. -/
def threeSquaresUpgradeIsometry185Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry185_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 1, 8)) threeSquaresUpgradeIsometry185Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 185 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry185 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 1, 8)
  representative := 25
  change := threeSquaresUpgradeIsometry185Change
  checked := threeSquaresUpgradeIsometry185_checked

/-- The integral matrix for the three squares upgrade isometry 186 change computation. -/
def threeSquaresUpgradeIsometry186Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry186_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 2, 1)) threeSquaresUpgradeIsometry186Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 186 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry186 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 1)
  representative := 25
  change := threeSquaresUpgradeIsometry186Change
  checked := threeSquaresUpgradeIsometry186_checked

/-- The integral matrix for the three squares upgrade isometry 187 change computation. -/
def threeSquaresUpgradeIsometry187Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry187_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (4, 2, 2)) threeSquaresUpgradeIsometry187Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 187 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry187 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 2)
  representative := 24
  change := threeSquaresUpgradeIsometry187Change
  checked := threeSquaresUpgradeIsometry187_checked

/-- The integral matrix for the three squares upgrade isometry 188 change computation. -/
def threeSquaresUpgradeIsometry188Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry188_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 2, 3)) threeSquaresUpgradeIsometry188Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 188 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry188 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 3)
  representative := 22
  change := threeSquaresUpgradeIsometry188Change
  checked := threeSquaresUpgradeIsometry188_checked

/-- The integral matrix for the three squares upgrade isometry 189 change computation. -/
def threeSquaresUpgradeIsometry189Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry189_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 2, 4)) threeSquaresUpgradeIsometry189Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 189 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry189 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 4)
  representative := 18
  change := threeSquaresUpgradeIsometry189Change
  checked := threeSquaresUpgradeIsometry189_checked

/-- The integral matrix for the three squares upgrade isometry 190 change computation. -/
def threeSquaresUpgradeIsometry190Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry190_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 8).code)
        (threeSquaresUpgradeMatrix (4, 2, 5)) threeSquaresUpgradeIsometry190Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 190 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry190 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 5)
  representative := 8
  change := threeSquaresUpgradeIsometry190Change
  checked := threeSquaresUpgradeIsometry190_checked

/-- The integral matrix for the three squares upgrade isometry 191 change computation. -/
def threeSquaresUpgradeIsometry191Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry191_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 2, 6)) threeSquaresUpgradeIsometry191Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 191 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry191 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 6)
  representative := 18
  change := threeSquaresUpgradeIsometry191Change
  checked := threeSquaresUpgradeIsometry191_checked

/-- The integral matrix for the three squares upgrade isometry 192 change computation. -/
def threeSquaresUpgradeIsometry192Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry192_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 2, 7)) threeSquaresUpgradeIsometry192Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 192 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry192 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 7)
  representative := 22
  change := threeSquaresUpgradeIsometry192Change
  checked := threeSquaresUpgradeIsometry192_checked

/-- The integral matrix for the three squares upgrade isometry 193 change computation. -/
def threeSquaresUpgradeIsometry193Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry193_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 24).code)
        (threeSquaresUpgradeMatrix (4, 2, 8)) threeSquaresUpgradeIsometry193Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 193 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry193 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 8)
  representative := 24
  change := threeSquaresUpgradeIsometry193Change
  checked := threeSquaresUpgradeIsometry193_checked

/-- The integral matrix for the three squares upgrade isometry 194 change computation. -/
def threeSquaresUpgradeIsometry194Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry194_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 25).code)
        (threeSquaresUpgradeMatrix (4, 2, 9)) threeSquaresUpgradeIsometry194Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 194 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry194 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 2, 9)
  representative := 25
  change := threeSquaresUpgradeIsometry194Change
  checked := threeSquaresUpgradeIsometry194_checked

/-- The integral matrix for the three squares upgrade isometry 195 change computation. -/
def threeSquaresUpgradeIsometry195Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry195_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 3, 1)) threeSquaresUpgradeIsometry195Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 195 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry195 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 1)
  representative := 23
  change := threeSquaresUpgradeIsometry195Change
  checked := threeSquaresUpgradeIsometry195_checked

/-- The integral matrix for the three squares upgrade isometry 196 change computation. -/
def threeSquaresUpgradeIsometry196Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry196_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 3, 2)) threeSquaresUpgradeIsometry196Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 196 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry196 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 2)
  representative := 22
  change := threeSquaresUpgradeIsometry196Change
  checked := threeSquaresUpgradeIsometry196_checked

/-- The integral matrix for the three squares upgrade isometry 197 change computation. -/
def threeSquaresUpgradeIsometry197Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry197_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (4, 3, 3)) threeSquaresUpgradeIsometry197Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 197 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry197 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 3)
  representative := 21
  change := threeSquaresUpgradeIsometry197Change
  checked := threeSquaresUpgradeIsometry197_checked

/-- The integral matrix for the three squares upgrade isometry 198 change computation. -/
def threeSquaresUpgradeIsometry198Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, -1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry198_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 3, 4)) threeSquaresUpgradeIsometry198Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 198 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry198 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 4)
  representative := 17
  change := threeSquaresUpgradeIsometry198Change
  checked := threeSquaresUpgradeIsometry198_checked

/-- The integral matrix for the three squares upgrade isometry 199 change computation. -/
def threeSquaresUpgradeIsometry199Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry199_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 7).code)
        (threeSquaresUpgradeMatrix (4, 3, 5)) threeSquaresUpgradeIsometry199Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 199 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry199 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 5)
  representative := 7
  change := threeSquaresUpgradeIsometry199Change
  checked := threeSquaresUpgradeIsometry199_checked

/-- The integral matrix for the three squares upgrade isometry 200 change computation. -/
def threeSquaresUpgradeIsometry200Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry200_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 3, 6)) threeSquaresUpgradeIsometry200Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 200 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry200 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 6)
  representative := 17
  change := threeSquaresUpgradeIsometry200Change
  checked := threeSquaresUpgradeIsometry200_checked

/-- The integral matrix for the three squares upgrade isometry 201 change computation. -/
def threeSquaresUpgradeIsometry201Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry201_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 21).code)
        (threeSquaresUpgradeMatrix (4, 3, 7)) threeSquaresUpgradeIsometry201Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 201 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry201 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 7)
  representative := 21
  change := threeSquaresUpgradeIsometry201Change
  checked := threeSquaresUpgradeIsometry201_checked

/-- The integral matrix for the three squares upgrade isometry 202 change computation. -/
def threeSquaresUpgradeIsometry202Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry202_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 22).code)
        (threeSquaresUpgradeMatrix (4, 3, 8)) threeSquaresUpgradeIsometry202Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 202 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry202 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 8)
  representative := 22
  change := threeSquaresUpgradeIsometry202Change
  checked := threeSquaresUpgradeIsometry202_checked

/-- The integral matrix for the three squares upgrade isometry 203 change computation. -/
def threeSquaresUpgradeIsometry203Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry203_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 23).code)
        (threeSquaresUpgradeMatrix (4, 3, 9)) threeSquaresUpgradeIsometry203Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 203 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry203 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 3, 9)
  representative := 23
  change := threeSquaresUpgradeIsometry203Change
  checked := threeSquaresUpgradeIsometry203_checked

/-- The integral matrix for the three squares upgrade isometry 204 change computation. -/
def threeSquaresUpgradeIsometry204Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry204_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (4, 4, 0)) threeSquaresUpgradeIsometry204Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 204 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry204 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 0)
  representative := 20
  change := threeSquaresUpgradeIsometry204Change
  checked := threeSquaresUpgradeIsometry204_checked

/-- The integral matrix for the three squares upgrade isometry 205 change computation. -/
def threeSquaresUpgradeIsometry205Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry205_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 19).code)
        (threeSquaresUpgradeMatrix (4, 4, 1)) threeSquaresUpgradeIsometry205Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 205 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry205 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 1)
  representative := 19
  change := threeSquaresUpgradeIsometry205Change
  checked := threeSquaresUpgradeIsometry205_checked

/-- The integral matrix for the three squares upgrade isometry 206 change computation. -/
def threeSquaresUpgradeIsometry206Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry206_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 18).code)
        (threeSquaresUpgradeMatrix (4, 4, 2)) threeSquaresUpgradeIsometry206Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 206 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry206 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 2)
  representative := 18
  change := threeSquaresUpgradeIsometry206Change
  checked := threeSquaresUpgradeIsometry206_checked

/-- The integral matrix for the three squares upgrade isometry 207 change computation. -/
def threeSquaresUpgradeIsometry207Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry207_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 17).code)
        (threeSquaresUpgradeMatrix (4, 4, 3)) threeSquaresUpgradeIsometry207Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 207 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry207 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 3)
  representative := 17
  change := threeSquaresUpgradeIsometry207Change
  checked := threeSquaresUpgradeIsometry207_checked

/-- The integral matrix for the three squares upgrade isometry 208 change computation. -/
def threeSquaresUpgradeIsometry208Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry208_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (4, 4, 4)) threeSquaresUpgradeIsometry208Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 208 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry208 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 4)
  representative := 16
  change := threeSquaresUpgradeIsometry208Change
  checked := threeSquaresUpgradeIsometry208_checked

/-- The integral matrix for the three squares upgrade isometry 209 change computation. -/
def threeSquaresUpgradeIsometry209Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry209_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 6).code)
        (threeSquaresUpgradeMatrix (4, 4, 5)) threeSquaresUpgradeIsometry209Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 209 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry209 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 5)
  representative := 6
  change := threeSquaresUpgradeIsometry209Change
  checked := threeSquaresUpgradeIsometry209_checked

/-- The integral matrix for the three squares upgrade isometry 210 change computation. -/
def threeSquaresUpgradeIsometry210Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry210_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 16).code)
        (threeSquaresUpgradeMatrix (4, 4, 6)) threeSquaresUpgradeIsometry210Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 210 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry210 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (4, 4, 6)
  representative := 16
  change := threeSquaresUpgradeIsometry210Change
  checked := threeSquaresUpgradeIsometry210_checked

/-- The integral matrix for the three squares upgrade isometry 211 change computation. -/
def threeSquaresUpgradeIsometry211Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

end Freely290
