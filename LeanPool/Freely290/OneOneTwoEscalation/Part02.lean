/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01

public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-fourteen extensions of the 112 seed

The coefficient box has 2477 positive raw codes, covered by 226 signed
representatives. Each representative has a checked `diag(1,1,2,m)` subform
with `16 ∤ m`. Only the finite initial values congruent to 14 modulo 16
need additional witnesses; the regular 112 theorem supplies the others.
-/


@[expose] public section

namespace Freely290

theorem oneOneTwoUpgradeLookup13At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At03 k).1))
            (oneOneTwoUpgradeMatrix (13, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 11), (204, 11), (203, 11),
    (202, 11), (201, 10), (202, 10), (203, 10), (204, 10), (205, 10), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At04 k).1))
            (oneOneTwoUpgradeMatrix (13, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 11), (172, 11), (171, 11), (170, 11),
    (169, 11), (168, 10), (169, 10), (170, 10), (171, 10), (172, 10), (173, 10), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At05 k).1))
            (oneOneTwoUpgradeMatrix (13, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 11), (125, 11), (124, 11), (123, 11), (122, 11),
    (121, 11), (120, 10), (121, 10), (122, 10), (123, 10), (124, 10), (125, 10),
    (126, 10), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At06 k).1))
            (oneOneTwoUpgradeMatrix (13, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (66, 9), (65, 9), (64, 9), (63, 9), (62, 9), (61, 9),
    (60, 8), (61, 8), (62, 8), (63, 8), (64, 8), (65, 8), (66, 8), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At07 k).1))
            (oneOneTwoUpgradeMatrix (13, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 9), (125, 9), (124, 9), (123, 9), (122, 9),
    (121, 9), (120, 8), (121, 8), (122, 8), (123, 8), (124, 8), (125, 8), (126, 8),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At08 k).1))
            (oneOneTwoUpgradeMatrix (13, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 9), (172, 9), (171, 9), (170, 9),
    (169, 9), (168, 8), (169, 8), (170, 8), (171, 8), (172, 8), (173, 8), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At09 k).1))
            (oneOneTwoUpgradeMatrix (13, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 9), (204, 9), (203, 9),
    (202, 9), (201, 8), (202, 8), (203, 8), (204, 8), (205, 8), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup13At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At10 k).1))
            (oneOneTwoUpgradeMatrix (13, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 9), (220, 9),
    (219, 8), (220, 8), (221, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At11 k).1))
            (oneOneTwoUpgradeMatrix (13, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At12 k).1))
            (oneOneTwoUpgradeMatrix (13, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At13 k).1))
            (oneOneTwoUpgradeMatrix (13, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 13 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup13At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup13At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup13At14 k).1))
            (oneOneTwoUpgradeMatrix (13, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup13At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At00 k).1))
            (oneOneTwoUpgradeMatrix (14, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At01 k).1))
            (oneOneTwoUpgradeMatrix (14, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At02 k).1))
            (oneOneTwoUpgradeMatrix (14, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At03 k).1))
            (oneOneTwoUpgradeMatrix (14, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At04 k).1))
            (oneOneTwoUpgradeMatrix (14, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 11), (175, 11),
    (174, 10), (175, 10), (176, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup14At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At05 k).1))
            (oneOneTwoUpgradeMatrix (14, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 11), (129, 11),
    (128, 11), (127, 10), (128, 10), (129, 10), (130, 10), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup14At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At06 k).1))
            (oneOneTwoUpgradeMatrix (14, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 9), (69, 9), (68, 9),
    (67, 8), (68, 8), (69, 8), (70, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At07 k).1))
            (oneOneTwoUpgradeMatrix (14, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 9), (129, 9), (128, 9),
    (127, 8), (128, 8), (129, 8), (130, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup14At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At08 k).1))
            (oneOneTwoUpgradeMatrix (14, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 9), (175, 9),
    (174, 8), (175, 8), (176, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At09 k).1))
            (oneOneTwoUpgradeMatrix (14, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At10 k).1))
            (oneOneTwoUpgradeMatrix (14, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At11 k).1))
            (oneOneTwoUpgradeMatrix (14, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At12 k).1))
            (oneOneTwoUpgradeMatrix (14, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At13 k).1))
            (oneOneTwoUpgradeMatrix (14, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 14 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup14At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup14At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup14At14 k).1))
            (oneOneTwoUpgradeMatrix (14, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup14At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup block 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock00 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup00At00, oneOneTwoUpgradeLookup00At01, oneOneTwoUpgradeLookup00At02,
    oneOneTwoUpgradeLookup00At03, oneOneTwoUpgradeLookup00At04, oneOneTwoUpgradeLookup00At05,
    oneOneTwoUpgradeLookup00At06, oneOneTwoUpgradeLookup00At07, oneOneTwoUpgradeLookup00At08,
    oneOneTwoUpgradeLookup00At09, oneOneTwoUpgradeLookup00At10, oneOneTwoUpgradeLookup00At11,
    oneOneTwoUpgradeLookup00At12, oneOneTwoUpgradeLookup00At13, oneOneTwoUpgradeLookup00At14]

/-- The one one two upgrade lookup block 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock01 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup01At00, oneOneTwoUpgradeLookup01At01, oneOneTwoUpgradeLookup01At02,
    oneOneTwoUpgradeLookup01At03, oneOneTwoUpgradeLookup01At04, oneOneTwoUpgradeLookup01At05,
    oneOneTwoUpgradeLookup01At06, oneOneTwoUpgradeLookup01At07, oneOneTwoUpgradeLookup01At08,
    oneOneTwoUpgradeLookup01At09, oneOneTwoUpgradeLookup01At10, oneOneTwoUpgradeLookup01At11,
    oneOneTwoUpgradeLookup01At12, oneOneTwoUpgradeLookup01At13, oneOneTwoUpgradeLookup01At14]

/-- The one one two upgrade lookup block 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock02 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup02At00, oneOneTwoUpgradeLookup02At01, oneOneTwoUpgradeLookup02At02,
    oneOneTwoUpgradeLookup02At03, oneOneTwoUpgradeLookup02At04, oneOneTwoUpgradeLookup02At05,
    oneOneTwoUpgradeLookup02At06, oneOneTwoUpgradeLookup02At07, oneOneTwoUpgradeLookup02At08,
    oneOneTwoUpgradeLookup02At09, oneOneTwoUpgradeLookup02At10, oneOneTwoUpgradeLookup02At11,
    oneOneTwoUpgradeLookup02At12, oneOneTwoUpgradeLookup02At13, oneOneTwoUpgradeLookup02At14]

/-- The one one two upgrade lookup block 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock03 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup03At00, oneOneTwoUpgradeLookup03At01, oneOneTwoUpgradeLookup03At02,
    oneOneTwoUpgradeLookup03At03, oneOneTwoUpgradeLookup03At04, oneOneTwoUpgradeLookup03At05,
    oneOneTwoUpgradeLookup03At06, oneOneTwoUpgradeLookup03At07, oneOneTwoUpgradeLookup03At08,
    oneOneTwoUpgradeLookup03At09, oneOneTwoUpgradeLookup03At10, oneOneTwoUpgradeLookup03At11,
    oneOneTwoUpgradeLookup03At12, oneOneTwoUpgradeLookup03At13, oneOneTwoUpgradeLookup03At14]

/-- The one one two upgrade lookup block 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock04 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup04At00, oneOneTwoUpgradeLookup04At01, oneOneTwoUpgradeLookup04At02,
    oneOneTwoUpgradeLookup04At03, oneOneTwoUpgradeLookup04At04, oneOneTwoUpgradeLookup04At05,
    oneOneTwoUpgradeLookup04At06, oneOneTwoUpgradeLookup04At07, oneOneTwoUpgradeLookup04At08,
    oneOneTwoUpgradeLookup04At09, oneOneTwoUpgradeLookup04At10, oneOneTwoUpgradeLookup04At11,
    oneOneTwoUpgradeLookup04At12, oneOneTwoUpgradeLookup04At13, oneOneTwoUpgradeLookup04At14]

/-- The one one two upgrade lookup block 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock05 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup05At00, oneOneTwoUpgradeLookup05At01, oneOneTwoUpgradeLookup05At02,
    oneOneTwoUpgradeLookup05At03, oneOneTwoUpgradeLookup05At04, oneOneTwoUpgradeLookup05At05,
    oneOneTwoUpgradeLookup05At06, oneOneTwoUpgradeLookup05At07, oneOneTwoUpgradeLookup05At08,
    oneOneTwoUpgradeLookup05At09, oneOneTwoUpgradeLookup05At10, oneOneTwoUpgradeLookup05At11,
    oneOneTwoUpgradeLookup05At12, oneOneTwoUpgradeLookup05At13, oneOneTwoUpgradeLookup05At14]

/-- The one one two upgrade lookup block 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock06 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup06At00, oneOneTwoUpgradeLookup06At01, oneOneTwoUpgradeLookup06At02,
    oneOneTwoUpgradeLookup06At03, oneOneTwoUpgradeLookup06At04, oneOneTwoUpgradeLookup06At05,
    oneOneTwoUpgradeLookup06At06, oneOneTwoUpgradeLookup06At07, oneOneTwoUpgradeLookup06At08,
    oneOneTwoUpgradeLookup06At09, oneOneTwoUpgradeLookup06At10, oneOneTwoUpgradeLookup06At11,
    oneOneTwoUpgradeLookup06At12, oneOneTwoUpgradeLookup06At13, oneOneTwoUpgradeLookup06At14]

/-- The one one two upgrade lookup block 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock07 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup07At00, oneOneTwoUpgradeLookup07At01, oneOneTwoUpgradeLookup07At02,
    oneOneTwoUpgradeLookup07At03, oneOneTwoUpgradeLookup07At04, oneOneTwoUpgradeLookup07At05,
    oneOneTwoUpgradeLookup07At06, oneOneTwoUpgradeLookup07At07, oneOneTwoUpgradeLookup07At08,
    oneOneTwoUpgradeLookup07At09, oneOneTwoUpgradeLookup07At10, oneOneTwoUpgradeLookup07At11,
    oneOneTwoUpgradeLookup07At12, oneOneTwoUpgradeLookup07At13, oneOneTwoUpgradeLookup07At14]

/-- The one one two upgrade lookup block 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock08 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup08At00, oneOneTwoUpgradeLookup08At01, oneOneTwoUpgradeLookup08At02,
    oneOneTwoUpgradeLookup08At03, oneOneTwoUpgradeLookup08At04, oneOneTwoUpgradeLookup08At05,
    oneOneTwoUpgradeLookup08At06, oneOneTwoUpgradeLookup08At07, oneOneTwoUpgradeLookup08At08,
    oneOneTwoUpgradeLookup08At09, oneOneTwoUpgradeLookup08At10, oneOneTwoUpgradeLookup08At11,
    oneOneTwoUpgradeLookup08At12, oneOneTwoUpgradeLookup08At13, oneOneTwoUpgradeLookup08At14]

/-- The one one two upgrade lookup block 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock09 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup09At00, oneOneTwoUpgradeLookup09At01, oneOneTwoUpgradeLookup09At02,
    oneOneTwoUpgradeLookup09At03, oneOneTwoUpgradeLookup09At04, oneOneTwoUpgradeLookup09At05,
    oneOneTwoUpgradeLookup09At06, oneOneTwoUpgradeLookup09At07, oneOneTwoUpgradeLookup09At08,
    oneOneTwoUpgradeLookup09At09, oneOneTwoUpgradeLookup09At10, oneOneTwoUpgradeLookup09At11,
    oneOneTwoUpgradeLookup09At12, oneOneTwoUpgradeLookup09At13, oneOneTwoUpgradeLookup09At14]

/-- The one one two upgrade lookup block 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock10 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup10At00, oneOneTwoUpgradeLookup10At01, oneOneTwoUpgradeLookup10At02,
    oneOneTwoUpgradeLookup10At03, oneOneTwoUpgradeLookup10At04, oneOneTwoUpgradeLookup10At05,
    oneOneTwoUpgradeLookup10At06, oneOneTwoUpgradeLookup10At07, oneOneTwoUpgradeLookup10At08,
    oneOneTwoUpgradeLookup10At09, oneOneTwoUpgradeLookup10At10, oneOneTwoUpgradeLookup10At11,
    oneOneTwoUpgradeLookup10At12, oneOneTwoUpgradeLookup10At13, oneOneTwoUpgradeLookup10At14]

/-- The one one two upgrade lookup block 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock11 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup11At00, oneOneTwoUpgradeLookup11At01, oneOneTwoUpgradeLookup11At02,
    oneOneTwoUpgradeLookup11At03, oneOneTwoUpgradeLookup11At04, oneOneTwoUpgradeLookup11At05,
    oneOneTwoUpgradeLookup11At06, oneOneTwoUpgradeLookup11At07, oneOneTwoUpgradeLookup11At08,
    oneOneTwoUpgradeLookup11At09, oneOneTwoUpgradeLookup11At10, oneOneTwoUpgradeLookup11At11,
    oneOneTwoUpgradeLookup11At12, oneOneTwoUpgradeLookup11At13, oneOneTwoUpgradeLookup11At14]

/-- The one one two upgrade lookup block 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock12 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup12At00, oneOneTwoUpgradeLookup12At01, oneOneTwoUpgradeLookup12At02,
    oneOneTwoUpgradeLookup12At03, oneOneTwoUpgradeLookup12At04, oneOneTwoUpgradeLookup12At05,
    oneOneTwoUpgradeLookup12At06, oneOneTwoUpgradeLookup12At07, oneOneTwoUpgradeLookup12At08,
    oneOneTwoUpgradeLookup12At09, oneOneTwoUpgradeLookup12At10, oneOneTwoUpgradeLookup12At11,
    oneOneTwoUpgradeLookup12At12, oneOneTwoUpgradeLookup12At13, oneOneTwoUpgradeLookup12At14]

/-- The one one two upgrade lookup block 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock13 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup13At00, oneOneTwoUpgradeLookup13At01, oneOneTwoUpgradeLookup13At02,
    oneOneTwoUpgradeLookup13At03, oneOneTwoUpgradeLookup13At04, oneOneTwoUpgradeLookup13At05,
    oneOneTwoUpgradeLookup13At06, oneOneTwoUpgradeLookup13At07, oneOneTwoUpgradeLookup13At08,
    oneOneTwoUpgradeLookup13At09, oneOneTwoUpgradeLookup13At10, oneOneTwoUpgradeLookup13At11,
    oneOneTwoUpgradeLookup13At12, oneOneTwoUpgradeLookup13At13, oneOneTwoUpgradeLookup13At14]

/-- The one one two upgrade lookup block 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookupBlock14 : Fin 15 → (Fin 21 → (Fin 226 × Fin 16)) :=
  ![oneOneTwoUpgradeLookup14At00, oneOneTwoUpgradeLookup14At01, oneOneTwoUpgradeLookup14At02,
    oneOneTwoUpgradeLookup14At03, oneOneTwoUpgradeLookup14At04, oneOneTwoUpgradeLookup14At05,
    oneOneTwoUpgradeLookup14At06, oneOneTwoUpgradeLookup14At07, oneOneTwoUpgradeLookup14At08,
    oneOneTwoUpgradeLookup14At09, oneOneTwoUpgradeLookup14At10, oneOneTwoUpgradeLookup14At11,
    oneOneTwoUpgradeLookup14At12, oneOneTwoUpgradeLookup14At13, oneOneTwoUpgradeLookup14At14]

/-- The one one two upgrade lookup table for finite certificate replay. -/
def oneOneTwoUpgradeLookup : Fin 15 → Fin 15 → Fin 21 → (Fin 226 × Fin 16) :=
  ![oneOneTwoUpgradeLookupBlock00, oneOneTwoUpgradeLookupBlock01,
    oneOneTwoUpgradeLookupBlock02, oneOneTwoUpgradeLookupBlock03,
    oneOneTwoUpgradeLookupBlock04, oneOneTwoUpgradeLookupBlock05,
    oneOneTwoUpgradeLookupBlock06, oneOneTwoUpgradeLookupBlock07,
    oneOneTwoUpgradeLookupBlock08, oneOneTwoUpgradeLookupBlock09,
    oneOneTwoUpgradeLookupBlock10, oneOneTwoUpgradeLookupBlock11,
    oneOneTwoUpgradeLookupBlock12, oneOneTwoUpgradeLookupBlock13,
    oneOneTwoUpgradeLookupBlock14]

private theorem oneOneTwoUpgradeLookupRow00_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (0, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 0 j k).1))
            (oneOneTwoUpgradeMatrix (0, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 0 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup00At00_checked
  · exact oneOneTwoUpgradeLookup00At01_checked
  · exact oneOneTwoUpgradeLookup00At02_checked
  · exact oneOneTwoUpgradeLookup00At03_checked
  · exact oneOneTwoUpgradeLookup00At04_checked
  · exact oneOneTwoUpgradeLookup00At05_checked
  · exact oneOneTwoUpgradeLookup00At06_checked
  · exact oneOneTwoUpgradeLookup00At07_checked
  · exact oneOneTwoUpgradeLookup00At08_checked
  · exact oneOneTwoUpgradeLookup00At09_checked
  · exact oneOneTwoUpgradeLookup00At10_checked
  · exact oneOneTwoUpgradeLookup00At11_checked
  · exact oneOneTwoUpgradeLookup00At12_checked
  · exact oneOneTwoUpgradeLookup00At13_checked
  · exact oneOneTwoUpgradeLookup00At14_checked

private theorem oneOneTwoUpgradeLookupRow01_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 1 j k).1))
            (oneOneTwoUpgradeMatrix (1, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 1 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup01At00_checked
  · exact oneOneTwoUpgradeLookup01At01_checked
  · exact oneOneTwoUpgradeLookup01At02_checked
  · exact oneOneTwoUpgradeLookup01At03_checked
  · exact oneOneTwoUpgradeLookup01At04_checked
  · exact oneOneTwoUpgradeLookup01At05_checked
  · exact oneOneTwoUpgradeLookup01At06_checked
  · exact oneOneTwoUpgradeLookup01At07_checked
  · exact oneOneTwoUpgradeLookup01At08_checked
  · exact oneOneTwoUpgradeLookup01At09_checked
  · exact oneOneTwoUpgradeLookup01At10_checked
  · exact oneOneTwoUpgradeLookup01At11_checked
  · exact oneOneTwoUpgradeLookup01At12_checked
  · exact oneOneTwoUpgradeLookup01At13_checked
  · exact oneOneTwoUpgradeLookup01At14_checked

private theorem oneOneTwoUpgradeLookupRow02_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 2 j k).1))
            (oneOneTwoUpgradeMatrix (2, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 2 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup02At00_checked
  · exact oneOneTwoUpgradeLookup02At01_checked
  · exact oneOneTwoUpgradeLookup02At02_checked
  · exact oneOneTwoUpgradeLookup02At03_checked
  · exact oneOneTwoUpgradeLookup02At04_checked
  · exact oneOneTwoUpgradeLookup02At05_checked
  · exact oneOneTwoUpgradeLookup02At06_checked
  · exact oneOneTwoUpgradeLookup02At07_checked
  · exact oneOneTwoUpgradeLookup02At08_checked
  · exact oneOneTwoUpgradeLookup02At09_checked
  · exact oneOneTwoUpgradeLookup02At10_checked
  · exact oneOneTwoUpgradeLookup02At11_checked
  · exact oneOneTwoUpgradeLookup02At12_checked
  · exact oneOneTwoUpgradeLookup02At13_checked
  · exact oneOneTwoUpgradeLookup02At14_checked

private theorem oneOneTwoUpgradeLookupRow03_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 3 j k).1))
            (oneOneTwoUpgradeMatrix (3, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 3 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup03At00_checked
  · exact oneOneTwoUpgradeLookup03At01_checked
  · exact oneOneTwoUpgradeLookup03At02_checked
  · exact oneOneTwoUpgradeLookup03At03_checked
  · exact oneOneTwoUpgradeLookup03At04_checked
  · exact oneOneTwoUpgradeLookup03At05_checked
  · exact oneOneTwoUpgradeLookup03At06_checked
  · exact oneOneTwoUpgradeLookup03At07_checked
  · exact oneOneTwoUpgradeLookup03At08_checked
  · exact oneOneTwoUpgradeLookup03At09_checked
  · exact oneOneTwoUpgradeLookup03At10_checked
  · exact oneOneTwoUpgradeLookup03At11_checked
  · exact oneOneTwoUpgradeLookup03At12_checked
  · exact oneOneTwoUpgradeLookup03At13_checked
  · exact oneOneTwoUpgradeLookup03At14_checked

private theorem oneOneTwoUpgradeLookupRow04_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 4 j k).1))
            (oneOneTwoUpgradeMatrix (4, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 4 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup04At00_checked
  · exact oneOneTwoUpgradeLookup04At01_checked
  · exact oneOneTwoUpgradeLookup04At02_checked
  · exact oneOneTwoUpgradeLookup04At03_checked
  · exact oneOneTwoUpgradeLookup04At04_checked
  · exact oneOneTwoUpgradeLookup04At05_checked
  · exact oneOneTwoUpgradeLookup04At06_checked
  · exact oneOneTwoUpgradeLookup04At07_checked
  · exact oneOneTwoUpgradeLookup04At08_checked
  · exact oneOneTwoUpgradeLookup04At09_checked
  · exact oneOneTwoUpgradeLookup04At10_checked
  · exact oneOneTwoUpgradeLookup04At11_checked
  · exact oneOneTwoUpgradeLookup04At12_checked
  · exact oneOneTwoUpgradeLookup04At13_checked
  · exact oneOneTwoUpgradeLookup04At14_checked

private theorem oneOneTwoUpgradeLookupRow05_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 5 j k).1))
            (oneOneTwoUpgradeMatrix (5, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 5 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup05At00_checked
  · exact oneOneTwoUpgradeLookup05At01_checked
  · exact oneOneTwoUpgradeLookup05At02_checked
  · exact oneOneTwoUpgradeLookup05At03_checked
  · exact oneOneTwoUpgradeLookup05At04_checked
  · exact oneOneTwoUpgradeLookup05At05_checked
  · exact oneOneTwoUpgradeLookup05At06_checked
  · exact oneOneTwoUpgradeLookup05At07_checked
  · exact oneOneTwoUpgradeLookup05At08_checked
  · exact oneOneTwoUpgradeLookup05At09_checked
  · exact oneOneTwoUpgradeLookup05At10_checked
  · exact oneOneTwoUpgradeLookup05At11_checked
  · exact oneOneTwoUpgradeLookup05At12_checked
  · exact oneOneTwoUpgradeLookup05At13_checked
  · exact oneOneTwoUpgradeLookup05At14_checked

private theorem oneOneTwoUpgradeLookupRow06_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 6 j k).1))
            (oneOneTwoUpgradeMatrix (6, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 6 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup06At00_checked
  · exact oneOneTwoUpgradeLookup06At01_checked
  · exact oneOneTwoUpgradeLookup06At02_checked
  · exact oneOneTwoUpgradeLookup06At03_checked
  · exact oneOneTwoUpgradeLookup06At04_checked
  · exact oneOneTwoUpgradeLookup06At05_checked
  · exact oneOneTwoUpgradeLookup06At06_checked
  · exact oneOneTwoUpgradeLookup06At07_checked
  · exact oneOneTwoUpgradeLookup06At08_checked
  · exact oneOneTwoUpgradeLookup06At09_checked
  · exact oneOneTwoUpgradeLookup06At10_checked
  · exact oneOneTwoUpgradeLookup06At11_checked
  · exact oneOneTwoUpgradeLookup06At12_checked
  · exact oneOneTwoUpgradeLookup06At13_checked
  · exact oneOneTwoUpgradeLookup06At14_checked

private theorem oneOneTwoUpgradeLookupRow07_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (7, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 7 j k).1))
            (oneOneTwoUpgradeMatrix (7, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 7 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup07At00_checked
  · exact oneOneTwoUpgradeLookup07At01_checked
  · exact oneOneTwoUpgradeLookup07At02_checked
  · exact oneOneTwoUpgradeLookup07At03_checked
  · exact oneOneTwoUpgradeLookup07At04_checked
  · exact oneOneTwoUpgradeLookup07At05_checked
  · exact oneOneTwoUpgradeLookup07At06_checked
  · exact oneOneTwoUpgradeLookup07At07_checked
  · exact oneOneTwoUpgradeLookup07At08_checked
  · exact oneOneTwoUpgradeLookup07At09_checked
  · exact oneOneTwoUpgradeLookup07At10_checked
  · exact oneOneTwoUpgradeLookup07At11_checked
  · exact oneOneTwoUpgradeLookup07At12_checked
  · exact oneOneTwoUpgradeLookup07At13_checked
  · exact oneOneTwoUpgradeLookup07At14_checked

private theorem oneOneTwoUpgradeLookupRow08_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (8, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 8 j k).1))
            (oneOneTwoUpgradeMatrix (8, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 8 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup08At00_checked
  · exact oneOneTwoUpgradeLookup08At01_checked
  · exact oneOneTwoUpgradeLookup08At02_checked
  · exact oneOneTwoUpgradeLookup08At03_checked
  · exact oneOneTwoUpgradeLookup08At04_checked
  · exact oneOneTwoUpgradeLookup08At05_checked
  · exact oneOneTwoUpgradeLookup08At06_checked
  · exact oneOneTwoUpgradeLookup08At07_checked
  · exact oneOneTwoUpgradeLookup08At08_checked
  · exact oneOneTwoUpgradeLookup08At09_checked
  · exact oneOneTwoUpgradeLookup08At10_checked
  · exact oneOneTwoUpgradeLookup08At11_checked
  · exact oneOneTwoUpgradeLookup08At12_checked
  · exact oneOneTwoUpgradeLookup08At13_checked
  · exact oneOneTwoUpgradeLookup08At14_checked

private theorem oneOneTwoUpgradeLookupRow09_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (9, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 9 j k).1))
            (oneOneTwoUpgradeMatrix (9, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 9 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup09At00_checked
  · exact oneOneTwoUpgradeLookup09At01_checked
  · exact oneOneTwoUpgradeLookup09At02_checked
  · exact oneOneTwoUpgradeLookup09At03_checked
  · exact oneOneTwoUpgradeLookup09At04_checked
  · exact oneOneTwoUpgradeLookup09At05_checked
  · exact oneOneTwoUpgradeLookup09At06_checked
  · exact oneOneTwoUpgradeLookup09At07_checked
  · exact oneOneTwoUpgradeLookup09At08_checked
  · exact oneOneTwoUpgradeLookup09At09_checked
  · exact oneOneTwoUpgradeLookup09At10_checked
  · exact oneOneTwoUpgradeLookup09At11_checked
  · exact oneOneTwoUpgradeLookup09At12_checked
  · exact oneOneTwoUpgradeLookup09At13_checked
  · exact oneOneTwoUpgradeLookup09At14_checked

private theorem oneOneTwoUpgradeLookupRow10_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (10, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 10 j k).1))
            (oneOneTwoUpgradeMatrix (10, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 10 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup10At00_checked
  · exact oneOneTwoUpgradeLookup10At01_checked
  · exact oneOneTwoUpgradeLookup10At02_checked
  · exact oneOneTwoUpgradeLookup10At03_checked
  · exact oneOneTwoUpgradeLookup10At04_checked
  · exact oneOneTwoUpgradeLookup10At05_checked
  · exact oneOneTwoUpgradeLookup10At06_checked
  · exact oneOneTwoUpgradeLookup10At07_checked
  · exact oneOneTwoUpgradeLookup10At08_checked
  · exact oneOneTwoUpgradeLookup10At09_checked
  · exact oneOneTwoUpgradeLookup10At10_checked
  · exact oneOneTwoUpgradeLookup10At11_checked
  · exact oneOneTwoUpgradeLookup10At12_checked
  · exact oneOneTwoUpgradeLookup10At13_checked
  · exact oneOneTwoUpgradeLookup10At14_checked

private theorem oneOneTwoUpgradeLookupRow11_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (11, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 11 j k).1))
            (oneOneTwoUpgradeMatrix (11, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 11 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup11At00_checked
  · exact oneOneTwoUpgradeLookup11At01_checked
  · exact oneOneTwoUpgradeLookup11At02_checked
  · exact oneOneTwoUpgradeLookup11At03_checked
  · exact oneOneTwoUpgradeLookup11At04_checked
  · exact oneOneTwoUpgradeLookup11At05_checked
  · exact oneOneTwoUpgradeLookup11At06_checked
  · exact oneOneTwoUpgradeLookup11At07_checked
  · exact oneOneTwoUpgradeLookup11At08_checked
  · exact oneOneTwoUpgradeLookup11At09_checked
  · exact oneOneTwoUpgradeLookup11At10_checked
  · exact oneOneTwoUpgradeLookup11At11_checked
  · exact oneOneTwoUpgradeLookup11At12_checked
  · exact oneOneTwoUpgradeLookup11At13_checked
  · exact oneOneTwoUpgradeLookup11At14_checked

private theorem oneOneTwoUpgradeLookupRow12_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (12, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 12 j k).1))
            (oneOneTwoUpgradeMatrix (12, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 12 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup12At00_checked
  · exact oneOneTwoUpgradeLookup12At01_checked
  · exact oneOneTwoUpgradeLookup12At02_checked
  · exact oneOneTwoUpgradeLookup12At03_checked
  · exact oneOneTwoUpgradeLookup12At04_checked
  · exact oneOneTwoUpgradeLookup12At05_checked
  · exact oneOneTwoUpgradeLookup12At06_checked
  · exact oneOneTwoUpgradeLookup12At07_checked
  · exact oneOneTwoUpgradeLookup12At08_checked
  · exact oneOneTwoUpgradeLookup12At09_checked
  · exact oneOneTwoUpgradeLookup12At10_checked
  · exact oneOneTwoUpgradeLookup12At11_checked
  · exact oneOneTwoUpgradeLookup12At12_checked
  · exact oneOneTwoUpgradeLookup12At13_checked
  · exact oneOneTwoUpgradeLookup12At14_checked

private theorem oneOneTwoUpgradeLookupRow13_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (13, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 13 j k).1))
            (oneOneTwoUpgradeMatrix (13, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 13 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup13At00_checked
  · exact oneOneTwoUpgradeLookup13At01_checked
  · exact oneOneTwoUpgradeLookup13At02_checked
  · exact oneOneTwoUpgradeLookup13At03_checked
  · exact oneOneTwoUpgradeLookup13At04_checked
  · exact oneOneTwoUpgradeLookup13At05_checked
  · exact oneOneTwoUpgradeLookup13At06_checked
  · exact oneOneTwoUpgradeLookup13At07_checked
  · exact oneOneTwoUpgradeLookup13At08_checked
  · exact oneOneTwoUpgradeLookup13At09_checked
  · exact oneOneTwoUpgradeLookup13At10_checked
  · exact oneOneTwoUpgradeLookup13At11_checked
  · exact oneOneTwoUpgradeLookup13At12_checked
  · exact oneOneTwoUpgradeLookup13At13_checked
  · exact oneOneTwoUpgradeLookup13At14_checked

private theorem oneOneTwoUpgradeLookupRow14_checked (j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (14, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup 14 j k).1))
            (oneOneTwoUpgradeMatrix (14, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup 14 j k).2) =
          true := by
  fin_cases j
  · exact oneOneTwoUpgradeLookup14At00_checked
  · exact oneOneTwoUpgradeLookup14At01_checked
  · exact oneOneTwoUpgradeLookup14At02_checked
  · exact oneOneTwoUpgradeLookup14At03_checked
  · exact oneOneTwoUpgradeLookup14At04_checked
  · exact oneOneTwoUpgradeLookup14At05_checked
  · exact oneOneTwoUpgradeLookup14At06_checked
  · exact oneOneTwoUpgradeLookup14At07_checked
  · exact oneOneTwoUpgradeLookup14At08_checked
  · exact oneOneTwoUpgradeLookup14At09_checked
  · exact oneOneTwoUpgradeLookup14At10_checked
  · exact oneOneTwoUpgradeLookup14At11_checked
  · exact oneOneTwoUpgradeLookup14At12_checked
  · exact oneOneTwoUpgradeLookup14At13_checked
  · exact oneOneTwoUpgradeLookup14At14_checked

/-- Direct indices and small finite checks cover every positive code. -/
theorem oneOneTwoUpgradeLookup_checked (i j : Fin 15) :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup i j k).1))
            (oneOneTwoUpgradeMatrix (i, j, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup i j k).2) =
          true := by
  fin_cases i
  · exact oneOneTwoUpgradeLookupRow00_checked j
  · exact oneOneTwoUpgradeLookupRow01_checked j
  · exact oneOneTwoUpgradeLookupRow02_checked j
  · exact oneOneTwoUpgradeLookupRow03_checked j
  · exact oneOneTwoUpgradeLookupRow04_checked j
  · exact oneOneTwoUpgradeLookupRow05_checked j
  · exact oneOneTwoUpgradeLookupRow06_checked j
  · exact oneOneTwoUpgradeLookupRow07_checked j
  · exact oneOneTwoUpgradeLookupRow08_checked j
  · exact oneOneTwoUpgradeLookupRow09_checked j
  · exact oneOneTwoUpgradeLookupRow10_checked j
  · exact oneOneTwoUpgradeLookupRow11_checked j
  · exact oneOneTwoUpgradeLookupRow12_checked j
  · exact oneOneTwoUpgradeLookupRow13_checked j
  · exact oneOneTwoUpgradeLookupRow14_checked j

/-- Every positive truant-fourteen extension of the 112 seed in this box is universal. -/
theorem oneOneTwoUpgrade_universal (c : OneOneTwoUpgradeCode)
    (hc : OneOneTwoUpgradeValid c) : Universal (oneOneTwoUpgradeForm c) :=
  by
  have h := oneOneTwoUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_universal_iff h).mpr
      (oneOneTwoUpgradeRepresentative_universal
        (oneOneTwoUpgradeLookup c.1 c.2.1 c.2.2).1)

end Freely290
