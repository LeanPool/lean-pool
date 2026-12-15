/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch01
public import LeanPool.Freely290.OneOneTwoEscalation.Part01.Batch06

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-fourteen extensions of the 112 seed

The coefficient box has 2477 positive raw codes, covered by 226 signed
representatives. Each representative has a checked `diag(1,1,2,m)` subform
with `16 ∤ m`. Only the finite initial values congruent to 14 modulo 16
need additional witnesses; the regular 112 theorem supplies the others.
-/


@[expose] public section

namespace Freely290

theorem oneOneTwoUpgradeLookup01At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At10 k).1))
            (oneOneTwoUpgradeMatrix (1, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 13), (220, 13),
    (219, 12), (220, 12), (221, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup01At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At11 k).1))
            (oneOneTwoUpgradeMatrix (1, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At12 k).1))
            (oneOneTwoUpgradeMatrix (1, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At13 k).1))
            (oneOneTwoUpgradeMatrix (1, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 01 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup01At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup01At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup01At14 k).1))
            (oneOneTwoUpgradeMatrix (1, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup02At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At00 k).1))
            (oneOneTwoUpgradeMatrix (2, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup02At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At01 k).1))
            (oneOneTwoUpgradeMatrix (2, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (225, 7), (224, 7), (223, 7),
    (222, 6), (223, 6), (224, 6), (225, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At02 k).1))
            (oneOneTwoUpgradeMatrix (2, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 15), (217, 15), (216, 15), (215, 15),
    (214, 15), (213, 14), (214, 14), (215, 14), (216, 14), (217, 14), (218, 14), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At03 k).1))
            (oneOneTwoUpgradeMatrix (2, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 15), (199, 15), (198, 15), (197, 15), (196, 15),
    (195, 15), (194, 14), (195, 14), (196, 14), (197, 14), (198, 14), (199, 14),
    (200, 14), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At04 k).1))
            (oneOneTwoUpgradeMatrix (2, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 15), (166, 15), (165, 15), (164, 15), (163, 15),
    (162, 15), (161, 15), (160, 14), (161, 14), (162, 14), (163, 14), (164, 14),
    (165, 14), (166, 14), (167, 14), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At05 k).1))
            (oneOneTwoUpgradeMatrix (2, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 15), (118, 15), (117, 15), (116, 15), (115, 15),
    (114, 15), (113, 15), (112, 14), (113, 14), (114, 14), (115, 14), (116, 14),
    (117, 14), (118, 14), (119, 14), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At06 k).1))
            (oneOneTwoUpgradeMatrix (2, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (59, 13), (58, 13), (57, 13), (56, 13), (55, 13), (54, 13),
    (53, 13), (52, 12), (53, 12), (54, 12), (55, 12), (56, 12), (57, 12), (58, 12),
    (59, 12), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At07 k).1))
            (oneOneTwoUpgradeMatrix (2, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 13), (118, 13), (117, 13), (116, 13), (115, 13),
    (114, 13), (113, 13), (112, 12), (113, 12), (114, 12), (115, 12), (116, 12),
    (117, 12), (118, 12), (119, 12), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At08 k).1))
            (oneOneTwoUpgradeMatrix (2, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 13), (166, 13), (165, 13), (164, 13), (163, 13),
    (162, 13), (161, 13), (160, 12), (161, 12), (162, 12), (163, 12), (164, 12),
    (165, 12), (166, 12), (167, 12), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At09 k).1))
            (oneOneTwoUpgradeMatrix (2, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 13), (199, 13), (198, 13), (197, 13), (196, 13),
    (195, 13), (194, 12), (195, 12), (196, 12), (197, 12), (198, 12), (199, 12),
    (200, 12), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At10 k).1))
            (oneOneTwoUpgradeMatrix (2, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 13), (217, 13), (216, 13), (215, 13),
    (214, 13), (213, 12), (214, 12), (215, 12), (216, 12), (217, 12), (218, 12), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At11 k).1))
            (oneOneTwoUpgradeMatrix (2, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (225, 5), (224, 5), (223, 5),
    (222, 4), (223, 4), (224, 4), (225, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup02At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At12 k).1))
            (oneOneTwoUpgradeMatrix (2, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup02At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At13 k).1))
            (oneOneTwoUpgradeMatrix (2, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 02 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup02At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup02At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup02At14 k).1))
            (oneOneTwoUpgradeMatrix (2, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup03At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At00 k).1))
            (oneOneTwoUpgradeMatrix (3, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 7), (220, 7),
    (219, 6), (220, 6), (221, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup03At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At01 k).1))
            (oneOneTwoUpgradeMatrix (3, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 7), (217, 7), (216, 7), (215, 7),
    (214, 7), (213, 6), (214, 6), (215, 6), (216, 6), (217, 6), (218, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At02 k).1))
            (oneOneTwoUpgradeMatrix (3, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (212, 7), (211, 7), (210, 7), (209, 7), (208, 7),
    (207, 7), (206, 6), (207, 6), (208, 6), (209, 6), (210, 6), (211, 6), (212, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At03 k).1))
            (oneOneTwoUpgradeMatrix (3, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 15), (192, 15), (191, 15), (190, 15), (189, 15),
    (188, 15), (187, 15), (186, 14), (187, 14), (188, 14), (189, 14), (190, 14),
    (191, 14), (192, 14), (193, 14), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At04 k).1))
            (oneOneTwoUpgradeMatrix (3, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 15), (158, 15), (157, 15), (156, 15), (155, 15), (154, 15),
    (153, 15), (152, 15), (151, 14), (152, 14), (153, 14), (154, 14), (155, 14),
    (156, 14), (157, 14), (158, 14), (159, 14), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At05 k).1))
            (oneOneTwoUpgradeMatrix (3, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 15), (110, 15), (109, 15), (108, 15), (107, 15), (106, 15),
    (105, 15), (104, 15), (103, 14), (104, 14), (105, 14), (106, 14), (107, 14),
    (108, 14), (109, 14), (110, 14), (111, 14), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At06 k).1))
            (oneOneTwoUpgradeMatrix (3, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (51, 13), (50, 13), (49, 13), (48, 13), (47, 13), (46, 13), (45, 13),
    (44, 13), (43, 12), (44, 12), (45, 12), (46, 12), (47, 12), (48, 12), (49, 12),
    (50, 12), (51, 12), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At07 k).1))
            (oneOneTwoUpgradeMatrix (3, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 13), (110, 13), (109, 13), (108, 13), (107, 13), (106, 13),
    (105, 13), (104, 13), (103, 12), (104, 12), (105, 12), (106, 12), (107, 12),
    (108, 12), (109, 12), (110, 12), (111, 12), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At08 k).1))
            (oneOneTwoUpgradeMatrix (3, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 13), (158, 13), (157, 13), (156, 13), (155, 13), (154, 13),
    (153, 13), (152, 13), (151, 12), (152, 12), (153, 12), (154, 12), (155, 12),
    (156, 12), (157, 12), (158, 12), (159, 12), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At09 k).1))
            (oneOneTwoUpgradeMatrix (3, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 13), (192, 13), (191, 13), (190, 13), (189, 13),
    (188, 13), (187, 13), (186, 12), (187, 12), (188, 12), (189, 12), (190, 12),
    (191, 12), (192, 12), (193, 12), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At10 k).1))
            (oneOneTwoUpgradeMatrix (3, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (212, 5), (211, 5), (210, 5), (209, 5), (208, 5),
    (207, 5), (206, 4), (207, 4), (208, 4), (209, 4), (210, 4), (211, 4), (212, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At11 k).1))
            (oneOneTwoUpgradeMatrix (3, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 5), (217, 5), (216, 5), (215, 5),
    (214, 5), (213, 4), (214, 4), (215, 4), (216, 4), (217, 4), (218, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup03At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At12 k).1))
            (oneOneTwoUpgradeMatrix (3, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (221, 5), (220, 5),
    (219, 4), (220, 4), (221, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup03At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At13 k).1))
            (oneOneTwoUpgradeMatrix (3, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 03 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup03At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup03At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (3, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup03At14 k).1))
            (oneOneTwoUpgradeMatrix (3, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup03At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup04At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At00 k).1))
            (oneOneTwoUpgradeMatrix (4, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 7), (204, 7), (203, 7),
    (202, 7), (201, 6), (202, 6), (203, 6), (204, 6), (205, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At01 k).1))
            (oneOneTwoUpgradeMatrix (4, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 7), (199, 7), (198, 7), (197, 7), (196, 7),
    (195, 7), (194, 6), (195, 6), (196, 6), (197, 6), (198, 6), (199, 6), (200, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At02 k).1))
            (oneOneTwoUpgradeMatrix (4, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 7), (192, 7), (191, 7), (190, 7), (189, 7), (188, 7),
    (187, 7), (186, 6), (187, 6), (188, 6), (189, 6), (190, 6), (191, 6), (192, 6),
    (193, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At03 k).1))
            (oneOneTwoUpgradeMatrix (4, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (185, 7), (184, 7), (183, 7), (182, 7), (181, 7), (180, 7), (179, 7),
    (178, 7), (177, 6), (178, 6), (179, 6), (180, 6), (181, 6), (182, 6), (183, 6),
    (184, 6), (185, 6), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At04 k).1))
            (oneOneTwoUpgradeMatrix (4, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 15), (149, 15), (148, 15), (147, 15), (146, 15), (145, 15), (144, 15),
    (143, 15), (142, 15), (141, 14), (142, 14), (143, 14), (144, 14), (145, 14),
    (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (0, 0)]

theorem oneOneTwoUpgradeLookup04At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At05 k).1))
            (oneOneTwoUpgradeMatrix (4, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 15), (101, 15), (100, 15), (99, 15), (98, 15), (97, 15), (96, 15),
    (95, 15), (94, 15), (93, 14), (94, 14), (95, 14), (96, 14), (97, 14), (98, 14),
    (99, 14), (100, 14), (101, 14), (102, 14), (0, 0)]

theorem oneOneTwoUpgradeLookup04At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At06 k).1))
            (oneOneTwoUpgradeMatrix (4, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (42, 13), (41, 13), (40, 13), (39, 13), (38, 13), (37, 13), (36, 13),
    (35, 13), (34, 13), (33, 12), (34, 12), (35, 12), (36, 12), (37, 12), (38, 12),
    (39, 12), (40, 12), (41, 12), (42, 12), (0, 0)]

theorem oneOneTwoUpgradeLookup04At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At07 k).1))
            (oneOneTwoUpgradeMatrix (4, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 13), (101, 13), (100, 13), (99, 13), (98, 13), (97, 13), (96, 13),
    (95, 13), (94, 13), (93, 12), (94, 12), (95, 12), (96, 12), (97, 12), (98, 12),
    (99, 12), (100, 12), (101, 12), (102, 12), (0, 0)]

theorem oneOneTwoUpgradeLookup04At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At08 k).1))
            (oneOneTwoUpgradeMatrix (4, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 13), (149, 13), (148, 13), (147, 13), (146, 13), (145, 13), (144, 13),
    (143, 13), (142, 13), (141, 12), (142, 12), (143, 12), (144, 12), (145, 12),
    (146, 12), (147, 12), (148, 12), (149, 12), (150, 12), (0, 0)]

theorem oneOneTwoUpgradeLookup04At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At09 k).1))
            (oneOneTwoUpgradeMatrix (4, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (185, 5), (184, 5), (183, 5), (182, 5), (181, 5), (180, 5), (179, 5),
    (178, 5), (177, 4), (178, 4), (179, 4), (180, 4), (181, 4), (182, 4), (183, 4),
    (184, 4), (185, 4), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At10 k).1))
            (oneOneTwoUpgradeMatrix (4, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (193, 5), (192, 5), (191, 5), (190, 5), (189, 5), (188, 5),
    (187, 5), (186, 4), (187, 4), (188, 4), (189, 4), (190, 4), (191, 4), (192, 4),
    (193, 4), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At11 k).1))
            (oneOneTwoUpgradeMatrix (4, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (200, 5), (199, 5), (198, 5), (197, 5), (196, 5),
    (195, 5), (194, 4), (195, 4), (196, 4), (197, 4), (198, 4), (199, 4), (200, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At12 k).1))
            (oneOneTwoUpgradeMatrix (4, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 5), (204, 5), (203, 5),
    (202, 5), (201, 4), (202, 4), (203, 4), (204, 4), (205, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup04At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At13 k).1))
            (oneOneTwoUpgradeMatrix (4, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 04 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup04At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup04At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (4, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup04At14 k).1))
            (oneOneTwoUpgradeMatrix (4, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup04At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 7), (175, 7),
    (174, 6), (175, 6), (176, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup05At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At00 k).1))
            (oneOneTwoUpgradeMatrix (5, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 7), (172, 7), (171, 7), (170, 7),
    (169, 7), (168, 6), (169, 6), (170, 6), (171, 6), (172, 6), (173, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At01 k).1))
            (oneOneTwoUpgradeMatrix (5, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 7), (166, 7), (165, 7), (164, 7), (163, 7), (162, 7),
    (161, 7), (160, 6), (161, 6), (162, 6), (163, 6), (164, 6), (165, 6), (166, 6),
    (167, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At02 k).1))
            (oneOneTwoUpgradeMatrix (5, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 7), (158, 7), (157, 7), (156, 7), (155, 7), (154, 7), (153, 7),
    (152, 7), (151, 6), (152, 6), (153, 6), (154, 6), (155, 6), (156, 6), (157, 6),
    (158, 6), (159, 6), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At03 k).1))
            (oneOneTwoUpgradeMatrix (5, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 7), (149, 7), (148, 7), (147, 7), (146, 7), (145, 7), (144, 7),
    (143, 7), (142, 7), (141, 6), (142, 6), (143, 6), (144, 6), (145, 6), (146, 6),
    (147, 6), (148, 6), (149, 6), (150, 6), (0, 0)]

theorem oneOneTwoUpgradeLookup05At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At04 k).1))
            (oneOneTwoUpgradeMatrix (5, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (140, 7), (139, 7), (138, 7), (137, 7), (136, 7), (135, 7), (134, 7),
    (133, 7), (132, 7), (131, 6), (132, 6), (133, 6), (134, 6), (135, 6), (136, 6),
    (137, 6), (138, 6), (139, 6), (140, 6), (0, 0)]

theorem oneOneTwoUpgradeLookup05At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At05 k).1))
            (oneOneTwoUpgradeMatrix (5, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 15), (91, 15), (90, 15), (89, 15), (88, 15), (87, 15), (86, 15), (85, 15),
    (84, 15), (83, 15), (82, 14), (83, 14), (84, 14), (85, 14), (86, 14), (87, 14),
    (88, 14), (89, 14), (90, 14), (91, 14), (92, 14)]

theorem oneOneTwoUpgradeLookup05At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At06 k).1))
            (oneOneTwoUpgradeMatrix (5, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 07 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At07 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(32, 13), (31, 13), (30, 13), (29, 13), (28, 13), (27, 13), (26, 13), (25, 13),
    (24, 13), (23, 13), (22, 12), (23, 12), (24, 12), (25, 12), (26, 12), (27, 12),
    (28, 12), (29, 12), (30, 12), (31, 12), (32, 12)]

theorem oneOneTwoUpgradeLookup05At07_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At07 k).1))
            (oneOneTwoUpgradeMatrix (5, 7, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 08 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At08 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 13), (91, 13), (90, 13), (89, 13), (88, 13), (87, 13), (86, 13), (85, 13),
    (84, 13), (83, 13), (82, 12), (83, 12), (84, 12), (85, 12), (86, 12), (87, 12),
    (88, 12), (89, 12), (90, 12), (91, 12), (92, 12)]

theorem oneOneTwoUpgradeLookup05At08_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At08 k).1))
            (oneOneTwoUpgradeMatrix (5, 8, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 09 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At09 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (140, 5), (139, 5), (138, 5), (137, 5), (136, 5), (135, 5), (134, 5),
    (133, 5), (132, 5), (131, 4), (132, 4), (133, 4), (134, 4), (135, 4), (136, 4),
    (137, 4), (138, 4), (139, 4), (140, 4), (0, 0)]

theorem oneOneTwoUpgradeLookup05At09_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At09 k).1))
            (oneOneTwoUpgradeMatrix (5, 9, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 10 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At10 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (150, 5), (149, 5), (148, 5), (147, 5), (146, 5), (145, 5), (144, 5),
    (143, 5), (142, 5), (141, 4), (142, 4), (143, 4), (144, 4), (145, 4), (146, 4),
    (147, 4), (148, 4), (149, 4), (150, 4), (0, 0)]

theorem oneOneTwoUpgradeLookup05At10_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At10 k).1))
            (oneOneTwoUpgradeMatrix (5, 10, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 11 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At11 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (159, 5), (158, 5), (157, 5), (156, 5), (155, 5), (154, 5), (153, 5),
    (152, 5), (151, 4), (152, 4), (153, 4), (154, 4), (155, 4), (156, 4), (157, 4),
    (158, 4), (159, 4), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At11_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At11 k).1))
            (oneOneTwoUpgradeMatrix (5, 11, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 12 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At12 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (167, 5), (166, 5), (165, 5), (164, 5), (163, 5), (162, 5),
    (161, 5), (160, 4), (161, 4), (162, 4), (163, 4), (164, 4), (165, 4), (166, 4),
    (167, 4), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At12_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At12 k).1))
            (oneOneTwoUpgradeMatrix (5, 12, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 13 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At13 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 5), (172, 5), (171, 5), (170, 5),
    (169, 5), (168, 4), (169, 4), (170, 4), (171, 4), (172, 4), (173, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup05At13_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 13, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At13 k).1))
            (oneOneTwoUpgradeMatrix (5, 13, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At13 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 05 14 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup05At14 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (176, 5), (175, 5),
    (174, 4), (175, 4), (176, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneOneTwoUpgradeLookup05At14_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (5, 14, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup05At14 k).1))
            (oneOneTwoUpgradeMatrix (5, 14, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup05At14 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 00 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At00 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 7), (129, 7), (128, 7),
    (127, 6), (128, 6), (129, 6), (130, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At00_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At00 k).1))
            (oneOneTwoUpgradeMatrix (6, 0, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 01 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At01 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (126, 7), (125, 7), (124, 7), (123, 7), (122, 7),
    (121, 7), (120, 6), (121, 6), (122, 6), (123, 6), (124, 6), (125, 6), (126, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At01_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At01 k).1))
            (oneOneTwoUpgradeMatrix (6, 1, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 02 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At02 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (119, 7), (118, 7), (117, 7), (116, 7), (115, 7), (114, 7),
    (113, 7), (112, 6), (113, 6), (114, 6), (115, 6), (116, 6), (117, 6), (118, 6),
    (119, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At02_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At02 k).1))
            (oneOneTwoUpgradeMatrix (6, 2, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 03 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At03 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (0, 0), (111, 7), (110, 7), (109, 7), (108, 7), (107, 7), (106, 7), (105, 7),
    (104, 7), (103, 6), (104, 6), (105, 6), (106, 6), (107, 6), (108, 6), (109, 6),
    (110, 6), (111, 6), (0, 0), (0, 0)]

theorem oneOneTwoUpgradeLookup06At03_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At03 k).1))
            (oneOneTwoUpgradeMatrix (6, 3, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 04 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At04 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(0, 0), (102, 7), (101, 7), (100, 7), (99, 7), (98, 7), (97, 7), (96, 7), (95, 7),
    (94, 7), (93, 6), (94, 6), (95, 6), (96, 6), (97, 6), (98, 6), (99, 6), (100, 6),
    (101, 6), (102, 6), (0, 0)]

theorem oneOneTwoUpgradeLookup06At04_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At04 k).1))
            (oneOneTwoUpgradeMatrix (6, 4, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 05 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At05 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(92, 7), (91, 7), (90, 7), (89, 7), (88, 7), (87, 7), (86, 7), (85, 7), (84, 7),
    (83, 7), (82, 6), (83, 6), (84, 6), (85, 6), (86, 6), (87, 6), (88, 6), (89, 6),
    (90, 6), (91, 6), (92, 6)]

theorem oneOneTwoUpgradeLookup06At05_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At05 k).1))
            (oneOneTwoUpgradeMatrix (6, 5, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one one two upgrade lookup 06 06 table for finite certificate replay. -/
def oneOneTwoUpgradeLookup06At06 : Fin 21 → (Fin 226 × Fin 16) :=
  ![(81, 7), (80, 7), (79, 7), (78, 7), (77, 7), (76, 7), (75, 7), (74, 7), (73, 7),
    (72, 7), (71, 6), (72, 6), (73, 6), (74, 6), (75, 6), (76, 6), (77, 6), (78, 6),
    (79, 6), (80, 6), (81, 6)]

theorem oneOneTwoUpgradeLookup06At06_checked :
    ∀ k : Fin 21,
      OneOneTwoUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneTwoUpgradeMatrix
              (oneOneTwoUpgradeRepresentativeCodes (oneOneTwoUpgradeLookup06At06 k).1))
            (oneOneTwoUpgradeMatrix (6, 6, k))
            (oneOneTwoUpgradeSignedPermutations (oneOneTwoUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

end Freely290
