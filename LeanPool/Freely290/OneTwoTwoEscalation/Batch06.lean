/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoTwoEscalation.Batch01
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch04
public import LeanPool.Freely290.OneTwoTwoEscalation.Batch05

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-seven extensions of the 122 seed

Most representatives contain a diagonal 122 tail whose fourth coefficient
is not divisible by eight. The remaining representatives use an integral
coset of three squares. Both arguments give infinite tails, and the finite
initial witnesses below are checked separately in the kernel.
-/


@[expose] public section

namespace Freely290

theorem oneTwoTwoUpgradeLookup08At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At08 k).1))
            (oneTwoTwoUpgradeMatrix (8, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (98, 1), (97, 1), (96, 1), (95, 1), (90, 9), (84, 8), (90, 8),
    (95, 0), (96, 0), (97, 0), (98, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At09 k).1))
            (oneTwoTwoUpgradeMatrix (8, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (101, 1), (100, 1), (99, 1), (96, 9), (91, 9), (85, 8), (91, 8),
    (96, 8), (99, 0), (100, 0), (101, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At10 k).1))
            (oneTwoTwoUpgradeMatrix (8, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (102, 1), (100, 9), (97, 9), (92, 9), (86, 8), (92, 8),
    (97, 8), (100, 8), (102, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At11 k).1))
            (oneTwoTwoUpgradeMatrix (8, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (101, 9), (98, 9), (93, 9), (87, 8), (93, 8), (98, 8),
    (101, 8), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At12 k).1))
            (oneTwoTwoUpgradeMatrix (8, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (94, 9), (88, 8), (94, 8), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At13 k).1))
            (oneTwoTwoUpgradeMatrix (8, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 08 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup08At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup08At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (8, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup08At14 k).1))
            (oneTwoTwoUpgradeMatrix (8, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup08At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At00 k).1))
            (oneTwoTwoUpgradeMatrix (9, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At01 k).1))
            (oneTwoTwoUpgradeMatrix (9, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At02 k).1))
            (oneTwoTwoUpgradeMatrix (9, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (114, 11), (111, 11), (107, 10), (111, 10),
    (114, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At03 k).1))
            (oneTwoTwoUpgradeMatrix (9, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (115, 3), (113, 11), (110, 11), (106, 10), (110, 10),
    (113, 10), (115, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At04 k).1))
            (oneTwoTwoUpgradeMatrix (9, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (114, 3), (113, 3), (112, 3), (109, 11), (105, 10), (109, 10),
    (112, 2), (113, 2), (114, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At05 k).1))
            (oneTwoTwoUpgradeMatrix (9, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (111, 3), (110, 3), (109, 3), (108, 3), (104, 10), (108, 2),
    (109, 2), (110, 2), (111, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At06 k).1))
            (oneTwoTwoUpgradeMatrix (9, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (107, 1), (106, 1), (105, 1), (104, 1), (103, 0), (104, 0),
    (105, 0), (106, 0), (107, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At07 k).1))
            (oneTwoTwoUpgradeMatrix (9, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (111, 1), (110, 1), (109, 1), (108, 1), (104, 8), (108, 0),
    (109, 0), (110, 0), (111, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At08 k).1))
            (oneTwoTwoUpgradeMatrix (9, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (114, 1), (113, 1), (112, 1), (109, 9), (105, 8), (109, 8),
    (112, 0), (113, 0), (114, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At09 k).1))
            (oneTwoTwoUpgradeMatrix (9, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (115, 1), (113, 9), (110, 9), (106, 8), (110, 8),
    (113, 8), (115, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At10 k).1))
            (oneTwoTwoUpgradeMatrix (9, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (114, 9), (111, 9), (107, 8), (111, 8),
    (114, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At11 k).1))
            (oneTwoTwoUpgradeMatrix (9, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At12 k).1))
            (oneTwoTwoUpgradeMatrix (9, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At13 k).1))
            (oneTwoTwoUpgradeMatrix (9, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 09 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup09At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup09At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup09At14 k).1))
            (oneTwoTwoUpgradeMatrix (9, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At00 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At00_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At00 k).1))
            (oneTwoTwoUpgradeMatrix (10, 0, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At01 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At01_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At01 k).1))
            (oneTwoTwoUpgradeMatrix (10, 1, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At02 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At02_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At02 k).1))
            (oneTwoTwoUpgradeMatrix (10, 2, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At03 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At03_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At03 k).1))
            (oneTwoTwoUpgradeMatrix (10, 3, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At04 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At04_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At04 k).1))
            (oneTwoTwoUpgradeMatrix (10, 4, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At05 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 11), (118, 10), (120, 10),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At05_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At05 k).1))
            (oneTwoTwoUpgradeMatrix (10, 5, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At06 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 3), (119, 3), (117, 10), (119, 2),
    (120, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At06_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At06 k).1))
            (oneTwoTwoUpgradeMatrix (10, 6, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At07 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (118, 1), (117, 1), (116, 0), (117, 0),
    (118, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At07_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At07 k).1))
            (oneTwoTwoUpgradeMatrix (10, 7, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At08 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 1), (119, 1), (117, 8), (119, 0),
    (120, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At08_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At08 k).1))
            (oneTwoTwoUpgradeMatrix (10, 8, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At09 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 9), (118, 8), (120, 8), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At09_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At09 k).1))
            (oneTwoTwoUpgradeMatrix (10, 9, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At10 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At10_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At10 k).1))
            (oneTwoTwoUpgradeMatrix (10, 10, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 11 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At11 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At11_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At11 k).1))
            (oneTwoTwoUpgradeMatrix (10, 11, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 12 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At12 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At12_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At12 k).1))
            (oneTwoTwoUpgradeMatrix (10, 12, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 13 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At13 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At13_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At13 k).1))
            (oneTwoTwoUpgradeMatrix (10, 13, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup 10 14 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup10At14 : Fin 15 → (Fin 121 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoTwoUpgradeLookup10At14_checked :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup10At14 k).1))
            (oneTwoTwoUpgradeMatrix (10, 14, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

/-- The one two two upgrade lookup block 00 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock00 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup00At00, oneTwoTwoUpgradeLookup00At01, oneTwoTwoUpgradeLookup00At02,
    oneTwoTwoUpgradeLookup00At03, oneTwoTwoUpgradeLookup00At04, oneTwoTwoUpgradeLookup00At05,
    oneTwoTwoUpgradeLookup00At06, oneTwoTwoUpgradeLookup00At07, oneTwoTwoUpgradeLookup00At08,
    oneTwoTwoUpgradeLookup00At09, oneTwoTwoUpgradeLookup00At10, oneTwoTwoUpgradeLookup00At11,
    oneTwoTwoUpgradeLookup00At12, oneTwoTwoUpgradeLookup00At13, oneTwoTwoUpgradeLookup00At14]

/-- The one two two upgrade lookup block 01 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock01 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup01At00, oneTwoTwoUpgradeLookup01At01, oneTwoTwoUpgradeLookup01At02,
    oneTwoTwoUpgradeLookup01At03, oneTwoTwoUpgradeLookup01At04, oneTwoTwoUpgradeLookup01At05,
    oneTwoTwoUpgradeLookup01At06, oneTwoTwoUpgradeLookup01At07, oneTwoTwoUpgradeLookup01At08,
    oneTwoTwoUpgradeLookup01At09, oneTwoTwoUpgradeLookup01At10, oneTwoTwoUpgradeLookup01At11,
    oneTwoTwoUpgradeLookup01At12, oneTwoTwoUpgradeLookup01At13, oneTwoTwoUpgradeLookup01At14]

/-- The one two two upgrade lookup block 02 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock02 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup02At00, oneTwoTwoUpgradeLookup02At01, oneTwoTwoUpgradeLookup02At02,
    oneTwoTwoUpgradeLookup02At03, oneTwoTwoUpgradeLookup02At04, oneTwoTwoUpgradeLookup02At05,
    oneTwoTwoUpgradeLookup02At06, oneTwoTwoUpgradeLookup02At07, oneTwoTwoUpgradeLookup02At08,
    oneTwoTwoUpgradeLookup02At09, oneTwoTwoUpgradeLookup02At10, oneTwoTwoUpgradeLookup02At11,
    oneTwoTwoUpgradeLookup02At12, oneTwoTwoUpgradeLookup02At13, oneTwoTwoUpgradeLookup02At14]

/-- The one two two upgrade lookup block 03 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock03 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup03At00, oneTwoTwoUpgradeLookup03At01, oneTwoTwoUpgradeLookup03At02,
    oneTwoTwoUpgradeLookup03At03, oneTwoTwoUpgradeLookup03At04, oneTwoTwoUpgradeLookup03At05,
    oneTwoTwoUpgradeLookup03At06, oneTwoTwoUpgradeLookup03At07, oneTwoTwoUpgradeLookup03At08,
    oneTwoTwoUpgradeLookup03At09, oneTwoTwoUpgradeLookup03At10, oneTwoTwoUpgradeLookup03At11,
    oneTwoTwoUpgradeLookup03At12, oneTwoTwoUpgradeLookup03At13, oneTwoTwoUpgradeLookup03At14]

/-- The one two two upgrade lookup block 04 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock04 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup04At00, oneTwoTwoUpgradeLookup04At01, oneTwoTwoUpgradeLookup04At02,
    oneTwoTwoUpgradeLookup04At03, oneTwoTwoUpgradeLookup04At04, oneTwoTwoUpgradeLookup04At05,
    oneTwoTwoUpgradeLookup04At06, oneTwoTwoUpgradeLookup04At07, oneTwoTwoUpgradeLookup04At08,
    oneTwoTwoUpgradeLookup04At09, oneTwoTwoUpgradeLookup04At10, oneTwoTwoUpgradeLookup04At11,
    oneTwoTwoUpgradeLookup04At12, oneTwoTwoUpgradeLookup04At13, oneTwoTwoUpgradeLookup04At14]

/-- The one two two upgrade lookup block 05 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock05 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup05At00, oneTwoTwoUpgradeLookup05At01, oneTwoTwoUpgradeLookup05At02,
    oneTwoTwoUpgradeLookup05At03, oneTwoTwoUpgradeLookup05At04, oneTwoTwoUpgradeLookup05At05,
    oneTwoTwoUpgradeLookup05At06, oneTwoTwoUpgradeLookup05At07, oneTwoTwoUpgradeLookup05At08,
    oneTwoTwoUpgradeLookup05At09, oneTwoTwoUpgradeLookup05At10, oneTwoTwoUpgradeLookup05At11,
    oneTwoTwoUpgradeLookup05At12, oneTwoTwoUpgradeLookup05At13, oneTwoTwoUpgradeLookup05At14]

/-- The one two two upgrade lookup block 06 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock06 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup06At00, oneTwoTwoUpgradeLookup06At01, oneTwoTwoUpgradeLookup06At02,
    oneTwoTwoUpgradeLookup06At03, oneTwoTwoUpgradeLookup06At04, oneTwoTwoUpgradeLookup06At05,
    oneTwoTwoUpgradeLookup06At06, oneTwoTwoUpgradeLookup06At07, oneTwoTwoUpgradeLookup06At08,
    oneTwoTwoUpgradeLookup06At09, oneTwoTwoUpgradeLookup06At10, oneTwoTwoUpgradeLookup06At11,
    oneTwoTwoUpgradeLookup06At12, oneTwoTwoUpgradeLookup06At13, oneTwoTwoUpgradeLookup06At14]

/-- The one two two upgrade lookup block 07 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock07 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup07At00, oneTwoTwoUpgradeLookup07At01, oneTwoTwoUpgradeLookup07At02,
    oneTwoTwoUpgradeLookup07At03, oneTwoTwoUpgradeLookup07At04, oneTwoTwoUpgradeLookup07At05,
    oneTwoTwoUpgradeLookup07At06, oneTwoTwoUpgradeLookup07At07, oneTwoTwoUpgradeLookup07At08,
    oneTwoTwoUpgradeLookup07At09, oneTwoTwoUpgradeLookup07At10, oneTwoTwoUpgradeLookup07At11,
    oneTwoTwoUpgradeLookup07At12, oneTwoTwoUpgradeLookup07At13, oneTwoTwoUpgradeLookup07At14]

/-- The one two two upgrade lookup block 08 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock08 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup08At00, oneTwoTwoUpgradeLookup08At01, oneTwoTwoUpgradeLookup08At02,
    oneTwoTwoUpgradeLookup08At03, oneTwoTwoUpgradeLookup08At04, oneTwoTwoUpgradeLookup08At05,
    oneTwoTwoUpgradeLookup08At06, oneTwoTwoUpgradeLookup08At07, oneTwoTwoUpgradeLookup08At08,
    oneTwoTwoUpgradeLookup08At09, oneTwoTwoUpgradeLookup08At10, oneTwoTwoUpgradeLookup08At11,
    oneTwoTwoUpgradeLookup08At12, oneTwoTwoUpgradeLookup08At13, oneTwoTwoUpgradeLookup08At14]

/-- The one two two upgrade lookup block 09 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock09 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup09At00, oneTwoTwoUpgradeLookup09At01, oneTwoTwoUpgradeLookup09At02,
    oneTwoTwoUpgradeLookup09At03, oneTwoTwoUpgradeLookup09At04, oneTwoTwoUpgradeLookup09At05,
    oneTwoTwoUpgradeLookup09At06, oneTwoTwoUpgradeLookup09At07, oneTwoTwoUpgradeLookup09At08,
    oneTwoTwoUpgradeLookup09At09, oneTwoTwoUpgradeLookup09At10, oneTwoTwoUpgradeLookup09At11,
    oneTwoTwoUpgradeLookup09At12, oneTwoTwoUpgradeLookup09At13, oneTwoTwoUpgradeLookup09At14]

/-- The one two two upgrade lookup block 10 table for finite certificate replay. -/
def oneTwoTwoUpgradeLookupBlock10 : Fin 15 → (Fin 15 → (Fin 121 × Fin 16)) :=
  ![oneTwoTwoUpgradeLookup10At00, oneTwoTwoUpgradeLookup10At01, oneTwoTwoUpgradeLookup10At02,
    oneTwoTwoUpgradeLookup10At03, oneTwoTwoUpgradeLookup10At04, oneTwoTwoUpgradeLookup10At05,
    oneTwoTwoUpgradeLookup10At06, oneTwoTwoUpgradeLookup10At07, oneTwoTwoUpgradeLookup10At08,
    oneTwoTwoUpgradeLookup10At09, oneTwoTwoUpgradeLookup10At10, oneTwoTwoUpgradeLookup10At11,
    oneTwoTwoUpgradeLookup10At12, oneTwoTwoUpgradeLookup10At13, oneTwoTwoUpgradeLookup10At14]

/-- The one two two upgrade lookup table for finite certificate replay. -/
def oneTwoTwoUpgradeLookup : Fin 11 → Fin 15 → Fin 15 → (Fin 121 × Fin 16) :=
  ![oneTwoTwoUpgradeLookupBlock00, oneTwoTwoUpgradeLookupBlock01,
    oneTwoTwoUpgradeLookupBlock02, oneTwoTwoUpgradeLookupBlock03,
    oneTwoTwoUpgradeLookupBlock04, oneTwoTwoUpgradeLookupBlock05,
    oneTwoTwoUpgradeLookupBlock06, oneTwoTwoUpgradeLookupBlock07,
    oneTwoTwoUpgradeLookupBlock08, oneTwoTwoUpgradeLookupBlock09,
    oneTwoTwoUpgradeLookupBlock10]

theorem oneTwoTwoUpgradeLookup_checked (i : Fin 11) (j : Fin 15) :
    ∀ k : Fin 15,
      OneTwoTwoUpgradeValid (i, j, k) →
        matrixChangeOfBasisCheck
            (oneTwoTwoUpgradeMatrix
              (oneTwoTwoUpgradeRepresentativeCodes (oneTwoTwoUpgradeLookup i j k).1))
            (oneTwoTwoUpgradeMatrix (i, j, k))
            (oneTwoTwoUpgradeSignedPermutations (oneTwoTwoUpgradeLookup i j k).2) =
          true :=
  by
  fin_cases i
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup00At00_checked
    · exact oneTwoTwoUpgradeLookup00At01_checked
    · exact oneTwoTwoUpgradeLookup00At02_checked
    · exact oneTwoTwoUpgradeLookup00At03_checked
    · exact oneTwoTwoUpgradeLookup00At04_checked
    · exact oneTwoTwoUpgradeLookup00At05_checked
    · exact oneTwoTwoUpgradeLookup00At06_checked
    · exact oneTwoTwoUpgradeLookup00At07_checked
    · exact oneTwoTwoUpgradeLookup00At08_checked
    · exact oneTwoTwoUpgradeLookup00At09_checked
    · exact oneTwoTwoUpgradeLookup00At10_checked
    · exact oneTwoTwoUpgradeLookup00At11_checked
    · exact oneTwoTwoUpgradeLookup00At12_checked
    · exact oneTwoTwoUpgradeLookup00At13_checked
    · exact oneTwoTwoUpgradeLookup00At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup01At00_checked
    · exact oneTwoTwoUpgradeLookup01At01_checked
    · exact oneTwoTwoUpgradeLookup01At02_checked
    · exact oneTwoTwoUpgradeLookup01At03_checked
    · exact oneTwoTwoUpgradeLookup01At04_checked
    · exact oneTwoTwoUpgradeLookup01At05_checked
    · exact oneTwoTwoUpgradeLookup01At06_checked
    · exact oneTwoTwoUpgradeLookup01At07_checked
    · exact oneTwoTwoUpgradeLookup01At08_checked
    · exact oneTwoTwoUpgradeLookup01At09_checked
    · exact oneTwoTwoUpgradeLookup01At10_checked
    · exact oneTwoTwoUpgradeLookup01At11_checked
    · exact oneTwoTwoUpgradeLookup01At12_checked
    · exact oneTwoTwoUpgradeLookup01At13_checked
    · exact oneTwoTwoUpgradeLookup01At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup02At00_checked
    · exact oneTwoTwoUpgradeLookup02At01_checked
    · exact oneTwoTwoUpgradeLookup02At02_checked
    · exact oneTwoTwoUpgradeLookup02At03_checked
    · exact oneTwoTwoUpgradeLookup02At04_checked
    · exact oneTwoTwoUpgradeLookup02At05_checked
    · exact oneTwoTwoUpgradeLookup02At06_checked
    · exact oneTwoTwoUpgradeLookup02At07_checked
    · exact oneTwoTwoUpgradeLookup02At08_checked
    · exact oneTwoTwoUpgradeLookup02At09_checked
    · exact oneTwoTwoUpgradeLookup02At10_checked
    · exact oneTwoTwoUpgradeLookup02At11_checked
    · exact oneTwoTwoUpgradeLookup02At12_checked
    · exact oneTwoTwoUpgradeLookup02At13_checked
    · exact oneTwoTwoUpgradeLookup02At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup03At00_checked
    · exact oneTwoTwoUpgradeLookup03At01_checked
    · exact oneTwoTwoUpgradeLookup03At02_checked
    · exact oneTwoTwoUpgradeLookup03At03_checked
    · exact oneTwoTwoUpgradeLookup03At04_checked
    · exact oneTwoTwoUpgradeLookup03At05_checked
    · exact oneTwoTwoUpgradeLookup03At06_checked
    · exact oneTwoTwoUpgradeLookup03At07_checked
    · exact oneTwoTwoUpgradeLookup03At08_checked
    · exact oneTwoTwoUpgradeLookup03At09_checked
    · exact oneTwoTwoUpgradeLookup03At10_checked
    · exact oneTwoTwoUpgradeLookup03At11_checked
    · exact oneTwoTwoUpgradeLookup03At12_checked
    · exact oneTwoTwoUpgradeLookup03At13_checked
    · exact oneTwoTwoUpgradeLookup03At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup04At00_checked
    · exact oneTwoTwoUpgradeLookup04At01_checked
    · exact oneTwoTwoUpgradeLookup04At02_checked
    · exact oneTwoTwoUpgradeLookup04At03_checked
    · exact oneTwoTwoUpgradeLookup04At04_checked
    · exact oneTwoTwoUpgradeLookup04At05_checked
    · exact oneTwoTwoUpgradeLookup04At06_checked
    · exact oneTwoTwoUpgradeLookup04At07_checked
    · exact oneTwoTwoUpgradeLookup04At08_checked
    · exact oneTwoTwoUpgradeLookup04At09_checked
    · exact oneTwoTwoUpgradeLookup04At10_checked
    · exact oneTwoTwoUpgradeLookup04At11_checked
    · exact oneTwoTwoUpgradeLookup04At12_checked
    · exact oneTwoTwoUpgradeLookup04At13_checked
    · exact oneTwoTwoUpgradeLookup04At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup05At00_checked
    · exact oneTwoTwoUpgradeLookup05At01_checked
    · exact oneTwoTwoUpgradeLookup05At02_checked
    · exact oneTwoTwoUpgradeLookup05At03_checked
    · exact oneTwoTwoUpgradeLookup05At04_checked
    · exact oneTwoTwoUpgradeLookup05At05_checked
    · exact oneTwoTwoUpgradeLookup05At06_checked
    · exact oneTwoTwoUpgradeLookup05At07_checked
    · exact oneTwoTwoUpgradeLookup05At08_checked
    · exact oneTwoTwoUpgradeLookup05At09_checked
    · exact oneTwoTwoUpgradeLookup05At10_checked
    · exact oneTwoTwoUpgradeLookup05At11_checked
    · exact oneTwoTwoUpgradeLookup05At12_checked
    · exact oneTwoTwoUpgradeLookup05At13_checked
    · exact oneTwoTwoUpgradeLookup05At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup06At00_checked
    · exact oneTwoTwoUpgradeLookup06At01_checked
    · exact oneTwoTwoUpgradeLookup06At02_checked
    · exact oneTwoTwoUpgradeLookup06At03_checked
    · exact oneTwoTwoUpgradeLookup06At04_checked
    · exact oneTwoTwoUpgradeLookup06At05_checked
    · exact oneTwoTwoUpgradeLookup06At06_checked
    · exact oneTwoTwoUpgradeLookup06At07_checked
    · exact oneTwoTwoUpgradeLookup06At08_checked
    · exact oneTwoTwoUpgradeLookup06At09_checked
    · exact oneTwoTwoUpgradeLookup06At10_checked
    · exact oneTwoTwoUpgradeLookup06At11_checked
    · exact oneTwoTwoUpgradeLookup06At12_checked
    · exact oneTwoTwoUpgradeLookup06At13_checked
    · exact oneTwoTwoUpgradeLookup06At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup07At00_checked
    · exact oneTwoTwoUpgradeLookup07At01_checked
    · exact oneTwoTwoUpgradeLookup07At02_checked
    · exact oneTwoTwoUpgradeLookup07At03_checked
    · exact oneTwoTwoUpgradeLookup07At04_checked
    · exact oneTwoTwoUpgradeLookup07At05_checked
    · exact oneTwoTwoUpgradeLookup07At06_checked
    · exact oneTwoTwoUpgradeLookup07At07_checked
    · exact oneTwoTwoUpgradeLookup07At08_checked
    · exact oneTwoTwoUpgradeLookup07At09_checked
    · exact oneTwoTwoUpgradeLookup07At10_checked
    · exact oneTwoTwoUpgradeLookup07At11_checked
    · exact oneTwoTwoUpgradeLookup07At12_checked
    · exact oneTwoTwoUpgradeLookup07At13_checked
    · exact oneTwoTwoUpgradeLookup07At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup08At00_checked
    · exact oneTwoTwoUpgradeLookup08At01_checked
    · exact oneTwoTwoUpgradeLookup08At02_checked
    · exact oneTwoTwoUpgradeLookup08At03_checked
    · exact oneTwoTwoUpgradeLookup08At04_checked
    · exact oneTwoTwoUpgradeLookup08At05_checked
    · exact oneTwoTwoUpgradeLookup08At06_checked
    · exact oneTwoTwoUpgradeLookup08At07_checked
    · exact oneTwoTwoUpgradeLookup08At08_checked
    · exact oneTwoTwoUpgradeLookup08At09_checked
    · exact oneTwoTwoUpgradeLookup08At10_checked
    · exact oneTwoTwoUpgradeLookup08At11_checked
    · exact oneTwoTwoUpgradeLookup08At12_checked
    · exact oneTwoTwoUpgradeLookup08At13_checked
    · exact oneTwoTwoUpgradeLookup08At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup09At00_checked
    · exact oneTwoTwoUpgradeLookup09At01_checked
    · exact oneTwoTwoUpgradeLookup09At02_checked
    · exact oneTwoTwoUpgradeLookup09At03_checked
    · exact oneTwoTwoUpgradeLookup09At04_checked
    · exact oneTwoTwoUpgradeLookup09At05_checked
    · exact oneTwoTwoUpgradeLookup09At06_checked
    · exact oneTwoTwoUpgradeLookup09At07_checked
    · exact oneTwoTwoUpgradeLookup09At08_checked
    · exact oneTwoTwoUpgradeLookup09At09_checked
    · exact oneTwoTwoUpgradeLookup09At10_checked
    · exact oneTwoTwoUpgradeLookup09At11_checked
    · exact oneTwoTwoUpgradeLookup09At12_checked
    · exact oneTwoTwoUpgradeLookup09At13_checked
    · exact oneTwoTwoUpgradeLookup09At14_checked
  · fin_cases j
    · exact oneTwoTwoUpgradeLookup10At00_checked
    · exact oneTwoTwoUpgradeLookup10At01_checked
    · exact oneTwoTwoUpgradeLookup10At02_checked
    · exact oneTwoTwoUpgradeLookup10At03_checked
    · exact oneTwoTwoUpgradeLookup10At04_checked
    · exact oneTwoTwoUpgradeLookup10At05_checked
    · exact oneTwoTwoUpgradeLookup10At06_checked
    · exact oneTwoTwoUpgradeLookup10At07_checked
    · exact oneTwoTwoUpgradeLookup10At08_checked
    · exact oneTwoTwoUpgradeLookup10At09_checked
    · exact oneTwoTwoUpgradeLookup10At10_checked
    · exact oneTwoTwoUpgradeLookup10At11_checked
    · exact oneTwoTwoUpgradeLookup10At12_checked
    · exact oneTwoTwoUpgradeLookup10At13_checked
    · exact oneTwoTwoUpgradeLookup10At14_checked

/-- All positive truant-seven extensions of the 122 seed in this box are universal. -/
theorem oneTwoTwoUpgrade_universal (c : OneTwoTwoUpgradeCode)
    (hc : OneTwoTwoUpgradeValid c) : Universal (oneTwoTwoUpgradeForm c) :=
  by
  have h := oneTwoTwoUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  exact
    (matrixChangeOfBasisCheck_universal_iff h).mpr
      (oneTwoTwoUpgradeRepresentative_universal
        (oneTwoTwoUpgradeLookup c.1 c.2.1 c.2.2).1)

end Freely290
