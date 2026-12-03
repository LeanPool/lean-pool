/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborElevenEscalationRepresentatives

/-! # Generated one two three neighbor eleven lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor eleven upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At00 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At00_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At00 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 0, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At01 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At01_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At01 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 1, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At02 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At02_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At02 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 2, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At03 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At03_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At03 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 3, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At04 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At04_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At04 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 4, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At05 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At05_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At05 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 5, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At06 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (1, 0), (2, 0), (1, 5), (0, 5), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At06_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At06 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 6, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At07 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 0), (4, 0), (5, 0), (6, 0), (5, 5), (4, 5), (3, 5), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At07_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At07 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 7, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At08 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (7, 0), (8, 0), (9, 0), (10, 0), (9, 5), (8, 5), (7, 5), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At08_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At08 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 8, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At09 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (3, 2), (4, 2), (5, 2), (6, 2), (5, 7), (4, 7), (3, 7), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At09_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At09 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 9, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At10 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 2), (1, 2), (2, 2), (1, 7), (0, 7), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At10_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At10 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 10, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At11 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At11_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At11 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 11, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At12 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At12_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At12 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 12, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At13 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At13_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At13 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 13, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At14 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At14_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At14 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 14, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 15 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At15 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At15_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At15 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 15, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 00 16 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup00At16 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup00At16_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup00At16 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (0, 16, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

end Freely290
