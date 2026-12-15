/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationRepresentatives

/-! # Generated one one three neighbor seven lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one three neighbor seven upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At00 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At00 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 0, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At01 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (2, 0), (1, 2),
    (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At01 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 1, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At02 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (6, 2),
    (5, 2), (4, 2), (3, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At02 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 2, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At03 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (11, 2),
    (10, 2), (9, 2), (8, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At03 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 3, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At04 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (16, 2),
    (15, 2), (14, 2), (13, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At04 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 4, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At05 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (8, 5), (9, 5), (10, 5), (11, 5), (12, 5), (11, 7),
    (10, 7), (9, 7), (8, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At05 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 5, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At06 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 5), (4, 5), (5, 5), (6, 5), (7, 5), (6, 7),
    (5, 7), (4, 7), (3, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At06 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 6, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At07 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 5), (1, 5), (2, 5), (1, 7),
    (0, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At07 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 7, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At08 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At08 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 8, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 09 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At09 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At09 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 9, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 10 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At10 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At10 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 10, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 11 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At11 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At11 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 11, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 00 12 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup00At12 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup00At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup00At12 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (0, 12, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

end Freely290
