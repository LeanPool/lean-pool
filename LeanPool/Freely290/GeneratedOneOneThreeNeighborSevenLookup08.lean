/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationRepresentatives

/-! # Generated one one three neighbor seven lookup 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one three neighbor seven upgrade lookup 08 00 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At00 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At00 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 0, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 01 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At01 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At01 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 1, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 02 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At02 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At02 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 2, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 03 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At03 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At03 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 3, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 04 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At04 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At04 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 4, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 05 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At05 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (2, 1), (1, 3),
    (0, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At05 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 5, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 06 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At06 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 3),
    (5, 3), (4, 3), (3, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At06 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 6, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 07 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At07 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (11, 3),
    (10, 3), (9, 3), (8, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At07 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 7, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 08 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At08 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (16, 3),
    (15, 3), (14, 3), (13, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At08 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 8, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 09 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At09 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (11, 6),
    (10, 6), (9, 6), (8, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At09 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 9, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 10 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At10 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (6, 6),
    (5, 6), (4, 6), (3, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At10 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 10, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 11 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At11 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (1, 4), (2, 4), (1, 6),
    (0, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At11 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 11, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 08 12 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup08At12 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup08At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup08At12 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (8, 12, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

end Freely290
