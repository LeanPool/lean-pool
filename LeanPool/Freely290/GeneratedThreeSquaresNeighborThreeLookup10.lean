/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresNeighborThreeEscalationRepresentatives

/-! # Generated three squares neighbor three lookup 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The three squares neighbor three upgrade lookup 10 00 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At00 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At00_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At00 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 0, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 01 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At01 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At01_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At01 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 1, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 02 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At02 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At02_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At02 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 2, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 03 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At03 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At03_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At03 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 3, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 04 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At04 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At04_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At04 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 4, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 05 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At05 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 4), (1, 4), (2, 4), (1, 5), (0, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At05_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At05 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 5, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 06 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At06 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4),
    (4, 4), (5, 4), (5, 5), (4, 5), (3, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At06_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At06 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 6, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 07 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At07 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 4), (7, 4),
    (8, 4), (9, 4), (8, 5), (7, 5), (6, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At07_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At07 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 7, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 08 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At08 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 7), (4, 7),
    (5, 7), (5, 6), (4, 6), (3, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At08_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At08 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 8, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 09 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At09 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 7), (1, 7),
    (2, 6), (1, 6), (0, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At09_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At09 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 9, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 10 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At10 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At10_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At10 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 10, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 11 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At11 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At11_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At11 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 11, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 12 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At12 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At12_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At12 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 12, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 13 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At13 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At13_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At13 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 13, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 10 14 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup10At14 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup10At14_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup10At14 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (10, 14, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

end Freely290
