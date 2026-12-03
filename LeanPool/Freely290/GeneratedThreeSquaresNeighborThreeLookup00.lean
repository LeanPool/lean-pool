/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresNeighborThreeEscalationRepresentatives

/-! # Generated three squares neighbor three lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The three squares neighbor three upgrade lookup 00 00 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At00 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At00_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At00 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 0, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 01 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At01 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At01_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At01 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 1, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 02 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At02 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At02_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At02 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 2, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 03 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At03 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At03_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At03 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 3, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 04 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At04 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At04_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At04 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 4, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 05 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At05 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At05_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At05 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 5, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 06 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At06 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 0),
    (4, 0), (5, 0), (5, 1), (4, 1), (3, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At06_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At06 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 6, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 07 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At07 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (7, 0),
    (8, 0), (9, 0), (8, 1), (7, 1), (6, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At07_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At07 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 7, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 08 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At08 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 3), (4, 3),
    (5, 3), (5, 2), (4, 2), (3, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At08_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At08 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 8, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 09 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At09 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3), (1, 3),
    (2, 2), (1, 2), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At09_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At09 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 9, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 10 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At10 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At10_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At10 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 10, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 11 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At11 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At11_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At11 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 11, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 12 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At12 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At12_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At12 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 12, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 13 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At13 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At13_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At13 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 13, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 00 14 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup00At14 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup00At14_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup00At14 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (0, 14, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

end Freely290
