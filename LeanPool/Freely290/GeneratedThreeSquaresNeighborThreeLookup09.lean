/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresNeighborThreeEscalationRepresentatives

/-! # Generated three squares neighbor three lookup 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The three squares neighbor three upgrade lookup 09 00 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At00 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At00_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At00 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 0, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 01 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At01 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At01_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At01 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 1, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 02 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At02 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At02_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At02 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 2, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 03 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At03 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 4),
    (11, 4), (12, 4), (13, 4), (14, 4), (13, 5), (12, 5), (11, 5), (10, 5), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At03_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At03 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 3, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 04 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At04 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (15, 4), (16, 4), (17, 4),
    (18, 4), (19, 4), (20, 4), (20, 5), (19, 5), (18, 5), (17, 5), (16, 5), (15, 5),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At04_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At04 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 4, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 05 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At05 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (21, 4), (22, 4), (23, 4), (24, 4),
    (25, 4), (26, 4), (27, 4), (26, 5), (25, 5), (24, 5), (23, 5), (22, 5), (21, 5),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At05_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At05 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 5, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 06 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At06 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 4), (29, 4), (30, 4), (31, 4), (32, 4),
    (33, 4), (34, 4), (34, 5), (33, 5), (32, 5), (31, 5), (30, 5), (29, 5), (28, 5),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At06_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At06 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 6, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 07 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At07 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (35, 4), (36, 4), (37, 4), (38, 4), (39, 4), (40, 4),
    (41, 4), (42, 4), (41, 5), (40, 5), (39, 5), (38, 5), (37, 5), (36, 5), (35, 5),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At07_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At07 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 7, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 08 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At08 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (28, 7), (29, 7), (30, 7), (31, 7), (32, 7), (33, 7),
    (34, 7), (34, 6), (33, 6), (32, 6), (31, 6), (30, 6), (29, 6), (28, 6), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At08_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At08 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 8, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 09 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At09 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (21, 7), (22, 7), (23, 7), (24, 7), (25, 7), (26, 7),
    (27, 6), (26, 6), (25, 6), (24, 6), (23, 6), (22, 6), (21, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At09_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At09 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 9, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 10 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At10 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
    (20, 6), (19, 6), (18, 6), (17, 6), (16, 6), (15, 6), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At10_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At10 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 10, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 11 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At11 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 7), (11, 7), (12, 7), (13, 7), (14, 6),
    (13, 6), (12, 6), (11, 6), (10, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At11_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At11 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 11, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 12 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At12 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At12_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At12 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 12, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 13 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At13 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At13_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At13 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 13, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 09 14 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup09At14 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup09At14_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup09At14 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (9, 14, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

end Freely290
