/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ThreeSquaresNeighborThreeEscalationRepresentatives

/-! # Generated three squares neighbor three lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The three squares neighbor three upgrade lookup 01 00 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At00 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At00_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At00 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 0, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 01 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At01 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At01_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At01 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 1, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 02 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At02 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At02_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At02 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 2, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 03 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At03 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0),
    (11, 0), (12, 0), (13, 0), (14, 0), (13, 1), (12, 1), (11, 1), (10, 1), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At03_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At03 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 3, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 04 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At04 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (15, 0), (16, 0), (17, 0),
    (18, 0), (19, 0), (20, 0), (20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At04_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At04 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 4, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 05 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At05 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (21, 0), (22, 0), (23, 0), (24, 0),
    (25, 0), (26, 0), (27, 0), (26, 1), (25, 1), (24, 1), (23, 1), (22, 1), (21, 1),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At05_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At05 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 5, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 06 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At06 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0),
    (33, 0), (34, 0), (34, 1), (33, 1), (32, 1), (31, 1), (30, 1), (29, 1), (28, 1),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At06_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At06 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 6, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 07 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At07 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (35, 0), (36, 0), (37, 0), (38, 0), (39, 0), (40, 0),
    (41, 0), (42, 0), (41, 1), (40, 1), (39, 1), (38, 1), (37, 1), (36, 1), (35, 1),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At07_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At07 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 7, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 08 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At08 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (28, 3), (29, 3), (30, 3), (31, 3), (32, 3), (33, 3),
    (34, 3), (34, 2), (33, 2), (32, 2), (31, 2), (30, 2), (29, 2), (28, 2), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At08_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At08 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 8, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 09 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At09 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (21, 3), (22, 3), (23, 3), (24, 3), (25, 3), (26, 3),
    (27, 2), (26, 2), (25, 2), (24, 2), (23, 2), (22, 2), (21, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At09_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At09 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 9, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 10 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At10 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (15, 3), (16, 3), (17, 3), (18, 3), (19, 3), (20, 3),
    (20, 2), (19, 2), (18, 2), (17, 2), (16, 2), (15, 2), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At10_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At10 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 10, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 11 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At11 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 3), (11, 3), (12, 3), (13, 3), (14, 2),
    (13, 2), (12, 2), (11, 2), (10, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At11_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At11 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 11, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 12 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At12 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At12_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At12 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 12, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 13 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At13 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At13_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At13 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 13, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The three squares neighbor three upgrade lookup 01 14 table for finite certificate replay. -/
def threeSquaresNeighborThreeUpgradeLookup01At14 : Fin 23 → (Fin 302 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem threeSquaresNeighborThreeUpgradeLookup01At14_checked :
    ∀ k : Fin 23,
      ThreeSquaresNeighborThreeUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (threeSquaresNeighborThreeUpgradeMatrix
              (threeSquaresNeighborThreeUpgradeRepresentativeCodes
                (threeSquaresNeighborThreeUpgradeLookup01At14 k).1))
            (threeSquaresNeighborThreeUpgradeMatrix (1, 14, k))
            (threeSquaresNeighborThreeUpgradeAutomorphisms
              (threeSquaresNeighborThreeUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

end Freely290
