/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationRepresentatives

/-! # Generated one one three neighbor seven lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one three neighbor seven upgrade lookup 02 00 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At00 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0), (50, 2),
    (49, 2), (48, 2), (47, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At00 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 0, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 01 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At01 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (52, 0), (53, 0), (54, 0), (55, 0), (56, 0), (57, 0), (56, 2),
    (55, 2), (54, 2), (53, 2), (52, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At01 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 1, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 02 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At02 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (58, 0), (59, 0), (60, 0), (61, 0), (62, 0), (63, 0), (64, 0),
    (63, 2), (62, 2), (61, 2), (60, 2), (59, 2), (58, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At02 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 2, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 03 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At03 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (65, 0), (66, 0), (67, 0), (68, 0), (69, 0), (70, 0), (71, 0), (72, 0),
    (71, 2), (70, 2), (69, 2), (68, 2), (67, 2), (66, 2), (65, 2), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At03 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 3, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 04 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At04 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (73, 0), (74, 0), (75, 0), (76, 0), (77, 0), (78, 0), (79, 0), (80, 0),
    (79, 2), (78, 2), (77, 2), (76, 2), (75, 2), (74, 2), (73, 2), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At04 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 4, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 05 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At05 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (81, 0), (82, 0), (83, 0), (84, 0), (85, 0), (86, 0), (87, 0), (88, 0),
    (87, 2), (86, 2), (85, 2), (84, 2), (83, 2), (82, 2), (81, 2), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At05 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 5, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 06 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At06 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (73, 5), (74, 5), (75, 5), (76, 5), (77, 5), (78, 5), (79, 5), (80, 5),
    (79, 7), (78, 7), (77, 7), (76, 7), (75, 7), (74, 7), (73, 7), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At06 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 6, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 07 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At07 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (65, 5), (66, 5), (67, 5), (68, 5), (69, 5), (70, 5), (71, 5), (72, 5),
    (71, 7), (70, 7), (69, 7), (68, 7), (67, 7), (66, 7), (65, 7), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At07 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 7, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 08 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At08 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (58, 5), (59, 5), (60, 5), (61, 5), (62, 5), (63, 5), (64, 5),
    (63, 7), (62, 7), (61, 7), (60, 7), (59, 7), (58, 7), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At08 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 8, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 09 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At09 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (52, 5), (53, 5), (54, 5), (55, 5), (56, 5), (57, 5), (56, 7),
    (55, 7), (54, 7), (53, 7), (52, 7), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At09 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 9, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 10 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At10 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (47, 5), (48, 5), (49, 5), (50, 5), (51, 5), (50, 7),
    (49, 7), (48, 7), (47, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At10 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 10, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 11 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At11 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At11 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 11, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 02 12 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup02At12 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup02At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup02At12 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (2, 12, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

end Freely290
