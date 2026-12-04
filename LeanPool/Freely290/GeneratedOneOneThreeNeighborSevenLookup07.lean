/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationRepresentatives

/-! # Generated one one three neighbor seven lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one three neighbor seven upgrade lookup 07 00 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At00 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At00 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 0, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 01 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At01 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At01 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 1, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 02 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At02 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At02 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 2, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 03 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At03 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 1), (19, 1), (20, 1), (21, 1), (20, 3),
    (19, 3), (18, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At03 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 3, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 04 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At04 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (25, 3),
    (24, 3), (23, 3), (22, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At04 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 4, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 05 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At05 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (27, 1), (28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (31, 3),
    (30, 3), (29, 3), (28, 3), (27, 3), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At05 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 5, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 06 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At06 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 1), (34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1),
    (38, 3), (37, 3), (36, 3), (35, 3), (34, 3), (33, 3), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At06 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 6, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 07 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At07 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, 1),
    (45, 3), (44, 3), (43, 3), (42, 3), (41, 3), (40, 3), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At07 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 7, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 08 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At08 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (40, 4), (41, 4), (42, 4), (43, 4), (44, 4), (45, 4), (46, 4),
    (45, 6), (44, 6), (43, 6), (42, 6), (41, 6), (40, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At08 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 8, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 09 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At09 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 4), (34, 4), (35, 4), (36, 4), (37, 4), (38, 4), (39, 4),
    (38, 6), (37, 6), (36, 6), (35, 6), (34, 6), (33, 6), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At09 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 9, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 10 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At10 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (27, 4), (28, 4), (29, 4), (30, 4), (31, 4), (32, 4), (31, 6),
    (30, 6), (29, 6), (28, 6), (27, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At10 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 10, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 11 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At11 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 4), (23, 4), (24, 4), (25, 4), (26, 4), (25, 6),
    (24, 6), (23, 6), (22, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At11 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 11, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 07 12 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup07At12 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 4), (19, 4), (20, 4), (21, 4), (20, 6),
    (19, 6), (18, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup07At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup07At12 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (7, 12, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

end Freely290
