/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationRepresentatives

/-! # Generated one one three neighbor seven lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one one three neighbor seven upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At00 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 0), (19, 0), (20, 0), (21, 0), (20, 2),
    (19, 2), (18, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At00_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At00 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 0, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At01 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (25, 2),
    (24, 2), (23, 2), (22, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At01_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At01 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 1, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At02 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (31, 2),
    (30, 2), (29, 2), (28, 2), (27, 2), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At02_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At02 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 2, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At03 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 0), (34, 0), (35, 0), (36, 0), (37, 0), (38, 0), (39, 0),
    (38, 2), (37, 2), (36, 2), (35, 2), (34, 2), (33, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At03_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At03 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 3, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At04 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (40, 0), (41, 0), (42, 0), (43, 0), (44, 0), (45, 0), (46, 0),
    (45, 2), (44, 2), (43, 2), (42, 2), (41, 2), (40, 2), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At04_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At04 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 4, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At05 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (40, 5), (41, 5), (42, 5), (43, 5), (44, 5), (45, 5), (46, 5),
    (45, 7), (44, 7), (43, 7), (42, 7), (41, 7), (40, 7), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At05_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At05 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 5, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At06 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 5), (34, 5), (35, 5), (36, 5), (37, 5), (38, 5), (39, 5),
    (38, 7), (37, 7), (36, 7), (35, 7), (34, 7), (33, 7), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At06_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At06 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 6, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At07 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (27, 5), (28, 5), (29, 5), (30, 5), (31, 5), (32, 5), (31, 7),
    (30, 7), (29, 7), (28, 7), (27, 7), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At07_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At07 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 7, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At08 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 5), (23, 5), (24, 5), (25, 5), (26, 5), (25, 7),
    (24, 7), (23, 7), (22, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At08_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At08 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 8, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 09 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At09 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 5), (19, 5), (20, 5), (21, 5), (20, 7),
    (19, 7), (18, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At09_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At09 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 9, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 10 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At10 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At10_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At10 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 10, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 11 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At11 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At11_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At11 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 11, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one one three neighbor seven upgrade lookup 01 12 table for finite certificate replay. -/
def oneOneThreeNeighborSevenUpgradeLookup01At12 : Fin 17 → (Fin 185 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneThreeNeighborSevenUpgradeLookup01At12_checked :
    ∀ k : Fin 17,
      OneOneThreeNeighborSevenUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneOneThreeNeighborSevenUpgradeMatrix
              (oneOneThreeNeighborSevenUpgradeRepresentativeCodes
                (oneOneThreeNeighborSevenUpgradeLookup01At12 k).1))
            (oneOneThreeNeighborSevenUpgradeMatrix (1, 12, k))
            (oneOneThreeNeighborSevenUpgradeAutomorphisms
              (oneOneThreeNeighborSevenUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

end Freely290
