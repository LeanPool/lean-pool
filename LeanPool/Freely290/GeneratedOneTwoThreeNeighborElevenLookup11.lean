/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborElevenEscalationRepresentatives

/-! # Generated one two three neighbor eleven lookup 11

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor eleven upgrade lookup 11 00 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At00 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At00_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At00 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 0, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 01 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At01 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At01_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At01 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 1, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 02 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At02 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At02_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At02 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 2, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 03 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At03 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (11, 1), (12, 1), (13, 1), (13, 4), (12, 4), (11, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At03_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At03 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 3, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 04 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At04 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (14, 1), (15, 1), (16, 1), (17, 1), (17, 4), (16, 4), (15, 4),
    (14, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At04_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At04 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 4, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 05 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At05 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (22, 4), (21, 4),
    (20, 4), (19, 4), (18, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At05_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At05 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 5, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 06 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At06 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (28, 4), (27, 4),
    (26, 4), (25, 4), (24, 4), (23, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At06_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At06 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 6, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 07 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At07 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (29, 1), (30, 1), (31, 1), (32, 1), (33, 1), (34, 1), (34, 4), (33, 4),
    (32, 4), (31, 4), (30, 4), (29, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At07_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At07 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 7, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 08 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At08 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (40, 4), (39, 4),
    (38, 4), (37, 4), (36, 4), (35, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At08_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At08 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 8, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 09 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At09 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (29, 3), (30, 3), (31, 3), (32, 3), (33, 3), (34, 3), (34, 6), (33, 6),
    (32, 6), (31, 6), (30, 6), (29, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At09_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At09 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 9, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 10 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At10 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (23, 3), (24, 3), (25, 3), (26, 3), (27, 3), (28, 3), (28, 6), (27, 6),
    (26, 6), (25, 6), (24, 6), (23, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At10_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At10 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 10, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 11 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At11 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (18, 3), (19, 3), (20, 3), (21, 3), (22, 3), (22, 6), (21, 6),
    (20, 6), (19, 6), (18, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At11_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At11 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 11, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 12 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At12 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (14, 3), (15, 3), (16, 3), (17, 3), (17, 6), (16, 6), (15, 6),
    (14, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At12_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At12 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 12, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 13 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At13 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (11, 3), (12, 3), (13, 3), (13, 6), (12, 6), (11, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At13_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At13 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 13, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 14 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At14 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At14_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At14 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 14, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 15 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At15 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At15_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At15 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 15, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 11 16 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup11At16 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup11At16_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (11, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup11At16 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (11, 16, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup11At16 k).2) =
          true :=
  by decide +kernel

end Freely290
