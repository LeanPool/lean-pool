/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 08 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (2, 1), (3, 1), (4, 0), (3, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (5, 1), (6, 1), (7, 0), (6, 0), (5, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (2, 3), (3, 3), (4, 2), (3, 2), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 3), (1, 2), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 08 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup08At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup08At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (8, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (8, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup08At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock08 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup08At00, oneTwoThreeNeighborTenUpgradeLookup08At01,
    oneTwoThreeNeighborTenUpgradeLookup08At02, oneTwoThreeNeighborTenUpgradeLookup08At03,
    oneTwoThreeNeighborTenUpgradeLookup08At04, oneTwoThreeNeighborTenUpgradeLookup08At05,
    oneTwoThreeNeighborTenUpgradeLookup08At06, oneTwoThreeNeighborTenUpgradeLookup08At07,
    oneTwoThreeNeighborTenUpgradeLookup08At08, oneTwoThreeNeighborTenUpgradeLookup08At09,
    oneTwoThreeNeighborTenUpgradeLookup08At10, oneTwoThreeNeighborTenUpgradeLookup08At11,
    oneTwoThreeNeighborTenUpgradeLookup08At12]

end Freely290
