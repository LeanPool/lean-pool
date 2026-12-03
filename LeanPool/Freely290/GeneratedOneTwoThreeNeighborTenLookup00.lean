/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 5), (1, 4), (0, 4), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 5),
    (3, 5), (4, 4), (3, 4), (2, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 5),
    (6, 5), (7, 4), (6, 4), (5, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 7),
    (3, 7), (4, 6), (3, 6), (2, 6), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 7), (1, 6), (0, 6), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup00At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup00At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (0, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (0, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup00At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock00 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup00At00, oneTwoThreeNeighborTenUpgradeLookup00At01,
    oneTwoThreeNeighborTenUpgradeLookup00At02, oneTwoThreeNeighborTenUpgradeLookup00At03,
    oneTwoThreeNeighborTenUpgradeLookup00At04, oneTwoThreeNeighborTenUpgradeLookup00At05,
    oneTwoThreeNeighborTenUpgradeLookup00At06, oneTwoThreeNeighborTenUpgradeLookup00At07,
    oneTwoThreeNeighborTenUpgradeLookup00At08, oneTwoThreeNeighborTenUpgradeLookup00At09,
    oneTwoThreeNeighborTenUpgradeLookup00At10, oneTwoThreeNeighborTenUpgradeLookup00At11,
    oneTwoThreeNeighborTenUpgradeLookup00At12]

end Freely290
