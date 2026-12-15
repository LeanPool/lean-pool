/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 07 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (8, 1), (9, 1), (10, 0), (9, 0), (8, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (11, 1), (12, 1), (13, 1), (14, 0), (13, 0), (12, 0), (11, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(15, 1), (16, 1), (17, 1), (18, 1), (19, 0), (18, 0), (17, 0), (16, 0), (15, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(20, 1), (21, 1), (22, 1), (23, 1), (24, 0), (23, 0), (22, 0), (21, 0), (20, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(20, 3), (21, 3), (22, 3), (23, 3), (24, 2), (23, 2), (22, 2), (21, 2), (20, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(15, 3), (16, 3), (17, 3), (18, 3), (19, 2), (18, 2), (17, 2), (16, 2), (15, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (11, 3), (12, 3), (13, 3), (14, 2), (13, 2), (12, 2), (11, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (8, 3), (9, 3), (10, 2), (9, 2), (8, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 07 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup07At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup07At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (7, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (7, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup07At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock07 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup07At00, oneTwoThreeNeighborTenUpgradeLookup07At01,
    oneTwoThreeNeighborTenUpgradeLookup07At02, oneTwoThreeNeighborTenUpgradeLookup07At03,
    oneTwoThreeNeighborTenUpgradeLookup07At04, oneTwoThreeNeighborTenUpgradeLookup07At05,
    oneTwoThreeNeighborTenUpgradeLookup07At06, oneTwoThreeNeighborTenUpgradeLookup07At07,
    oneTwoThreeNeighborTenUpgradeLookup07At08, oneTwoThreeNeighborTenUpgradeLookup07At09,
    oneTwoThreeNeighborTenUpgradeLookup07At10, oneTwoThreeNeighborTenUpgradeLookup07At11,
    oneTwoThreeNeighborTenUpgradeLookup07At12]

end Freely290
