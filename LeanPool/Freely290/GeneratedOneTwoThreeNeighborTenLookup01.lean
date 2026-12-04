/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 5), (9, 5),
    (10, 4), (9, 4), (8, 4), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 5), (12, 5), (13, 5),
    (14, 4), (13, 4), (12, 4), (11, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (15, 5), (16, 5), (17, 5), (18, 5),
    (19, 4), (18, 4), (17, 4), (16, 4), (15, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 5), (21, 5), (22, 5), (23, 5),
    (24, 4), (23, 4), (22, 4), (21, 4), (20, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 7), (21, 7), (22, 7), (23, 7),
    (24, 6), (23, 6), (22, 6), (21, 6), (20, 6)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (15, 7), (16, 7), (17, 7), (18, 7),
    (19, 6), (18, 6), (17, 6), (16, 6), (15, 6)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11, 7), (12, 7), (13, 7),
    (14, 6), (13, 6), (12, 6), (11, 6), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 7), (9, 7),
    (10, 6), (9, 6), (8, 6), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup01At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup01At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (1, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (1, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup01At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock01 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup01At00, oneTwoThreeNeighborTenUpgradeLookup01At01,
    oneTwoThreeNeighborTenUpgradeLookup01At02, oneTwoThreeNeighborTenUpgradeLookup01At03,
    oneTwoThreeNeighborTenUpgradeLookup01At04, oneTwoThreeNeighborTenUpgradeLookup01At05,
    oneTwoThreeNeighborTenUpgradeLookup01At06, oneTwoThreeNeighborTenUpgradeLookup01At07,
    oneTwoThreeNeighborTenUpgradeLookup01At08, oneTwoThreeNeighborTenUpgradeLookup01At09,
    oneTwoThreeNeighborTenUpgradeLookup01At10, oneTwoThreeNeighborTenUpgradeLookup01At11,
    oneTwoThreeNeighborTenUpgradeLookup01At12]

end Freely290
