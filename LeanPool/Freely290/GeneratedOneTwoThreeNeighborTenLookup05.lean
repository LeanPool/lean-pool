/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 05 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (54, 1), (55, 0), (54, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (56, 1), (57, 1), (58, 1), (59, 0), (58, 0), (57, 0), (56, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (60, 1), (61, 1), (62, 1), (63, 1), (64, 0), (63, 0), (62, 0),
    (61, 0), (60, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 0), (69, 0), (68, 0),
    (67, 0), (66, 0), (65, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 0), (75, 0), (74, 0),
    (73, 0), (72, 0), (71, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(77, 1), (78, 1), (79, 1), (80, 1), (81, 1), (82, 1), (83, 0), (82, 0), (81, 0),
    (80, 0), (79, 0), (78, 0), (77, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(77, 3), (78, 3), (79, 3), (80, 3), (81, 3), (82, 3), (83, 2), (82, 2), (81, 2),
    (80, 2), (79, 2), (78, 2), (77, 2), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (71, 3), (72, 3), (73, 3), (74, 3), (75, 3), (76, 2), (75, 2), (74, 2),
    (73, 2), (72, 2), (71, 2), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (65, 3), (66, 3), (67, 3), (68, 3), (69, 3), (70, 2), (69, 2), (68, 2),
    (67, 2), (66, 2), (65, 2), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (60, 3), (61, 3), (62, 3), (63, 3), (64, 2), (63, 2), (62, 2),
    (61, 2), (60, 2), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (56, 3), (57, 3), (58, 3), (59, 2), (58, 2), (57, 2), (56, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 05 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup05At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (54, 3), (55, 2), (54, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup05At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (5, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (5, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup05At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock05 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup05At00, oneTwoThreeNeighborTenUpgradeLookup05At01,
    oneTwoThreeNeighborTenUpgradeLookup05At02, oneTwoThreeNeighborTenUpgradeLookup05At03,
    oneTwoThreeNeighborTenUpgradeLookup05At04, oneTwoThreeNeighborTenUpgradeLookup05At05,
    oneTwoThreeNeighborTenUpgradeLookup05At06, oneTwoThreeNeighborTenUpgradeLookup05At07,
    oneTwoThreeNeighborTenUpgradeLookup05At08, oneTwoThreeNeighborTenUpgradeLookup05At09,
    oneTwoThreeNeighborTenUpgradeLookup05At10, oneTwoThreeNeighborTenUpgradeLookup05At11,
    oneTwoThreeNeighborTenUpgradeLookup05At12]

end Freely290
