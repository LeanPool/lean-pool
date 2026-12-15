/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 03 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (54, 5), (55, 4), (54, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (56, 5), (57, 5), (58, 5), (59, 4), (58, 4),
    (57, 4), (56, 4), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (60, 5), (61, 5), (62, 5), (63, 5), (64, 4), (63, 4),
    (62, 4), (61, 4), (60, 4), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (65, 5), (66, 5), (67, 5), (68, 5), (69, 5), (70, 4), (69, 4),
    (68, 4), (67, 4), (66, 4), (65, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (71, 5), (72, 5), (73, 5), (74, 5), (75, 5), (76, 4), (75, 4),
    (74, 4), (73, 4), (72, 4), (71, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (77, 5), (78, 5), (79, 5), (80, 5), (81, 5), (82, 5), (83, 4),
    (82, 4), (81, 4), (80, 4), (79, 4), (78, 4), (77, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (77, 7), (78, 7), (79, 7), (80, 7), (81, 7), (82, 7), (83, 6),
    (82, 6), (81, 6), (80, 6), (79, 6), (78, 6), (77, 6)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (71, 7), (72, 7), (73, 7), (74, 7), (75, 7), (76, 6), (75, 6),
    (74, 6), (73, 6), (72, 6), (71, 6), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (65, 7), (66, 7), (67, 7), (68, 7), (69, 7), (70, 6), (69, 6),
    (68, 6), (67, 6), (66, 6), (65, 6), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (60, 7), (61, 7), (62, 7), (63, 7), (64, 6), (63, 6),
    (62, 6), (61, 6), (60, 6), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (56, 7), (57, 7), (58, 7), (59, 6), (58, 6),
    (57, 6), (56, 6), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (54, 7), (55, 6), (54, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 03 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup03At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup03At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (3, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (3, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup03At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock03 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup03At00, oneTwoThreeNeighborTenUpgradeLookup03At01,
    oneTwoThreeNeighborTenUpgradeLookup03At02, oneTwoThreeNeighborTenUpgradeLookup03At03,
    oneTwoThreeNeighborTenUpgradeLookup03At04, oneTwoThreeNeighborTenUpgradeLookup03At05,
    oneTwoThreeNeighborTenUpgradeLookup03At06, oneTwoThreeNeighborTenUpgradeLookup03At07,
    oneTwoThreeNeighborTenUpgradeLookup03At08, oneTwoThreeNeighborTenUpgradeLookup03At09,
    oneTwoThreeNeighborTenUpgradeLookup03At10, oneTwoThreeNeighborTenUpgradeLookup03At11,
    oneTwoThreeNeighborTenUpgradeLookup03At12]

end Freely290
