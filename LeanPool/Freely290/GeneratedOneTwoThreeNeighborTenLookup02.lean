/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 02 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 5), (26, 4),
    (25, 4), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (27, 5), (28, 5), (29, 5), (30, 4),
    (29, 4), (28, 4), (27, 4), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 5), (32, 5), (33, 5), (34, 5), (35, 4),
    (34, 4), (33, 4), (32, 4), (31, 4), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (36, 5), (37, 5), (38, 5), (39, 5), (40, 5), (41, 4),
    (40, 4), (39, 4), (38, 4), (37, 4), (36, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (42, 5), (43, 5), (44, 5), (45, 5), (46, 5), (47, 4),
    (46, 4), (45, 4), (44, 4), (43, 4), (42, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (48, 5), (49, 5), (50, 5), (51, 5), (52, 5), (53, 4),
    (52, 4), (51, 4), (50, 4), (49, 4), (48, 4)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (42, 7), (43, 7), (44, 7), (45, 7), (46, 7), (47, 6),
    (46, 6), (45, 6), (44, 6), (43, 6), (42, 6)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (36, 7), (37, 7), (38, 7), (39, 7), (40, 7), (41, 6),
    (40, 6), (39, 6), (38, 6), (37, 6), (36, 6)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 7), (32, 7), (33, 7), (34, 7), (35, 6),
    (34, 6), (33, 6), (32, 6), (31, 6), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (27, 7), (28, 7), (29, 7), (30, 6),
    (29, 6), (28, 6), (27, 6), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 7), (26, 6),
    (25, 6), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 02 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup02At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup02At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (2, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (2, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup02At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock02 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup02At00, oneTwoThreeNeighborTenUpgradeLookup02At01,
    oneTwoThreeNeighborTenUpgradeLookup02At02, oneTwoThreeNeighborTenUpgradeLookup02At03,
    oneTwoThreeNeighborTenUpgradeLookup02At04, oneTwoThreeNeighborTenUpgradeLookup02At05,
    oneTwoThreeNeighborTenUpgradeLookup02At06, oneTwoThreeNeighborTenUpgradeLookup02At07,
    oneTwoThreeNeighborTenUpgradeLookup02At08, oneTwoThreeNeighborTenUpgradeLookup02At09,
    oneTwoThreeNeighborTenUpgradeLookup02At10, oneTwoThreeNeighborTenUpgradeLookup02At11,
    oneTwoThreeNeighborTenUpgradeLookup02At12]

end Freely290
