/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 06 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (25, 1), (26, 0), (25, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (27, 1), (28, 1), (29, 1), (30, 0), (29, 0), (28, 0), (27, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (31, 1), (32, 1), (33, 1), (34, 1), (35, 0), (34, 0), (33, 0), (32, 0),
    (31, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 0), (40, 0), (39, 0), (38, 0),
    (37, 0), (36, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(42, 1), (43, 1), (44, 1), (45, 1), (46, 1), (47, 0), (46, 0), (45, 0), (44, 0),
    (43, 0), (42, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(48, 1), (49, 1), (50, 1), (51, 1), (52, 1), (53, 0), (52, 0), (51, 0), (50, 0),
    (49, 0), (48, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(42, 3), (43, 3), (44, 3), (45, 3), (46, 3), (47, 2), (46, 2), (45, 2), (44, 2),
    (43, 2), (42, 2), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(36, 3), (37, 3), (38, 3), (39, 3), (40, 3), (41, 2), (40, 2), (39, 2), (38, 2),
    (37, 2), (36, 2), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (31, 3), (32, 3), (33, 3), (34, 3), (35, 2), (34, 2), (33, 2), (32, 2),
    (31, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (27, 3), (28, 3), (29, 3), (30, 2), (29, 2), (28, 2), (27, 2), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 06 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup06At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (25, 3), (26, 2), (25, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup06At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (6, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (6, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup06At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock06 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup06At00, oneTwoThreeNeighborTenUpgradeLookup06At01,
    oneTwoThreeNeighborTenUpgradeLookup06At02, oneTwoThreeNeighborTenUpgradeLookup06At03,
    oneTwoThreeNeighborTenUpgradeLookup06At04, oneTwoThreeNeighborTenUpgradeLookup06At05,
    oneTwoThreeNeighborTenUpgradeLookup06At06, oneTwoThreeNeighborTenUpgradeLookup06At07,
    oneTwoThreeNeighborTenUpgradeLookup06At08, oneTwoThreeNeighborTenUpgradeLookup06At09,
    oneTwoThreeNeighborTenUpgradeLookup06At10, oneTwoThreeNeighborTenUpgradeLookup06At11,
    oneTwoThreeNeighborTenUpgradeLookup06At12]

end Freely290
