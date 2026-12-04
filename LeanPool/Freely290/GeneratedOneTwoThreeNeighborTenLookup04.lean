/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborTenEscalationRepresentatives

/-! # Generated one two three neighbor ten lookup 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup 04 00 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At00 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 0, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 0, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At00 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 01 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At01 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (84, 1), (85, 1), (86, 1), (87, 0), (86, 0), (85, 0),
    (84, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 1, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 1, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At01 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 02 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At02 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (88, 1), (89, 1), (90, 1), (91, 1), (92, 0), (91, 0), (90, 0),
    (89, 0), (88, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 2, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 2, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At02 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 03 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At03 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (93, 1), (94, 1), (95, 1), (96, 1), (97, 1), (98, 0), (97, 0),
    (96, 0), (95, 0), (94, 0), (93, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 3, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 3, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At03 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At04 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (99, 1), (100, 1), (101, 1), (102, 1), (103, 1), (104, 0), (103, 0),
    (102, 0), (101, 0), (100, 0), (99, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 4, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 4, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At04 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 05 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At05 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (105, 1), (106, 1), (107, 1), (108, 1), (109, 1), (110, 1), (111, 0),
    (110, 0), (109, 0), (108, 0), (107, 0), (106, 0), (105, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 5, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 5, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At05 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 06 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At06 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (112, 1), (113, 1), (114, 1), (115, 1), (116, 1), (117, 1), (118, 0),
    (117, 0), (116, 0), (115, 0), (114, 0), (113, 0), (112, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 6, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 6, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At06 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 07 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At07 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (105, 3), (106, 3), (107, 3), (108, 3), (109, 3), (110, 3), (111, 2),
    (110, 2), (109, 2), (108, 2), (107, 2), (106, 2), (105, 2), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 7, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 7, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At07 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 08 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At08 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (99, 3), (100, 3), (101, 3), (102, 3), (103, 3), (104, 2), (103, 2),
    (102, 2), (101, 2), (100, 2), (99, 2), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 8, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 8, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At08 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 09 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At09 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (93, 3), (94, 3), (95, 3), (96, 3), (97, 3), (98, 2), (97, 2),
    (96, 2), (95, 2), (94, 2), (93, 2), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 9, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 9, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At09 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 10 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At10 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (88, 3), (89, 3), (90, 3), (91, 3), (92, 2), (91, 2), (90, 2),
    (89, 2), (88, 2), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 10, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 10, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At10 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 11 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At11 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (84, 3), (85, 3), (86, 3), (87, 2), (86, 2), (85, 2),
    (84, 2), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 11, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 11, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At11 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup 04 12 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup04At12 : Fin 15 → (Fin 119 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem oneTwoThreeNeighborTenUpgradeLookup04At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (4, 12, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (4, 12, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup04At12 k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor ten upgrade lookup block 04 table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookupBlock04 : Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookup04At00, oneTwoThreeNeighborTenUpgradeLookup04At01,
    oneTwoThreeNeighborTenUpgradeLookup04At02, oneTwoThreeNeighborTenUpgradeLookup04At03,
    oneTwoThreeNeighborTenUpgradeLookup04At04, oneTwoThreeNeighborTenUpgradeLookup04At05,
    oneTwoThreeNeighborTenUpgradeLookup04At06, oneTwoThreeNeighborTenUpgradeLookup04At07,
    oneTwoThreeNeighborTenUpgradeLookup04At08, oneTwoThreeNeighborTenUpgradeLookup04At09,
    oneTwoThreeNeighborTenUpgradeLookup04At10, oneTwoThreeNeighborTenUpgradeLookup04At11,
    oneTwoThreeNeighborTenUpgradeLookup04At12]

end Freely290
