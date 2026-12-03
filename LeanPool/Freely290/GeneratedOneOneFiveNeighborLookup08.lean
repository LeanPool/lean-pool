/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationRepresentatives

/-! # Checked candidate-four changes of basis for first coordinate index 8
-/


@[expose] public section

namespace Freely290

/-- The one one five neighbor upgrade lookup 08 00 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At00 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At00_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At00 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 0, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 01 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At01 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At01_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At01 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 1, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 02 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At02 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (1, 8), (2, 8), (3, 8), (2, 10), (1, 10),
    (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At02_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At02 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 2, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 03 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At03 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (4, 8), (5, 8), (6, 8), (7, 8), (7, 10), (6, 10), (5, 10),
    (4, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At03_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At03 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 3, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 04 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At04 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (8, 8), (9, 8), (10, 8), (11, 8), (12, 8), (11, 10), (10, 10),
    (9, 10), (8, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At04_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At04 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 4, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 05 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At05 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (4, 12), (5, 12), (6, 12), (7, 12), (7, 14), (6, 14), (5, 14),
    (4, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At05_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At05 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 5, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 06 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At06 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 12), (1, 12), (2, 12), (3, 12), (2, 14), (1, 14), (0, 14), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At06_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At06 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 6, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 07 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At07 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At07_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At07 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 7, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 08 08 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup08At08 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup08At08_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup08At08 k).1))
            (oneOneFiveNeighborUpgradeMatrix (8, 8, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

end Freely290
