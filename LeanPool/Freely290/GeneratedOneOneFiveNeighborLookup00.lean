/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationRepresentatives

/-! # Checked candidate-four changes of basis for first coordinate index 0
-/


@[expose] public section

namespace Freely290

/-- The one one five neighbor upgrade lookup 00 00 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At00 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At00_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At00 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 0, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 01 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At01 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At01_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At01 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 1, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 02 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At02 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0),
    (2, 0), (3, 0), (2, 2), (1, 2), (0, 2), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At02_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At02 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 2, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 03 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At03 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (5, 0), (6, 0),
    (7, 0), (7, 2), (6, 2), (5, 2), (4, 2), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At03_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At03 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 3, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 04 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At04 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 0), (9, 0), (10, 0), (11, 0),
    (12, 0), (11, 2), (10, 2), (9, 2), (8, 2), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At04_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At04 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 4, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 05 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At05 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (5, 4), (6, 4), (7, 4),
    (7, 6), (6, 6), (5, 6), (4, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At05_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At05 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 5, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 06 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At06 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (1, 4), (2, 4), (3, 4),
    (2, 6), (1, 6), (0, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At06_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At06 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 6, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 07 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At07 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At07_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At07 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 7, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 00 08 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup00At08 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup00At08_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup00At08 k).1))
            (oneOneFiveNeighborUpgradeMatrix (0, 8, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

end Freely290
