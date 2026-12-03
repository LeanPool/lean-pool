/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationRepresentatives

/-! # Checked candidate-four changes of basis for first coordinate index 3
-/


@[expose] public section

namespace Freely290

/-- The one one five neighbor upgrade lookup 03 00 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At00 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 1), (5, 1), (6, 1),
    (7, 1), (7, 3), (6, 3), (5, 3), (4, 3), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At00_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At00 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 0, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 01 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At01 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1),
    (27, 1), (26, 3), (25, 3), (24, 3), (23, 3), (22, 3), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At01_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At01 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 1, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 02 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At02 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, 1), (47, 1),
    (47, 3), (46, 3), (45, 3), (44, 3), (43, 3), (42, 3), (41, 3)]

theorem oneOneFiveNeighborUpgradeLookup03At02_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At02 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 2, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 03 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At03 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (56, 0), (57, 0), (58, 0), (59, 0), (60, 0), (61, 0), (62, 0),
    (63, 0), (62, 2), (61, 2), (60, 2), (59, 2), (58, 2), (57, 2), (56, 2)]

theorem oneOneFiveNeighborUpgradeLookup03At03_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At03 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 3, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 04 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At04 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (64, 0), (65, 0), (66, 0), (67, 0), (68, 0), (69, 0), (70, 0), (71, 0),
    (71, 2), (70, 2), (69, 2), (68, 2), (67, 2), (66, 2), (65, 2), (64, 2)]

theorem oneOneFiveNeighborUpgradeLookup03At04_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At04 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 4, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 05 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At05 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (56, 4), (57, 4), (58, 4), (59, 4), (60, 4), (61, 4), (62, 4), (63, 4),
    (62, 6), (61, 6), (60, 6), (59, 6), (58, 6), (57, 6), (56, 6), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At05_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At05 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 5, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 06 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At06 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (41, 9), (42, 9), (43, 9), (44, 9), (45, 9), (46, 9), (47, 9), (47, 11),
    (46, 11), (45, 11), (44, 11), (43, 11), (42, 11), (41, 11), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At06_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At06 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 6, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 07 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At07 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (22, 9), (23, 9), (24, 9), (25, 9), (26, 9), (27, 9), (26, 11),
    (25, 11), (24, 11), (23, 11), (22, 11), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At07_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At07 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 7, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 03 08 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup03At08 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (4, 9), (5, 9), (6, 9), (7, 9), (7, 11), (6, 11), (5, 11),
    (4, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup03At08_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup03At08 k).1))
            (oneOneFiveNeighborUpgradeMatrix (3, 8, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

end Freely290
