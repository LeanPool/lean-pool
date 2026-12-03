/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationRepresentatives

/-! # Checked candidate-four changes of basis for first coordinate index 5
-/


@[expose] public section

namespace Freely290

/-- The one one five neighbor upgrade lookup 05 00 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At00 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 5), (5, 5), (6, 5), (7, 5),
    (7, 7), (6, 7), (5, 7), (4, 7), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At00_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At00 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 0, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 01 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At01 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 5), (23, 5), (24, 5), (25, 5), (26, 5), (27, 5),
    (26, 7), (25, 7), (24, 7), (23, 7), (22, 7), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At01_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At01 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 1, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 02 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At02 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (41, 5), (42, 5), (43, 5), (44, 5), (45, 5), (46, 5), (47, 5),
    (47, 7), (46, 7), (45, 7), (44, 7), (43, 7), (42, 7), (41, 7), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At02_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At02 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 2, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 03 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At03 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (56, 5), (57, 5), (58, 5), (59, 5), (60, 5), (61, 5), (62, 5), (63, 5),
    (62, 7), (61, 7), (60, 7), (59, 7), (58, 7), (57, 7), (56, 7), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At03_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At03 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 3, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 04 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At04 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(64, 8), (65, 8), (66, 8), (67, 8), (68, 8), (69, 8), (70, 8), (71, 8), (71, 10),
    (70, 10), (69, 10), (68, 10), (67, 10), (66, 10), (65, 10), (64, 10), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At04_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At04 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 4, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 05 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At05 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(56, 12), (57, 12), (58, 12), (59, 12), (60, 12), (61, 12), (62, 12), (63, 12),
    (62, 14), (61, 14), (60, 14), (59, 14), (58, 14), (57, 14), (56, 14), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At05_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At05 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 5, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 06 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At06 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(41, 13), (42, 13), (43, 13), (44, 13), (45, 13), (46, 13), (47, 13), (47, 15),
    (46, 15), (45, 15), (44, 15), (43, 15), (42, 15), (41, 15), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At06_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At06 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 6, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 07 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At07 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (22, 13), (23, 13), (24, 13), (25, 13), (26, 13), (27, 13), (26, 15),
    (25, 15), (24, 15), (23, 15), (22, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At07_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At07 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 7, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 05 08 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup05At08 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (4, 13), (5, 13), (6, 13), (7, 13), (7, 15), (6, 15), (5, 15),
    (4, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup05At08_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup05At08 k).1))
            (oneOneFiveNeighborUpgradeMatrix (5, 8, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

end Freely290
