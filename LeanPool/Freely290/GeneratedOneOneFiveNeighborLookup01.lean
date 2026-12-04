/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneFiveNeighborEscalationRepresentatives

/-! # Checked candidate-four changes of basis for first coordinate index 1
-/


@[expose] public section

namespace Freely290

/-- The one one five neighbor upgrade lookup 01 00 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At00 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At00_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At00 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 0, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 01 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At01 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 0), (14, 0),
    (15, 0), (16, 0), (15, 2), (14, 2), (13, 2), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At01_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At01 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 1, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 02 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At02 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 0), (18, 0), (19, 0), (20, 0),
    (21, 0), (21, 2), (20, 2), (19, 2), (18, 2), (17, 2), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At02_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At02 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 2, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 03 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At03 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0),
    (27, 0), (26, 2), (25, 2), (24, 2), (23, 2), (22, 2), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At03_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At03 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 3, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 04 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At04 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (33, 0),
    (33, 2), (32, 2), (31, 2), (30, 2), (29, 2), (28, 2), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At04_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At04 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 4, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 05 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At05 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (22, 4), (23, 4), (24, 4), (25, 4), (26, 4), (27, 4),
    (26, 6), (25, 6), (24, 6), (23, 6), (22, 6), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At05_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At05 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 5, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 06 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At06 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (17, 4), (18, 4), (19, 4), (20, 4), (21, 4), (21, 6),
    (20, 6), (19, 6), (18, 6), (17, 6), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At06_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At06 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 6, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 07 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At07 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 4), (14, 4), (15, 4), (16, 4), (15, 6),
    (14, 6), (13, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At07_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At07 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 7, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one one five neighbor upgrade lookup 01 08 table for finite certificate replay. -/
def oneOneFiveNeighborUpgradeLookup01At08 : Fin 17 → (Fin 80 × Fin 16) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneOneFiveNeighborUpgradeLookup01At08_checked :
    ∀ k : Fin 17,
      OneOneFiveNeighborUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneOneFiveNeighborUpgradeMatrix
              (oneOneFiveNeighborUpgradeRepresentativeCodes
                (oneOneFiveNeighborUpgradeLookup01At08 k).1))
            (oneOneFiveNeighborUpgradeMatrix (1, 8, k))
            (oneOneFiveNeighborUpgradeAutomorphisms
              (oneOneFiveNeighborUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

end Freely290
