/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationRepresentatives

/-! # Generated one two three cross neighbor fourteen lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross neighbor fourteen upgrade lookup 07 00 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 0, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 01 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 1, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 02 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 2, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 03 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 3, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 04 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0),
    (19, 0), (20, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 4, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 05 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (21, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0),
    (27, 0), (28, 0), (29, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 5, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 06 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (30, 0), (31, 0), (32, 0), (33, 0), (34, 0), (35, 0), (36, 0),
    (37, 0), (38, 0), (39, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 6, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 07 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (40, 0), (41, 0), (42, 0), (43, 0), (44, 0), (45, 0), (46, 0),
    (47, 0), (48, 0), (49, 0), (50, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 7, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 08 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (50, 1), (49, 1), (48, 1), (47, 1), (46, 1), (45, 1), (44, 1),
    (43, 1), (42, 1), (41, 1), (40, 1), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 8, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 09 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (39, 1), (38, 1), (37, 1), (36, 1), (35, 1), (34, 1), (33, 1),
    (32, 1), (31, 1), (30, 1), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 9, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 10 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (29, 1), (28, 1), (27, 1), (26, 1), (25, 1), (24, 1), (23, 1),
    (22, 1), (21, 1), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 10, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 11 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1), (14, 1),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 11, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 07 12 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (7, 12, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup block 07 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock07 :
    Fin 13 → (Fin 15 → (Fin 242 × Fin 4)) :=
  ![oneTwoThreeCrossNeighborFourteenUpgradeLookup07At00,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At01,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At02,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At03,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At04,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At05,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At06,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At07,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At08,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At09,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At10,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At11,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup07At12]

end Freely290
