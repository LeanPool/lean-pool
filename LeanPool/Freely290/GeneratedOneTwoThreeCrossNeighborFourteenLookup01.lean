/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationRepresentatives

/-! # Generated one two three cross neighbor fourteen lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross neighbor fourteen upgrade lookup 01 00 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 0, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 01 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 2), (15, 2), (16, 2), (17, 2), (18, 2),
    (19, 2), (20, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 1, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 02 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (21, 2), (22, 2), (23, 2), (24, 2), (25, 2), (26, 2),
    (27, 2), (28, 2), (29, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 2, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 03 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (30, 2), (31, 2), (32, 2), (33, 2), (34, 2), (35, 2), (36, 2),
    (37, 2), (38, 2), (39, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 3, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 04 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (40, 2), (41, 2), (42, 2), (43, 2), (44, 2), (45, 2), (46, 2),
    (47, 2), (48, 2), (49, 2), (50, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 4, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 05 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (50, 3), (49, 3), (48, 3), (47, 3), (46, 3), (45, 3), (44, 3),
    (43, 3), (42, 3), (41, 3), (40, 3), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 5, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 06 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (39, 3), (38, 3), (37, 3), (36, 3), (35, 3), (34, 3), (33, 3),
    (32, 3), (31, 3), (30, 3), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 6, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 07 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (29, 3), (28, 3), (27, 3), (26, 3), (25, 3), (24, 3), (23, 3),
    (22, 3), (21, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 7, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 08 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (20, 3), (19, 3), (18, 3), (17, 3), (16, 3), (15, 3), (14, 3),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 8, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 09 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 9, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 10 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 10, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 11 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 11, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 01 12 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (1, 12, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup block 01 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock01 :
    Fin 13 → (Fin 15 → (Fin 242 × Fin 4)) :=
  ![oneTwoThreeCrossNeighborFourteenUpgradeLookup01At00,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At01,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At02,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At03,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At04,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At05,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At06,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At07,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At08,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At09,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At10,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At11,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup01At12]

end Freely290
