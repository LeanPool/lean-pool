/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNeighborFourteenEscalationRepresentatives

/-! # Generated one two three cross neighbor fourteen lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross neighbor fourteen upgrade lookup 06 00 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 0, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 01 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 1, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 02 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (51, 0), (52, 0), (53, 0),
    (54, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 2, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 03 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (55, 0), (56, 0), (57, 0), (58, 0), (59, 0), (60, 0),
    (61, 0), (62, 0), (63, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 3, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 04 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (64, 0), (65, 0), (66, 0), (67, 0), (68, 0), (69, 0), (70, 0),
    (71, 0), (72, 0), (73, 0), (74, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 4, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 05 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (75, 0), (76, 0), (77, 0), (78, 0), (79, 0), (80, 0), (81, 0),
    (82, 0), (83, 0), (84, 0), (85, 0), (86, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 5, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 06 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (87, 0), (88, 0), (89, 0), (90, 0), (91, 0), (92, 0), (93, 0), (94, 0),
    (95, 0), (96, 0), (97, 0), (98, 0), (99, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 6, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 07 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (100, 0), (101, 0), (102, 0), (103, 0), (104, 0), (105, 0), (106, 0),
    (105, 1), (104, 1), (103, 1), (102, 1), (101, 1), (100, 1), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 7, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 08 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (99, 1), (98, 1), (97, 1), (96, 1), (95, 1), (94, 1), (93, 1), (92, 1),
    (91, 1), (90, 1), (89, 1), (88, 1), (87, 1), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 8, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 09 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (86, 1), (85, 1), (84, 1), (83, 1), (82, 1), (81, 1), (80, 1), (79, 1),
    (78, 1), (77, 1), (76, 1), (75, 1), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 9, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 10 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (74, 1), (73, 1), (72, 1), (71, 1), (70, 1), (69, 1), (68, 1), (67, 1),
    (66, 1), (65, 1), (64, 1), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 10, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 11 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (63, 1), (62, 1), (61, 1), (60, 1), (59, 1), (58, 1), (57, 1),
    (56, 1), (55, 1), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 11, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup 06 12 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12 : Fin 15 → (Fin 242 × Fin 4) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (54, 1), (53, 1), (52, 1), (51, 1), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossNeighborFourteenUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix
              (oneTwoThreeCrossNeighborFourteenUpgradeRepresentativeCodes
                (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12 k).1))
            (oneTwoThreeCrossNeighborFourteenUpgradeMatrix (6, 12, k))
            (oneTwoThreeCrossNeighborFourteenUpgradeAutomorphisms
              (oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross neighbor fourteen upgrade lookup block 06 table for finite certificate
replay.
-/
def oneTwoThreeCrossNeighborFourteenUpgradeLookupBlock06 :
    Fin 13 → (Fin 15 → (Fin 242 × Fin 4)) :=
  ![oneTwoThreeCrossNeighborFourteenUpgradeLookup06At00,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At01,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At02,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At03,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At04,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At05,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At06,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At07,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At08,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At09,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At10,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At11,
    oneTwoThreeCrossNeighborFourteenUpgradeLookup06At12]

end Freely290
