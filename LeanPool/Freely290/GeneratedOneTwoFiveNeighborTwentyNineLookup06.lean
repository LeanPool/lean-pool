/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 06 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (24, 0), (8, 0), (9, 3), (25, 3), (38, 3), (49, 3), (57, 3), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (37, 0),
    (23, 0), (7, 0), (10, 3), (26, 3), (39, 3), (50, 3), (58, 3), (62, 3), (64, 1)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (56, 0), (47, 0), (36, 0), (22, 0),
    (6, 0), (11, 3), (27, 3), (40, 3), (51, 3), (59, 3), (63, 1), (62, 1), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (55, 0), (46, 0), (35, 0), (21, 0), (5, 0),
    (12, 3), (28, 3), (41, 3), (52, 3), (60, 1), (59, 1), (58, 1), (57, 1), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (56, 1), (55, 1), (54, 0), (45, 0), (34, 0), (20, 0), (4, 0), (13, 3),
    (29, 3), (42, 3), (53, 1), (52, 1), (51, 1), (50, 1), (49, 1), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (48, 1), (47, 1), (46, 1), (45, 1), (44, 0), (33, 0), (19, 0), (3, 0), (14, 3),
    (30, 3), (43, 1), (42, 1), (41, 1), (40, 1), (39, 1), (38, 1), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (37, 1),
    (36, 1), (35, 1), (34, 1), (33, 1), (32, 0), (18, 0), (2, 0), (15, 3), (31, 1),
    (30, 1), (29, 1), (28, 1), (27, 1), (26, 1), (25, 1), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 1), (23, 1), (22, 1),
    (21, 1), (20, 1), (19, 1), (18, 1), (17, 0), (1, 0), (16, 1), (15, 1), (14, 1),
    (13, 1), (12, 1), (11, 1), (10, 1), (9, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 1), (7, 1), (6, 1), (5, 1),
    (4, 1), (3, 1), (2, 1), (1, 1), (0, 0), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2),
    (6, 2), (7, 2), (8, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2),
    (14, 2), (15, 2), (16, 0), (1, 3), (17, 2), (18, 2), (19, 2), (20, 2), (21, 2),
    (22, 2), (23, 2), (24, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (25, 2), (26, 2), (27, 2), (28, 2), (29, 2), (30, 2),
    (31, 0), (15, 0), (2, 3), (18, 3), (32, 2), (33, 2), (34, 2), (35, 2), (36, 2),
    (37, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (38, 2), (39, 2), (40, 2), (41, 2), (42, 2), (43, 0), (30, 0),
    (14, 0), (3, 3), (19, 3), (33, 3), (44, 2), (45, 2), (46, 2), (47, 2), (48, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (49, 2), (50, 2), (51, 2), (52, 2), (53, 0), (42, 0), (29, 0),
    (13, 0), (4, 3), (20, 3), (34, 3), (45, 3), (54, 2), (55, 2), (56, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (57, 2), (58, 2), (59, 2), (60, 0), (52, 0), (41, 0), (28, 0), (12, 0),
    (5, 3), (21, 3), (35, 3), (46, 3), (55, 3), (61, 2), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (62, 2), (63, 0), (59, 0), (51, 0), (40, 0), (27, 0), (11, 0), (6, 3),
    (22, 3), (36, 3), (47, 3), (56, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(64, 0), (62, 0), (58, 0), (50, 0), (39, 0), (26, 0), (10, 0), (7, 3), (23, 3),
    (37, 3), (48, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 06 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup06At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (57, 0), (49, 0), (38, 0), (25, 0), (9, 0), (8, 3), (24, 3), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup06At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (6, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup06At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (6, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup06At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 06 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock06 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup06At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup06At16]

end Freely290
