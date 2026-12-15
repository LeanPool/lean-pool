/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 08 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -4], ![0, -1, 6], ![0, 0, 2], ![0, 0, 4]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 3], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 3], ![0, 0, 1], ![0, 0, 2]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 2], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 2], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -8], ![0, -1, 4], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, 6], ![0, 0, 4], ![0, 0, 4]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 3], ![0, 0, 2], ![0, 0, 2]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -5], ![0, -1, 1], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (1, ![![1, 0, -1], ![0, 1, 1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (4, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, -2, -1], ![0, 0, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 1], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 2], ![0, 0, 2]]),
    .inl (2, ![![1, 0, -1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (5, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (4, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (7, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (28, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (16, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (7, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (4, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, -2, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, 0, -1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (14, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (8, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (8, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (14, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, -2, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 4], ![0, 0, 4]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 2], ![0, 0, 2]]),
    .inl (3, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (30, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (33, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, 0, -1], ![0, 0, 1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (14, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (8, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (8, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (14, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, -2, -1], ![0, -1, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -6], ![0, -1, -2], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 2], ![0, 0, 2]]),
    .inl (2, ![![1, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (4, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (7, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (28, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (16, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (7, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (4, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 1], ![0, 0, 2]]),
    .inl (1, ![![1, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, 1, 0]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (23, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -4], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 4], ![0, 0, 4]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 2], ![0, 0, 2]]),
    .inl (3, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -5], ![0, -1, -3], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -6], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -4], ![0, -1, -4], ![0, 0, 2], ![0, 0, 4]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -8], ![0, -1, -6], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 08 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup08At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup08At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (8, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (8, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup08At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 08 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock08 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup08At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup08At14]

end Freely290
