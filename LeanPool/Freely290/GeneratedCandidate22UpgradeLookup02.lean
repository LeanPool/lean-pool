/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 02 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, 0], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -8], ![0, -1, -6], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 1], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 1], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -4], ![0, 0, 2], ![0, 0, -4]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, -6], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -5], ![0, -1, -3], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 2], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, 4], ![0, 0, -4]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -4], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (23, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 1], ![0, 0, -2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (4, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (7, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (28, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (7, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (4, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (2, ![![1, 0, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 2], ![0, 0, -2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (12, ![![1, 0, -6], ![0, -1, -2], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, -2, -1], ![0, -1, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (24, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (14, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (8, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (8, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (14, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, 0, -1], ![0, 0, 1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -3], ![0, 0, 2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (30, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 2], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 4], ![0, 0, -4]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, -2, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (14, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (8, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (8, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (14, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, 0, -1], ![0, 1, -1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -2, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (4, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (7, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (28, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (7, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (4, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (2, ![![1, 0, -1], ![0, 1, -1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 2], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, 1], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -2, -1], ![0, 0, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, -2, -3], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, 0, -1], ![0, 1, 1], ![0, 1, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -5], ![0, -1, 1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 3], ![0, 0, 2], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 6], ![0, 0, 4], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (11, ![![1, 0, -8], ![0, -1, 4], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (1, ![![1, -1, -1], ![0, 1, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 3], ![0, 0, 1], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 3], ![0, 0, 1], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 6], ![0, 0, 2], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 6], ![0, 0, 0], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 02 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup02At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup02At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (2, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (2, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup02At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 02 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock02 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup02At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup02At14]

end Freely290
