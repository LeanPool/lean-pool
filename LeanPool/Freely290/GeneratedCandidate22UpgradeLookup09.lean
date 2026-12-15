/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 09 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, 4], ![0, 0, 2], ![0, 0, 3]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -8], ![0, -1, 2], ![0, 0, -2], ![0, 0, 3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (8, ![![1, -1, -2], ![0, 1, 0], ![0, 1, 0], ![0, 1, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, 1, -1], ![0, 0, -1], ![0, 1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, 1, 0], ![0, 0, -1], ![0, 1, 0]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, 1], ![0, 0, -1], ![0, 0, 2]]),
    .inl (8, ![![1, -3, -2], ![0, 0, 0], ![0, -1, 0], ![0, 1, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 2], ![0, 0, 2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -3], ![0, -1, 1], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (19, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (19, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, 0], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (19, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (19, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, 3], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 2], ![0, 0, 2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (8, ![![1, -1, -2], ![0, 0, 0], ![0, 1, 0], ![0, 1, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, -2, -1], ![0, -1, 0], ![0, 0, -1], ![0, 1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, 0, -1], ![0, 1, 0]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -1], ![0, 0, 2]]),
    .inl (8, ![![1, -3, -2], ![0, -1, 0], ![0, -1, 0], ![0, 1, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 2], ![0, 0, 3]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -8], ![0, -1, -4], ![0, 0, -2], ![0, 0, 3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 09 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup09At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup09At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (9, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (9, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup09At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 09 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock09 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup09At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup09At14]

end Freely290
