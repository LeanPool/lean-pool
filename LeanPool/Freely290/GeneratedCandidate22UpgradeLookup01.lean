/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 01 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -8], ![0, -1, -4], ![0, 0, -2], ![0, 0, -3]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -2], ![0, 0, 2], ![0, 0, -3]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (8, ![![1, -3, -2], ![0, -1, 0], ![0, -1, 0], ![0, -1, -1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, 0, -1], ![0, -1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, -1, 0], ![0, 0, -1], ![0, -1, 0]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, 1], ![0, 0, -2]]),
    .inl (8, ![![1, -1, -2], ![0, 0, 0], ![0, 1, 0], ![0, -1, -1]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 2], ![0, 0, -2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, 3], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (19, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (19, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -5], ![0, -1, 0], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (19, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, -2, -4], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (19, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 1], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 2], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (8, ![![1, -3, -2], ![0, 0, 0], ![0, -1, 0], ![0, -1, -1]]),
    .inl (11, ![![1, 0, -5], ![0, -1, 1], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, -2, -1], ![0, 1, 0], ![0, 0, -1], ![0, -1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, 1, -1], ![0, 0, -1], ![0, -1, 0]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 2], ![0, 0, 1], ![0, 0, -2]]),
    .inl (8, ![![1, -1, -2], ![0, 1, 0], ![0, 1, 0], ![0, -1, -1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -8], ![0, -1, 2], ![0, 0, -2], ![0, 0, -3]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 2], ![0, 0, 0], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 4], ![0, 0, 2], ![0, 0, -3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 01 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup01At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup01At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (1, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (1, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup01At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 01 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock01 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup01At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup01At14]

end Freely290
