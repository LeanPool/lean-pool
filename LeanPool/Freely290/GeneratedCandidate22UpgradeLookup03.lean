/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 03 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, -5], ![0, 0, -1], ![0, 0, -3]]),
    .inl (9, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (9, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -4], ![0, 0, 1], ![0, 0, -3]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 3], ![0, 0, 1], ![0, 0, 1]]),
    .inr (19, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (19, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inl (6, ![![1, 0, 0], ![0, -1, 2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, -1, -1], ![0, -1, 0]]),
    .inr (21, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (35, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (37, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (37, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (35, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (0, ![![1, 0, -1], ![0, 0, 1], ![0, -1, 0], ![0, 1, 0]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (11, ![![1, -2, -1], ![0, -1, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (39, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (41, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -3], ![0, 0, 2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (9, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]),
    .inr (0, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (48, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (49, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (50, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (49, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (48, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inr (0, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (18, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (39, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (41, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, ![![1, -2, -1], ![0, 0, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inr (21, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (35, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (37, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (37, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (35, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, -2], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, -1, -1], ![0, 1, 0]]),
    .inl (0, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, -1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -3], ![0, -1, 2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -1], ![0, 0, -1]]),
    .inr (19, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (19, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, 0], ![0, -1, 3], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 3], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -4], ![0, -1, 4], ![0, 0, -1], ![0, 0, -3]]),
    .inl (9, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 5], ![0, 0, 1], ![0, 0, -3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 03 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup03At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup03At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (3, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (3, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup03At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 03 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock03 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup03At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup03At14]

end Freely290
