/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 07 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -2], ![0, -1, 5], ![0, 0, 1], ![0, 0, 3]]),
    .inl (9, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 4], ![0, 0, -1], ![0, 0, 3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -1], ![0, -1, 3], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, 0], ![0, -1, 3], ![0, 0, 1], ![0, 0, 1]]),
    .inr (19, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, 0, -3], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -3], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (19, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 2], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 0], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, -1, -1], ![0, -1, 0]]),
    .inr (21, ![![1, 0, -2, -2], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (35, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (37, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (37, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (35, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (21, ![![1, 0, 0, -4], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (0, ![![1, -2, -1], ![0, 0, 1], ![0, -1, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, 0], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (41, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (40, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (39, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, -2, -1], ![0, 0, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -5], ![0, -1, -1], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (9, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]),
    .inr (0, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (48, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (49, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (50, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (49, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (48, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inr (0, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (18, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, -2, -2], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -4], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -5], ![0, -1, -2], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inl (10, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (38, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (40, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (41, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (40, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (39, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (38, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, -2, -1], ![0, -1, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, ![![1, 0, -1], ![0, 0, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, 0, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inr (21, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (35, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (37, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (37, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (35, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, -2, -1], ![0, -1, -1], ![0, -1, -1], ![0, 1, 0]]),
    .inl (0, ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (6, ![![1, 0, 0], ![0, -1, 2], ![0, 0, -1], ![0, 0, -1]]),
    .inr (19, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (21, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (19, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, 2], ![0, -1, 3], ![0, 0, 1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -2], ![0, -1, -4], ![0, 0, 1], ![0, 0, 3]]),
    .inl (9, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -4], ![0, -1, -5], ![0, 0, -1], ![0, 0, 3]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 07 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup07At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup07At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (7, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (7, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup07At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 07 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock07 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup07At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup07At14]

end Freely290
