/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 05 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (8, ![![1, 0, -1], ![0, -2, -3], ![0, 0, -1], ![0, -1, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -4], ![0, 0, -1], ![0, 0, -2]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, -1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 3], ![0, 0, -1], ![0, 0, 2]]),
    .inl (8, ![![1, 0, -1], ![0, -2, 2], ![0, 0, -1], ![0, -1, 1]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, -1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, ![![1, -1, -1], ![0, -2, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 3], ![0, 0, 1], ![0, 0, 1]]),
    .inr (20, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (12, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (1, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (1, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (5, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (12, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (20, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (0, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, -1, -1], ![0, -1, 0], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (46, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (45, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (43, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (11, ![![1, -1, -1], ![0, 0, -1], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (69, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (3, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (70, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (3, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (69, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (8, ![![1, -1, -2], ![0, -1, -2], ![0, -1, -2], ![0, -1, -1]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -3], ![0, 1, -1, -1], ![0, 0, -1, -1], ![0, 0, 0, -1]]),
    .inr (1, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (15, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (2, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (71, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (9, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (9, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (71, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (2, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (15, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (11, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (1, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (8, ![![1, -1, -2], ![0, 0, 0], ![0, -1, -2], ![0, 1, 1]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -2], ![0, 0, -1]]),
    .inr (72, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (73, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (74, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (75, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (76, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (75, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (74, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (73, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (39, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (7, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inr (72, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -2], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (8, ![![1, -1, -2], ![0, 0, 0], ![0, -1, -2], ![0, -1, -1]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (22, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]),
    .inr (1, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (15, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (2, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (71, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (9, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (9, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (71, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (2, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (15, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (44, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (11, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (1, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -3], ![0, 1, -1, -1], ![0, 0, -1, -1], ![0, 0, 0, 1]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (8, ![![1, -1, -2], ![0, -1, -2], ![0, -1, -2], ![0, 1, 1]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (69, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (3, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (70, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (3, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (69, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (68, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (47, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -3], ![0, 0, -2]]),
    .inl (11, ![![1, -1, -1], ![0, 0, -1], ![0, -1, -1], ![0, -1, 0]]),
    .inr (22, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (36, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (46, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (45, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (44, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (43, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (36, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (42, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (22, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (11, ![![1, -1, -1], ![0, -1, 0], ![0, -1, -1], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (0, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (6, ![![1, 0, -1], ![0, -1, 2], ![0, 0, -1], ![0, 0, -1]]),
    .inr (20, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (12, ![![1, 0, -2, 1], ![0, 1, -1, -2], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (1, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (1, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (42, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (5, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (12, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (20, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (6, ![![1, 0, 1], ![0, -1, 3], ![0, 0, 1], ![0, 0, -1]]),
    .inl (0, ![![1, -1, -1], ![0, -2, 1], ![0, -1, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (9, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (18, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (9, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -1], ![0, 0, 1]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 05 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup05At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (8, ![![1, 0, -1], ![0, -2, 2], ![0, 0, -1], ![0, 1, -1]]),
    .inl (11, ![![1, 0, -1], ![0, -1, 3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -1], ![0, -1, -4], ![0, 0, -1], ![0, 0, 2]]),
    .inl (8, ![![1, 0, -1], ![0, -2, -3], ![0, 0, -1], ![0, 1, 1]]),
    .inl (0, ![![1, 0, -1], ![0, -2, 1], ![0, 0, 0], ![0, 1, 0]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup05At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (5, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (5, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup05At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 05 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock05 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup05At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup05At14]

end Freely290
