/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 06 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, 0], ![0, -1, -8], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -4], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -4], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 3], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 3], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, 6], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -1], ![0, -1, -4], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, 0, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (2, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -3], ![0, -1, 2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, 0], ![0, -1, -3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, 0, -1], ![0, -2, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (23, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -2], ![0, -1, -6], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -3], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (30, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (33, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -6], ![0, -1, 2], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -2], ![0, -1, -3], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (51, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (13, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (53, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (53, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (13, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (51, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, -1, -1], ![0, 0, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (54, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (57, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (59, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (58, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (57, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (54, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, -1, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (11, ![![1, 0, -4], ![0, -1, -4], ![0, 0, -6], ![0, 0, -4]]),
    .inl (1, ![![1, 0, -1], ![0, -1, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (26, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (60, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (62, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (63, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (63, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (62, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (60, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, -1, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -8], ![0, -1, -2], ![0, 0, -6], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (64, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (65, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (6, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (66, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (67, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (17, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (67, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (66, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (6, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (65, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (64, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -6], ![0, 0, -4]]),
    .inl (1, ![![1, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (60, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (62, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (63, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (63, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (62, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (61, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (60, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, -1, -1], ![0, -1, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -8], ![0, -1, -4], ![0, 0, -6], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (54, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (57, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (59, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (58, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (57, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (54, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, -1, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -3], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, 0, -1], ![0, 0, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (25, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (51, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (13, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (53, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (53, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (13, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (51, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (33, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, 1], ![0, 0, 2]]),
    .inl (1, ![![1, 0, -1], ![0, 1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, -1, -1], ![0, -2, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -3], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -1], ![0, -1, 2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, 0, -1], ![0, 1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (2, ![![1, -1, -1], ![0, -2, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -3], ![0, -1, -4], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 06 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup06At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, 0], ![0, -1, -6], ![0, 0, 2], ![0, 0, 4]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -3], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -3], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -8], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup06At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (6, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (6, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup06At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 06 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock06 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup06At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup06At14]

end Freely290
