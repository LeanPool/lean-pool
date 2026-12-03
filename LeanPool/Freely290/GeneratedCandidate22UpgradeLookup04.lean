/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 04 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (11, ![![1, 0, -4], ![0, -1, -8], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, -4], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -3], ![0, 0, 1], ![0, 0, -2]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -3], ![0, 0, 1], ![0, 0, -2]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -6], ![0, 0, 2], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -3], ![0, -1, -4], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -1, -1], ![0, -2, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]),
    .inl (2, ![![1, 0, -1], ![0, 1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -2], ![0, -1, -3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, -2, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (23, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, -2, -2], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (24, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, 0, -1], ![0, 1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -2], ![0, 0, 1], ![0, 0, -2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, -6], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -3], ![0, -1, -3], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, 1], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -4], ![0, 0, 4]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -4], ![0, -1, -3], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -3], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, -2, 0], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (51, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (13, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (53, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (53, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (13, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (51, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, -1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, 0, -1], ![0, 0, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -3], ![0, 0, 2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -3], ![0, -1, -2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -1, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (54, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (57, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (59, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (57, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (54, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, 0], ![0, 0, -2], ![0, 0, 2]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -8], ![0, -1, -4], ![0, 0, -6], ![0, 0, -4]]),
    .inl (1, ![![1, -1, -1], ![0, -1, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (26, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (60, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (62, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (63, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (63, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (62, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (60, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (29, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, 0, -1], ![0, 0, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -2], ![0, 0, -6], ![0, 0, 4]])]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -3], ![0, -1, -1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 1], ![0, 0, 1], ![0, 0, 1]]),
    .inr (64, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (16, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (65, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (6, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (66, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (67, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (17, ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (67, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (66, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (6, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (65, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (16, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (64, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -1], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -8], ![0, -1, -2], ![0, 0, -6], ![0, 0, -4]]),
    .inl (1, ![![1, -1, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]),
    .inr (26, ![![1, 0, 0, -3], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (60, ![![1, 0, -2, 1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (61, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (62, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (63, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (63, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (62, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (61, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (60, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, -2, 0], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (29, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, 0, -1], ![0, -1, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (11, ![![1, 0, -4], ![0, -1, -4], ![0, 0, -6], ![0, 0, 4]]), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -3], ![0, -1, 0], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -1, -1], ![0, 0, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (5, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (54, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (56, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (57, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (59, ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (58, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (57, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (56, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (55, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (54, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (5, ![![1, 0, -1], ![0, -1, 1], ![0, 0, 1], ![0, 0, -1]]),
    .inl (2, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -2], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -4], ![0, -1, 0], ![0, 0, -3], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, 0, 1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (25, ![![1, 0, -2, 0], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (10, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (51, ![![1, 0, -2, 1], ![0, 1, -1, -1], ![0, 0, -1, 1], ![0, 0, 0, 1]]),
    .inr (52, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (13, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (53, ![![1, 0, -2, -1], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]),
    .inr (53, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (13, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (52, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (51, ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (10, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inr (25, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inl (4, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (1, ![![1, 0, -1], ![0, -1, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -2], ![0, -1, -3], ![0, 0, -3], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -6], ![0, -1, 2], ![0, 0, -4], ![0, 0, -4]]),
    .inl (12, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (3, ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (27, ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (32, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (34, ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (33, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (32, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (31, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inr (27, ![![1, 0, 0, -2], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, 1]]),
    .inr (30, ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]]),
    .inl (3, ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, 1]]),
    .inl (12, ![![1, 0, -1], ![0, -1, -3], ![0, 0, -2], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -2], ![0, -1, -6], ![0, 0, -4], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -2], ![0, -1, 2], ![0, 0, -1], ![0, 0, -2]]),
    .inl (1, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (4, ![![1, 0, -3], ![0, -1, 1], ![0, 0, -1], ![0, 0, -1]]),
    .inr (23, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, 0, -1], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]]),
    .inr (26, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (25, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (24, ![![1, 0, -2, -1], ![0, 1, -1, -2], ![0, 0, -1, 0], ![0, 0, 0, 1]]),
    .inr (23, ![![1, 0, -2, -1], ![0, 1, -1, 1], ![0, 0, -1, 1], ![0, 0, 0, -1]]),
    .inl (4, ![![1, 0, -1], ![0, -1, 2], ![0, 0, 1], ![0, 0, -1]]),
    .inl (1, ![![1, 0, -1], ![0, -2, 1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -3], ![0, 0, -1], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (10, ![![1, 0, -3], ![0, -1, 2], ![0, 0, -2], ![0, 0, -2]]),
    .inl (2, ![![1, -1, -1], ![0, 1, -1], ![0, -1, 0], ![0, -1, 0]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (3, ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, 1]]),
    .inl (2, ![![1, 0, -1], ![0, -2, -1], ![0, -1, 0], ![0, 1, 0]]),
    .inl (10, ![![1, 0, -1], ![0, -1, -4], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 04 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup04At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -4], ![0, -1, 6], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -2], ![0, -1, 3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -2], ![0, -1, 3], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, 0], ![0, -1, -4], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, 0], ![0, -1, -4], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, 0], ![0, -1, -8], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup04At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (4, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (4, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup04At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 04 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock04 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup04At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup04At14]

end Freely290
