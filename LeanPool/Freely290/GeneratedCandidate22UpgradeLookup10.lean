/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 10 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -8], ![0, -1, 2], ![0, 0, 2], ![0, 0, 4]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 1], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 1], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -12], ![0, -1, 0], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (12, ![![1, 0, -3], ![0, -1, 1], ![0, 0, 2], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -7], ![0, -1, -1], ![0, 0, -2], ![0, 0, 2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -8], ![0, -1, 0], ![0, 0, 2], ![0, 0, 4]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, 2]]),
    .inl (12, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, 2]]),
    .inl (10, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, 2]]),
    .inl (11, ![![1, 0, -12], ![0, -1, -2], ![0, 0, -2], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, 4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, 4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 10 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup10At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup10At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (10, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (10, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup10At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 10 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock10 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup10At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup10At14]

end Freely290
