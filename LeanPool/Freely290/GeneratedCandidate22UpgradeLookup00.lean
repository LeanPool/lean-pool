/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets

/-! # Generated candidate 22 upgrade lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The one two five neighbor twenty two upgrade lookup 00 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At00 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At00_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 0, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 0, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At00 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At01 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At01_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 1, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 1, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At01 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At02 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At02_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 2, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 2, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At02 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At03 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At03_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 3, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 3, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At03 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At04 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At04_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 4, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 4, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At04 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At05 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, -2], ![0, 0, 0], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At05_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 5, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 5, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At05 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At06 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -12], ![0, -1, -2], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -6], ![0, -1, -1], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 0], ![0, 0, 1], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -8], ![0, -1, 0], ![0, 0, 2], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At06_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 6, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 6, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At06 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At07 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (12, ![![1, 0, -7], ![0, -1, -1], ![0, 0, -2], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -5], ![0, -1, 0], ![0, 0, 0], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -3], ![0, -1, 1], ![0, 0, 2], ![0, 0, -2]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At07_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 7, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 7, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At07 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At08 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (11, ![![1, 0, -12], ![0, -1, 0], ![0, 0, -2], ![0, 0, -4]]),
    .inl (10, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -6], ![0, -1, 0], ![0, 0, -1], ![0, 0, -2]]),
    .inl (12, ![![1, 0, -4], ![0, -1, 1], ![0, 0, 1], ![0, 0, -2]]),
    .inl (10, ![![1, 0, -4], ![0, -1, 1], ![0, 0, 1], ![0, 0, -2]]),
    .inl (11, ![![1, 0, -8], ![0, -1, 2], ![0, 0, 2], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At08_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 8, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 8, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At08 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At09 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, -4]]),
    .inl (11, ![![1, 0, -10], ![0, -1, 2], ![0, 0, 0], ![0, 0, -4]]), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At09_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 9, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 9, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At09 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At10 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At10_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 10, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 10, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At10 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At11 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At11_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 11, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 11, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At11 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At12 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At12_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 12, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 12, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At12 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At13 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At13_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 13, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 13, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At13 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup 00 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookup00At14 :
    Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![.inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0),
    .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0), .inl (0, 0)]

theorem oneTwoFiveNeighborTwentyTwoUpgradeLookup00At14_checked :
    ∀ c : Fin 23,
      OneTwoFiveNeighborTwentyTwoUpgradeValid (0, 14, c) →
        oneTwoFiveNeighborTwentyTwoUpgradeSubformCheck (0, 14, c)
            (oneTwoFiveNeighborTwentyTwoUpgradeLookup00At14 c) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty two upgrade lookup block 00 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyTwoUpgradeLookupBlock00 :
    Fin 15 → Fin 23 → OneTwoFiveNeighborTwentyTwoUpgradeSubformWitness :=
  ![oneTwoFiveNeighborTwentyTwoUpgradeLookup00At00,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At01,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At02,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At03,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At04,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At05,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At06,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At07,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At08,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At09,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At10,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At11,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At12,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At13,
    oneTwoFiveNeighborTwentyTwoUpgradeLookup00At14]

end Freely290
