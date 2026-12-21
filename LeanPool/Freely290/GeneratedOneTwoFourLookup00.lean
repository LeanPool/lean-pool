/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFourEscalationRepresentatives
import LeanPool.Freely290.OneTwoFourBasisReplay

/-! # Checked signed 124 substitutions for first coordinate index 0
-/


@[expose] public section

namespace Freely290

open scoped OneTwoFourBasisReplay

/-- The one two four upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At00 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At00_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At00 k).1))
            (oneTwoFourUpgradeMatrix (0, 0, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At01 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At01_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At01 k).1))
            (oneTwoFourUpgradeMatrix (0, 1, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At02 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At02_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At02 k).1))
            (oneTwoFourUpgradeMatrix (0, 2, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At03 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At03_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At03 k).1))
            (oneTwoFourUpgradeMatrix (0, 3, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At04 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At04_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At04 k).1))
            (oneTwoFourUpgradeMatrix (0, 4, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At05 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At05_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At05 k).1))
            (oneTwoFourUpgradeMatrix (0, 5, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At06 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At06_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At06 k).1))
            (oneTwoFourUpgradeMatrix (0, 6, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At07 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (764, 7), (763, 7), (762, 7), (761, 6), (762, 6), (763, 6), (764, 6), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At07_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At07 k).1))
            (oneTwoFourUpgradeMatrix (0, 7, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At08 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (760, 7), (759, 7), (758, 7), (757, 7), (756, 6), (757, 6), (758, 6), (759, 6),
    (760, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup00At08_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At08 k).1))
            (oneTwoFourUpgradeMatrix (0, 8, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At09 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (755, 7),
    (754, 7), (753, 7), (752, 7), (751, 7), (750, 6), (751, 6), (752, 6), (753, 6),
    (754, 6), (755, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup00At09_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At09 k).1))
            (oneTwoFourUpgradeMatrix (0, 9, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At10 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (749, 5),
    (748, 5), (747, 5), (746, 5), (745, 5), (744, 4), (745, 4), (746, 4), (747, 4),
    (748, 4), (749, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup00At10_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At10 k).1))
            (oneTwoFourUpgradeMatrix (0, 10, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At11 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (755, 5),
    (754, 5), (753, 5), (752, 5), (751, 5), (750, 4), (751, 4), (752, 4), (753, 4),
    (754, 4), (755, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup00At11_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At11 k).1))
            (oneTwoFourUpgradeMatrix (0, 11, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At12 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (760, 5), (759, 5), (758, 5), (757, 5), (756, 4), (757, 4), (758, 4), (759, 4),
    (760, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup00At12_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At12 k).1))
            (oneTwoFourUpgradeMatrix (0, 12, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At13 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (764, 5), (763, 5), (762, 5), (761, 4), (762, 4), (763, 4), (764, 4), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At13_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At13 k).1))
            (oneTwoFourUpgradeMatrix (0, 13, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At14 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At14_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At14 k).1))
            (oneTwoFourUpgradeMatrix (0, 14, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 15 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At15 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At15_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At15 k).1))
            (oneTwoFourUpgradeMatrix (0, 15, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 16 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At16 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At16_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At16 k).1))
            (oneTwoFourUpgradeMatrix (0, 16, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 17 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At17 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At17_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 17, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At17 k).1))
            (oneTwoFourUpgradeMatrix (0, 17, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At17 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 18 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At18 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At18_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 18, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At18 k).1))
            (oneTwoFourUpgradeMatrix (0, 18, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At18 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 19 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At19 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At19_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 19, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At19 k).1))
            (oneTwoFourUpgradeMatrix (0, 19, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At19 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 00 20 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup00At20 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup00At20_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (0, 20, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup00At20 k).1))
            (oneTwoFourUpgradeMatrix (0, 20, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup00At20 k).2) =
          true :=
  by decide +kernel

end Freely290
