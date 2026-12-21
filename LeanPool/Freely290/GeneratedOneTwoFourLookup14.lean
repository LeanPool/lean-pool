/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFourEscalationRepresentatives
import LeanPool.Freely290.OneTwoFourBasisReplay

/-! # Checked signed 124 substitutions for first coordinate index 14
-/


@[expose] public section

namespace Freely290

open scoped OneTwoFourBasisReplay

/-- The one two four upgrade lookup 14 00 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At00 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At00_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At00 k).1))
            (oneTwoFourUpgradeMatrix (14, 0, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At00 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 01 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At01 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At01_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At01 k).1))
            (oneTwoFourUpgradeMatrix (14, 1, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At01 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 02 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At02 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At02_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At02 k).1))
            (oneTwoFourUpgradeMatrix (14, 2, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At02 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 03 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At03 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At03_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At03 k).1))
            (oneTwoFourUpgradeMatrix (14, 3, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At03 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 04 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At04 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At04_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At04 k).1))
            (oneTwoFourUpgradeMatrix (14, 4, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At04 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 05 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At05 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At05_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At05 k).1))
            (oneTwoFourUpgradeMatrix (14, 5, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At05 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 06 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At06 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At06_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At06 k).1))
            (oneTwoFourUpgradeMatrix (14, 6, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At06 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 07 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At07 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (764, 3), (763, 3), (762, 3), (761, 2), (762, 2), (763, 2), (764, 2), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At07_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At07 k).1))
            (oneTwoFourUpgradeMatrix (14, 7, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At07 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 08 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At08 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (760, 3), (759, 3), (758, 3), (757, 3), (756, 2), (757, 2), (758, 2), (759, 2),
    (760, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup14At08_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At08 k).1))
            (oneTwoFourUpgradeMatrix (14, 8, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At08 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 09 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At09 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (755, 3),
    (754, 3), (753, 3), (752, 3), (751, 3), (750, 2), (751, 2), (752, 2), (753, 2),
    (754, 2), (755, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup14At09_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At09 k).1))
            (oneTwoFourUpgradeMatrix (14, 9, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At09 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 10 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At10 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (749, 1),
    (748, 1), (747, 1), (746, 1), (745, 1), (744, 0), (745, 0), (746, 0), (747, 0),
    (748, 0), (749, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup14At10_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At10 k).1))
            (oneTwoFourUpgradeMatrix (14, 10, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At10 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 11 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At11 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (755, 1),
    (754, 1), (753, 1), (752, 1), (751, 1), (750, 0), (751, 0), (752, 0), (753, 0),
    (754, 0), (755, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup14At11_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At11 k).1))
            (oneTwoFourUpgradeMatrix (14, 11, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At11 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 12 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At12 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (760, 1), (759, 1), (758, 1), (757, 1), (756, 0), (757, 0), (758, 0), (759, 0),
    (760, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFourUpgradeLookup14At12_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At12 k).1))
            (oneTwoFourUpgradeMatrix (14, 12, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At12 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 13 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At13 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (764, 1), (763, 1), (762, 1), (761, 0), (762, 0), (763, 0), (764, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At13_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At13 k).1))
            (oneTwoFourUpgradeMatrix (14, 13, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At13 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 14 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At14 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At14_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At14 k).1))
            (oneTwoFourUpgradeMatrix (14, 14, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At14 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 15 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At15 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At15_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At15 k).1))
            (oneTwoFourUpgradeMatrix (14, 15, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At15 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 16 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At16 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At16_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At16 k).1))
            (oneTwoFourUpgradeMatrix (14, 16, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At16 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 17 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At17 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At17_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 17, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At17 k).1))
            (oneTwoFourUpgradeMatrix (14, 17, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At17 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 18 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At18 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At18_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 18, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At18 k).1))
            (oneTwoFourUpgradeMatrix (14, 18, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At18 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 19 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At19 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At19_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 19, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At19 k).1))
            (oneTwoFourUpgradeMatrix (14, 19, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At19 k).2) =
          true :=
  by decide +kernel

/-- The one two four upgrade lookup 14 20 table for finite certificate replay. -/
def oneTwoFourUpgradeLookup14At20 : Fin 29 → (Fin 765 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFourUpgradeLookup14At20_checked :
    ∀ k : Fin 29,
      OneTwoFourUpgradeValid (14, 20, k) →
        matrixChangeOfBasisCheck
            (oneTwoFourUpgradeMatrix
              (oneTwoFourUpgradeRepresentativeCodes (oneTwoFourUpgradeLookup14At20 k).1))
            (oneTwoFourUpgradeMatrix (14, 20, k))
            (oneTwoFourUpgradeSignedPermutations (oneTwoFourUpgradeLookup14At20 k).2) =
          true :=
  by decide +kernel

end Freely290
