/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveEscalationRepresentatives

/-! # Generated one two five lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At00 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At00 k).1))
            (oneTwoFiveUpgradeMatrix (0, 0, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At01 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At01 k).1))
            (oneTwoFiveUpgradeMatrix (0, 1, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At02 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At02 k).1))
            (oneTwoFiveUpgradeMatrix (0, 2, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At03 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At03 k).1))
            (oneTwoFiveUpgradeMatrix (0, 3, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At04 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At04 k).1))
            (oneTwoFiveUpgradeMatrix (0, 4, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At05 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At05 k).1))
            (oneTwoFiveUpgradeMatrix (0, 5, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At06 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (529, 0), (528, 0), (527, 0), (526, 1), (527, 1), (528, 1), (529, 1), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At06 k).1))
            (oneTwoFiveUpgradeMatrix (0, 6, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At07 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (525, 0), (524, 0), (523, 0), (522, 0), (521, 1), (522, 1), (523, 1), (524, 1),
    (525, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup00At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At07 k).1))
            (oneTwoFiveUpgradeMatrix (0, 7, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At08 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (520, 2), (519, 2), (518, 2), (517, 2), (516, 3), (517, 3), (518, 3), (519, 3),
    (520, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup00At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At08 k).1))
            (oneTwoFiveUpgradeMatrix (0, 8, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At09 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (525, 2), (524, 2), (523, 2), (522, 2), (521, 3), (522, 3), (523, 3), (524, 3),
    (525, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup00At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At09 k).1))
            (oneTwoFiveUpgradeMatrix (0, 9, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At10 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (529, 2), (528, 2), (527, 2), (526, 3), (527, 3), (528, 3), (529, 3), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At10 k).1))
            (oneTwoFiveUpgradeMatrix (0, 10, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At11 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At11 k).1))
            (oneTwoFiveUpgradeMatrix (0, 11, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At12 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At12 k).1))
            (oneTwoFiveUpgradeMatrix (0, 12, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At13 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At13 k).1))
            (oneTwoFiveUpgradeMatrix (0, 13, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At14 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At14 k).1))
            (oneTwoFiveUpgradeMatrix (0, 14, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 15 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At15 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At15 k).1))
            (oneTwoFiveUpgradeMatrix (0, 15, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 00 16 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup00At16 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup00At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup00At16 k).1))
            (oneTwoFiveUpgradeMatrix (0, 16, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup block 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookupBlock00 : Fin 17 → (Fin 29 → (Fin 530 × Fin 8)) :=
  ![oneTwoFiveUpgradeLookup00At00, oneTwoFiveUpgradeLookup00At01,
    oneTwoFiveUpgradeLookup00At02, oneTwoFiveUpgradeLookup00At03,
    oneTwoFiveUpgradeLookup00At04, oneTwoFiveUpgradeLookup00At05,
    oneTwoFiveUpgradeLookup00At06, oneTwoFiveUpgradeLookup00At07,
    oneTwoFiveUpgradeLookup00At08, oneTwoFiveUpgradeLookup00At09,
    oneTwoFiveUpgradeLookup00At10, oneTwoFiveUpgradeLookup00At11,
    oneTwoFiveUpgradeLookup00At12, oneTwoFiveUpgradeLookup00At13,
    oneTwoFiveUpgradeLookup00At14, oneTwoFiveUpgradeLookup00At15,
    oneTwoFiveUpgradeLookup00At16]

end Freely290
