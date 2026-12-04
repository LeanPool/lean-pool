/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveEscalationRepresentatives

/-! # Generated one two five lookup 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup 12 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At00 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At00 k).1))
            (oneTwoFiveUpgradeMatrix (12, 0, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At01 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At01 k).1))
            (oneTwoFiveUpgradeMatrix (12, 1, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 02 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At02 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At02 k).1))
            (oneTwoFiveUpgradeMatrix (12, 2, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At03 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At03 k).1))
            (oneTwoFiveUpgradeMatrix (12, 3, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 04 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At04 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At04 k).1))
            (oneTwoFiveUpgradeMatrix (12, 4, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 05 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At05 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At05 k).1))
            (oneTwoFiveUpgradeMatrix (12, 5, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 06 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At06 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (529, 4), (528, 4), (527, 4), (526, 5), (527, 5), (528, 5), (529, 5), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At06 k).1))
            (oneTwoFiveUpgradeMatrix (12, 6, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 07 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At07 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (525, 4), (524, 4), (523, 4), (522, 4), (521, 5), (522, 5), (523, 5), (524, 5),
    (525, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup12At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At07 k).1))
            (oneTwoFiveUpgradeMatrix (12, 7, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 08 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At08 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (520, 6), (519, 6), (518, 6), (517, 6), (516, 7), (517, 7), (518, 7), (519, 7),
    (520, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup12At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At08 k).1))
            (oneTwoFiveUpgradeMatrix (12, 8, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 09 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At09 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (525, 6), (524, 6), (523, 6), (522, 6), (521, 7), (522, 7), (523, 7), (524, 7),
    (525, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup12At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At09 k).1))
            (oneTwoFiveUpgradeMatrix (12, 9, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 10 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At10 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (529, 6), (528, 6), (527, 6), (526, 7), (527, 7), (528, 7), (529, 7), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At10 k).1))
            (oneTwoFiveUpgradeMatrix (12, 10, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At11 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At11 k).1))
            (oneTwoFiveUpgradeMatrix (12, 11, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At12 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At12 k).1))
            (oneTwoFiveUpgradeMatrix (12, 12, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 13 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At13 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At13 k).1))
            (oneTwoFiveUpgradeMatrix (12, 13, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 14 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At14 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At14 k).1))
            (oneTwoFiveUpgradeMatrix (12, 14, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 15 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At15 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At15 k).1))
            (oneTwoFiveUpgradeMatrix (12, 15, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 12 16 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup12At16 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup12At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (12, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup12At16 k).1))
            (oneTwoFiveUpgradeMatrix (12, 16, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup12At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup block 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookupBlock12 : Fin 17 → (Fin 29 → (Fin 530 × Fin 8)) :=
  ![oneTwoFiveUpgradeLookup12At00, oneTwoFiveUpgradeLookup12At01,
    oneTwoFiveUpgradeLookup12At02, oneTwoFiveUpgradeLookup12At03,
    oneTwoFiveUpgradeLookup12At04, oneTwoFiveUpgradeLookup12At05,
    oneTwoFiveUpgradeLookup12At06, oneTwoFiveUpgradeLookup12At07,
    oneTwoFiveUpgradeLookup12At08, oneTwoFiveUpgradeLookup12At09,
    oneTwoFiveUpgradeLookup12At10, oneTwoFiveUpgradeLookup12At11,
    oneTwoFiveUpgradeLookup12At12, oneTwoFiveUpgradeLookup12At13,
    oneTwoFiveUpgradeLookup12At14, oneTwoFiveUpgradeLookup12At15,
    oneTwoFiveUpgradeLookup12At16]

end Freely290
