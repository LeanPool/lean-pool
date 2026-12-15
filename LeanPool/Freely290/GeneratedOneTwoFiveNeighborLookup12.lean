/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 12 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (257, 5), (258, 5), (259, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (258, 7), (260, 5), (261, 5), (262, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (259, 7), (261, 7), (263, 4), (261, 4), (259, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (262, 6), (261, 6), (260, 4), (258, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (259, 6), (258, 6), (257, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 12 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup12At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup12At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (12, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup12At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (12, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup12At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock12 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup12At00, oneTwoFiveNeighborUpgradeLookup12At01,
    oneTwoFiveNeighborUpgradeLookup12At02, oneTwoFiveNeighborUpgradeLookup12At03,
    oneTwoFiveNeighborUpgradeLookup12At04, oneTwoFiveNeighborUpgradeLookup12At05,
    oneTwoFiveNeighborUpgradeLookup12At06, oneTwoFiveNeighborUpgradeLookup12At07,
    oneTwoFiveNeighborUpgradeLookup12At08, oneTwoFiveNeighborUpgradeLookup12At09,
    oneTwoFiveNeighborUpgradeLookup12At10, oneTwoFiveNeighborUpgradeLookup12At11,
    oneTwoFiveNeighborUpgradeLookup12At12, oneTwoFiveNeighborUpgradeLookup12At13,
    oneTwoFiveNeighborUpgradeLookup12At14, oneTwoFiveNeighborUpgradeLookup12At15,
    oneTwoFiveNeighborUpgradeLookup12At16]

end Freely290
