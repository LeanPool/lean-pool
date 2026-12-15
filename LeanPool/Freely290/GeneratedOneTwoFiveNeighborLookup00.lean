/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (257, 1), (258, 1), (259, 1), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (258, 3), (260, 1), (261, 1), (262, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (259, 3), (261, 3), (263, 0), (261, 0), (259, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (262, 2), (261, 2), (260, 0), (258, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (259, 2), (258, 2), (257, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 00 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup00At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup00At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup00At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (0, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock00 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup00At00, oneTwoFiveNeighborUpgradeLookup00At01,
    oneTwoFiveNeighborUpgradeLookup00At02, oneTwoFiveNeighborUpgradeLookup00At03,
    oneTwoFiveNeighborUpgradeLookup00At04, oneTwoFiveNeighborUpgradeLookup00At05,
    oneTwoFiveNeighborUpgradeLookup00At06, oneTwoFiveNeighborUpgradeLookup00At07,
    oneTwoFiveNeighborUpgradeLookup00At08, oneTwoFiveNeighborUpgradeLookup00At09,
    oneTwoFiveNeighborUpgradeLookup00At10, oneTwoFiveNeighborUpgradeLookup00At11,
    oneTwoFiveNeighborUpgradeLookup00At12, oneTwoFiveNeighborUpgradeLookup00At13,
    oneTwoFiveNeighborUpgradeLookup00At14, oneTwoFiveNeighborUpgradeLookup00At15,
    oneTwoFiveNeighborUpgradeLookup00At16]

end Freely290
