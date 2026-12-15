/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 02 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (201, 1), (202, 1), (203, 1),
    (204, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (205, 1), (206, 1), (207, 1), (208, 1), (209, 1),
    (210, 1), (211, 1)]

theorem oneTwoFiveNeighborUpgradeLookup02At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (201, 3), (206, 3), (212, 1), (213, 1), (214, 1), (215, 1), (216, 1),
    (217, 1), (218, 1)]

theorem oneTwoFiveNeighborUpgradeLookup02At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (202, 3), (207, 3), (213, 3), (219, 1), (220, 1), (221, 1), (222, 1),
    (223, 1), (224, 1), (225, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (203, 3), (208, 3), (214, 3), (220, 3), (226, 1), (227, 1), (228, 1), (229, 1),
    (230, 0), (224, 0), (218, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (204, 3),
    (209, 3), (215, 3), (221, 3), (227, 3), (231, 1), (232, 1), (233, 0), (229, 0),
    (223, 0), (217, 0), (211, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (210, 3),
    (216, 3), (222, 3), (228, 3), (232, 3), (234, 0), (232, 0), (228, 0), (222, 0),
    (216, 0), (210, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (211, 3), (217, 3),
    (223, 3), (229, 3), (233, 2), (232, 2), (231, 0), (227, 0), (221, 0), (215, 0),
    (209, 0), (204, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 3), (224, 3),
    (230, 2), (229, 2), (228, 2), (227, 2), (226, 0), (220, 0), (214, 0), (208, 0),
    (203, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (225, 2), (224, 2),
    (223, 2), (222, 2), (221, 2), (220, 2), (219, 0), (213, 0), (207, 0), (202, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (218, 2), (217, 2),
    (216, 2), (215, 2), (214, 2), (213, 2), (212, 0), (206, 0), (201, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (211, 2), (210, 2),
    (209, 2), (208, 2), (207, 2), (206, 2), (205, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (204, 2),
    (203, 2), (202, 2), (201, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 02 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup02At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup02At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (2, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup02At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (2, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup02At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock02 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup02At00, oneTwoFiveNeighborUpgradeLookup02At01,
    oneTwoFiveNeighborUpgradeLookup02At02, oneTwoFiveNeighborUpgradeLookup02At03,
    oneTwoFiveNeighborUpgradeLookup02At04, oneTwoFiveNeighborUpgradeLookup02At05,
    oneTwoFiveNeighborUpgradeLookup02At06, oneTwoFiveNeighborUpgradeLookup02At07,
    oneTwoFiveNeighborUpgradeLookup02At08, oneTwoFiveNeighborUpgradeLookup02At09,
    oneTwoFiveNeighborUpgradeLookup02At10, oneTwoFiveNeighborUpgradeLookup02At11,
    oneTwoFiveNeighborUpgradeLookup02At12, oneTwoFiveNeighborUpgradeLookup02At13,
    oneTwoFiveNeighborUpgradeLookup02At14, oneTwoFiveNeighborUpgradeLookup02At15,
    oneTwoFiveNeighborUpgradeLookup02At16]

end Freely290
