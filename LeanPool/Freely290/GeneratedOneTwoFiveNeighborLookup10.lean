/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 10 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (201, 5), (202, 5),
    (203, 5), (204, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (205, 5), (206, 5), (207, 5),
    (208, 5), (209, 5), (210, 5), (211, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (201, 7), (206, 7), (212, 5), (213, 5), (214, 5),
    (215, 5), (216, 5), (217, 5), (218, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (202, 7), (207, 7), (213, 7), (219, 5), (220, 5), (221, 5),
    (222, 5), (223, 5), (224, 5), (225, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (203, 7), (208, 7), (214, 7), (220, 7), (226, 5), (227, 5), (228, 5),
    (229, 5), (230, 4), (224, 4), (218, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (204, 7), (209, 7), (215, 7), (221, 7), (227, 7), (231, 5), (232, 5),
    (233, 4), (229, 4), (223, 4), (217, 4), (211, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (210, 7), (216, 7), (222, 7), (228, 7), (232, 7), (234, 4), (232, 4),
    (228, 4), (222, 4), (216, 4), (210, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(211, 7), (217, 7), (223, 7), (229, 7), (233, 6), (232, 6), (231, 4), (227, 4),
    (221, 4), (215, 4), (209, 4), (204, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(218, 7), (224, 7), (230, 6), (229, 6), (228, 6), (227, 6), (226, 4), (220, 4),
    (214, 4), (208, 4), (203, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(225, 6), (224, 6), (223, 6), (222, 6), (221, 6), (220, 6), (219, 4), (213, 4),
    (207, 4), (202, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(218, 6), (217, 6), (216, 6), (215, 6), (214, 6), (213, 6), (212, 4), (206, 4),
    (201, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(211, 6), (210, 6), (209, 6), (208, 6), (207, 6), (206, 6), (205, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 10 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup10At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (204, 6), (203, 6), (202, 6), (201, 6), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup10At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (10, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup10At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (10, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup10At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock10 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup10At00, oneTwoFiveNeighborUpgradeLookup10At01,
    oneTwoFiveNeighborUpgradeLookup10At02, oneTwoFiveNeighborUpgradeLookup10At03,
    oneTwoFiveNeighborUpgradeLookup10At04, oneTwoFiveNeighborUpgradeLookup10At05,
    oneTwoFiveNeighborUpgradeLookup10At06, oneTwoFiveNeighborUpgradeLookup10At07,
    oneTwoFiveNeighborUpgradeLookup10At08, oneTwoFiveNeighborUpgradeLookup10At09,
    oneTwoFiveNeighborUpgradeLookup10At10, oneTwoFiveNeighborUpgradeLookup10At11,
    oneTwoFiveNeighborUpgradeLookup10At12, oneTwoFiveNeighborUpgradeLookup10At13,
    oneTwoFiveNeighborUpgradeLookup10At14, oneTwoFiveNeighborUpgradeLookup10At15,
    oneTwoFiveNeighborUpgradeLookup10At16]

end Freely290
