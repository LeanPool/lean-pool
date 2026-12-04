/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 11

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 11 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (235, 5), (236, 5), (237, 5),
    (238, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (235, 7), (239, 5), (240, 5), (241, 5), (242, 5),
    (243, 5), (244, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (236, 7), (240, 7), (245, 5), (246, 5), (247, 5), (248, 5),
    (249, 5), (250, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (237, 7), (241, 7), (246, 7), (251, 5), (252, 5), (253, 5), (254, 4),
    (249, 4), (244, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (238, 7), (242, 7), (247, 7), (252, 7), (255, 5), (256, 4), (253, 4),
    (248, 4), (243, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (243, 7), (248, 7), (253, 7), (256, 6), (255, 4), (252, 4), (247, 4),
    (242, 4), (238, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(244, 7), (249, 7), (254, 6), (253, 6), (252, 6), (251, 4), (246, 4), (241, 4),
    (237, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(250, 6), (249, 6), (248, 6), (247, 6), (246, 6), (245, 4), (240, 4), (236, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(244, 6), (243, 6), (242, 6), (241, 6), (240, 6), (239, 4), (235, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (238, 6), (237, 6), (236, 6), (235, 6), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 11 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup11At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup11At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (11, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup11At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (11, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup11At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock11 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup11At00, oneTwoFiveNeighborUpgradeLookup11At01,
    oneTwoFiveNeighborUpgradeLookup11At02, oneTwoFiveNeighborUpgradeLookup11At03,
    oneTwoFiveNeighborUpgradeLookup11At04, oneTwoFiveNeighborUpgradeLookup11At05,
    oneTwoFiveNeighborUpgradeLookup11At06, oneTwoFiveNeighborUpgradeLookup11At07,
    oneTwoFiveNeighborUpgradeLookup11At08, oneTwoFiveNeighborUpgradeLookup11At09,
    oneTwoFiveNeighborUpgradeLookup11At10, oneTwoFiveNeighborUpgradeLookup11At11,
    oneTwoFiveNeighborUpgradeLookup11At12, oneTwoFiveNeighborUpgradeLookup11At13,
    oneTwoFiveNeighborUpgradeLookup11At14, oneTwoFiveNeighborUpgradeLookup11At15,
    oneTwoFiveNeighborUpgradeLookup11At16]

end Freely290
