/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (235, 1), (236, 1), (237, 1),
    (238, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (235, 3), (239, 1), (240, 1), (241, 1), (242, 1),
    (243, 1), (244, 1)]

theorem oneTwoFiveNeighborUpgradeLookup01At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (236, 3), (240, 3), (245, 1), (246, 1), (247, 1), (248, 1),
    (249, 1), (250, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (237, 3), (241, 3), (246, 3), (251, 1), (252, 1), (253, 1), (254, 0),
    (249, 0), (244, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (238, 3), (242, 3), (247, 3), (252, 3), (255, 1), (256, 0), (253, 0),
    (248, 0), (243, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (243, 3), (248, 3), (253, 3), (256, 2), (255, 0), (252, 0), (247, 0),
    (242, 0), (238, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (244, 3), (249, 3), (254, 2), (253, 2), (252, 2), (251, 0), (246, 0), (241, 0),
    (237, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (250, 2), (249, 2), (248, 2), (247, 2), (246, 2), (245, 0), (240, 0), (236, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (244, 2), (243, 2), (242, 2), (241, 2), (240, 2), (239, 0), (235, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (238, 2), (237, 2), (236, 2), (235, 2), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 01 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup01At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup01At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (1, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup01At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (1, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup01At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock01 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup01At00, oneTwoFiveNeighborUpgradeLookup01At01,
    oneTwoFiveNeighborUpgradeLookup01At02, oneTwoFiveNeighborUpgradeLookup01At03,
    oneTwoFiveNeighborUpgradeLookup01At04, oneTwoFiveNeighborUpgradeLookup01At05,
    oneTwoFiveNeighborUpgradeLookup01At06, oneTwoFiveNeighborUpgradeLookup01At07,
    oneTwoFiveNeighborUpgradeLookup01At08, oneTwoFiveNeighborUpgradeLookup01At09,
    oneTwoFiveNeighborUpgradeLookup01At10, oneTwoFiveNeighborUpgradeLookup01At11,
    oneTwoFiveNeighborUpgradeLookup01At12, oneTwoFiveNeighborUpgradeLookup01At13,
    oneTwoFiveNeighborUpgradeLookup01At14, oneTwoFiveNeighborUpgradeLookup01At15,
    oneTwoFiveNeighborUpgradeLookup01At16]

end Freely290
