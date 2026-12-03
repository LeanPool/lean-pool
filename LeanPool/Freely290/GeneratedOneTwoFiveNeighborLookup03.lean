/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 03 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (159, 1), (160, 1), (161, 1), (162, 1), (163, 1),
    (164, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (159, 3), (165, 1), (166, 1), (167, 1), (168, 1), (169, 1), (170, 1),
    (171, 1), (172, 1)]

theorem oneTwoFiveNeighborUpgradeLookup03At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (160, 3), (166, 3), (173, 1), (174, 1), (175, 1), (176, 1), (177, 1),
    (178, 1), (179, 1), (180, 1)]

theorem oneTwoFiveNeighborUpgradeLookup03At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (161, 3), (167, 3), (174, 3), (181, 1), (182, 1), (183, 1), (184, 1), (185, 1),
    (186, 1), (187, 1), (188, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (162, 3),
    (168, 3), (175, 3), (182, 3), (189, 1), (190, 1), (191, 1), (192, 1), (193, 1),
    (194, 0), (187, 0), (180, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (163, 3), (169, 3),
    (176, 3), (183, 3), (190, 3), (195, 1), (196, 1), (197, 1), (198, 0), (193, 0),
    (186, 0), (179, 0), (172, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (164, 3), (170, 3), (177, 3),
    (184, 3), (191, 3), (196, 3), (199, 1), (200, 0), (197, 0), (192, 0), (185, 0),
    (178, 0), (171, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (171, 3), (178, 3), (185, 3),
    (192, 3), (197, 3), (200, 2), (199, 0), (196, 0), (191, 0), (184, 0), (177, 0),
    (170, 0), (164, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (172, 3), (179, 3), (186, 3),
    (193, 3), (198, 2), (197, 2), (196, 2), (195, 0), (190, 0), (183, 0), (176, 0),
    (169, 0), (163, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (180, 3), (187, 3), (194, 2),
    (193, 2), (192, 2), (191, 2), (190, 2), (189, 0), (182, 0), (175, 0), (168, 0),
    (162, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (188, 2), (187, 2), (186, 2),
    (185, 2), (184, 2), (183, 2), (182, 2), (181, 0), (174, 0), (167, 0), (161, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (180, 2), (179, 2), (178, 2),
    (177, 2), (176, 2), (175, 2), (174, 2), (173, 0), (166, 0), (160, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (172, 2), (171, 2), (170, 2),
    (169, 2), (168, 2), (167, 2), (166, 2), (165, 0), (159, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (164, 2), (163, 2), (162, 2),
    (161, 2), (160, 2), (159, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 03 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup03At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup03At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (3, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup03At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (3, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup03At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock03 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup03At00, oneTwoFiveNeighborUpgradeLookup03At01,
    oneTwoFiveNeighborUpgradeLookup03At02, oneTwoFiveNeighborUpgradeLookup03At03,
    oneTwoFiveNeighborUpgradeLookup03At04, oneTwoFiveNeighborUpgradeLookup03At05,
    oneTwoFiveNeighborUpgradeLookup03At06, oneTwoFiveNeighborUpgradeLookup03At07,
    oneTwoFiveNeighborUpgradeLookup03At08, oneTwoFiveNeighborUpgradeLookup03At09,
    oneTwoFiveNeighborUpgradeLookup03At10, oneTwoFiveNeighborUpgradeLookup03At11,
    oneTwoFiveNeighborUpgradeLookup03At12, oneTwoFiveNeighborUpgradeLookup03At13,
    oneTwoFiveNeighborUpgradeLookup03At14, oneTwoFiveNeighborUpgradeLookup03At15,
    oneTwoFiveNeighborUpgradeLookup03At16]

end Freely290
