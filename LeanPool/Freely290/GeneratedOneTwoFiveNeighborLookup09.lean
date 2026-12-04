/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 09 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (159, 5), (160, 5),
    (161, 5), (162, 5), (163, 5), (164, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (159, 7), (165, 5), (166, 5),
    (167, 5), (168, 5), (169, 5), (170, 5), (171, 5), (172, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (160, 7), (166, 7), (173, 5), (174, 5),
    (175, 5), (176, 5), (177, 5), (178, 5), (179, 5), (180, 5), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (161, 7), (167, 7), (174, 7), (181, 5), (182, 5),
    (183, 5), (184, 5), (185, 5), (186, 5), (187, 5), (188, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (162, 7), (168, 7), (175, 7), (182, 7), (189, 5), (190, 5),
    (191, 5), (192, 5), (193, 5), (194, 4), (187, 4), (180, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (163, 7), (169, 7), (176, 7), (183, 7), (190, 7), (195, 5), (196, 5),
    (197, 5), (198, 4), (193, 4), (186, 4), (179, 4), (172, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (164, 7), (170, 7), (177, 7), (184, 7), (191, 7), (196, 7), (199, 5),
    (200, 4), (197, 4), (192, 4), (185, 4), (178, 4), (171, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (171, 7), (178, 7), (185, 7), (192, 7), (197, 7), (200, 6), (199, 4),
    (196, 4), (191, 4), (184, 4), (177, 4), (170, 4), (164, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(172, 7), (179, 7), (186, 7), (193, 7), (198, 6), (197, 6), (196, 6), (195, 4),
    (190, 4), (183, 4), (176, 4), (169, 4), (163, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(180, 7), (187, 7), (194, 6), (193, 6), (192, 6), (191, 6), (190, 6), (189, 4),
    (182, 4), (175, 4), (168, 4), (162, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(188, 6), (187, 6), (186, 6), (185, 6), (184, 6), (183, 6), (182, 6), (181, 4),
    (174, 4), (167, 4), (161, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(180, 6), (179, 6), (178, 6), (177, 6), (176, 6), (175, 6), (174, 6), (173, 4),
    (166, 4), (160, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(172, 6), (171, 6), (170, 6), (169, 6), (168, 6), (167, 6), (166, 6), (165, 4),
    (159, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 09 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup09At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (164, 6), (163, 6), (162, 6), (161, 6), (160, 6), (159, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup09At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (9, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup09At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (9, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup09At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock09 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup09At00, oneTwoFiveNeighborUpgradeLookup09At01,
    oneTwoFiveNeighborUpgradeLookup09At02, oneTwoFiveNeighborUpgradeLookup09At03,
    oneTwoFiveNeighborUpgradeLookup09At04, oneTwoFiveNeighborUpgradeLookup09At05,
    oneTwoFiveNeighborUpgradeLookup09At06, oneTwoFiveNeighborUpgradeLookup09At07,
    oneTwoFiveNeighborUpgradeLookup09At08, oneTwoFiveNeighborUpgradeLookup09At09,
    oneTwoFiveNeighborUpgradeLookup09At10, oneTwoFiveNeighborUpgradeLookup09At11,
    oneTwoFiveNeighborUpgradeLookup09At12, oneTwoFiveNeighborUpgradeLookup09At13,
    oneTwoFiveNeighborUpgradeLookup09At14, oneTwoFiveNeighborUpgradeLookup09At15,
    oneTwoFiveNeighborUpgradeLookup09At16]

end Freely290
