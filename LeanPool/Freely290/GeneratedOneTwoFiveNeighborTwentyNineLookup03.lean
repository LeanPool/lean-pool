/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 03 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (190, 2), (191, 2), (192, 2), (193, 2), (194, 2), (195, 2), (196, 2), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (197, 2), (198, 2), (199, 2),
    (200, 2), (201, 2), (202, 2), (203, 2), (204, 2), (205, 2), (206, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (207, 2), (208, 2), (209, 2), (210, 2),
    (211, 2), (212, 2), (213, 2), (214, 2), (215, 2), (216, 0), (205, 0), (196, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (207, 3), (217, 2), (218, 2), (219, 2), (220, 2), (221, 2),
    (222, 2), (223, 2), (224, 2), (225, 0), (215, 0), (204, 0), (195, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (197, 3), (208, 3), (218, 3), (226, 2), (227, 2), (228, 2), (229, 2),
    (230, 2), (231, 2), (232, 0), (224, 0), (214, 0), (203, 0), (194, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (198, 3), (209, 3), (219, 3), (227, 3), (233, 2), (234, 2), (235, 2), (236, 2),
    (237, 0), (231, 0), (223, 0), (213, 0), (202, 0), (193, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (190, 3), (199, 3),
    (210, 3), (220, 3), (228, 3), (234, 3), (238, 2), (239, 2), (240, 0), (236, 0),
    (230, 0), (222, 0), (212, 0), (201, 0), (192, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (191, 3), (200, 3), (211, 3),
    (221, 3), (229, 3), (235, 3), (239, 3), (241, 0), (239, 0), (235, 0), (229, 0),
    (221, 0), (211, 0), (200, 0), (191, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (192, 3), (201, 3), (212, 3),
    (222, 3), (230, 3), (236, 3), (240, 1), (239, 1), (238, 0), (234, 0), (228, 0),
    (220, 0), (210, 0), (199, 0), (190, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (193, 3), (202, 3), (213, 3), (223, 3),
    (231, 3), (237, 1), (236, 1), (235, 1), (234, 1), (233, 0), (227, 0), (219, 0),
    (209, 0), (198, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (194, 3), (203, 3), (214, 3), (224, 3), (232, 1),
    (231, 1), (230, 1), (229, 1), (228, 1), (227, 1), (226, 0), (218, 0), (208, 0),
    (197, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (195, 3), (204, 3), (215, 3), (225, 1), (224, 1), (223, 1),
    (222, 1), (221, 1), (220, 1), (219, 1), (218, 1), (217, 0), (207, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (196, 3), (205, 3), (216, 1), (215, 1), (214, 1), (213, 1), (212, 1),
    (211, 1), (210, 1), (209, 1), (208, 1), (207, 1), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (206, 1), (205, 1), (204, 1), (203, 1), (202, 1), (201, 1), (200, 1),
    (199, 1), (198, 1), (197, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (196, 1), (195, 1), (194, 1), (193, 1), (192, 1), (191, 1), (190, 1),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 03 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup03At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup03At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (3, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup03At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (3, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup03At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 03 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock03 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup03At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup03At16]

end Freely290
