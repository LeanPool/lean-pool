/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 09 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (190, 6), (191, 6), (192, 6), (193, 6), (194, 6), (195, 6), (196, 6), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (197, 6), (198, 6), (199, 6),
    (200, 6), (201, 6), (202, 6), (203, 6), (204, 6), (205, 6), (206, 4), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (207, 6), (208, 6), (209, 6), (210, 6),
    (211, 6), (212, 6), (213, 6), (214, 6), (215, 6), (216, 4), (205, 4), (196, 4),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (207, 7), (217, 6), (218, 6), (219, 6), (220, 6), (221, 6),
    (222, 6), (223, 6), (224, 6), (225, 4), (215, 4), (204, 4), (195, 4), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (197, 7), (208, 7), (218, 7), (226, 6), (227, 6), (228, 6), (229, 6),
    (230, 6), (231, 6), (232, 4), (224, 4), (214, 4), (203, 4), (194, 4), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (198, 7), (209, 7), (219, 7), (227, 7), (233, 6), (234, 6), (235, 6), (236, 6),
    (237, 4), (231, 4), (223, 4), (213, 4), (202, 4), (193, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (190, 7), (199, 7),
    (210, 7), (220, 7), (228, 7), (234, 7), (238, 6), (239, 6), (240, 4), (236, 4),
    (230, 4), (222, 4), (212, 4), (201, 4), (192, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (191, 7), (200, 7), (211, 7),
    (221, 7), (229, 7), (235, 7), (239, 7), (241, 4), (239, 4), (235, 4), (229, 4),
    (221, 4), (211, 4), (200, 4), (191, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (192, 7), (201, 7), (212, 7),
    (222, 7), (230, 7), (236, 7), (240, 5), (239, 5), (238, 4), (234, 4), (228, 4),
    (220, 4), (210, 4), (199, 4), (190, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (193, 7), (202, 7), (213, 7), (223, 7),
    (231, 7), (237, 5), (236, 5), (235, 5), (234, 5), (233, 4), (227, 4), (219, 4),
    (209, 4), (198, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (194, 7), (203, 7), (214, 7), (224, 7), (232, 5),
    (231, 5), (230, 5), (229, 5), (228, 5), (227, 5), (226, 4), (218, 4), (208, 4),
    (197, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (195, 7), (204, 7), (215, 7), (225, 5), (224, 5), (223, 5),
    (222, 5), (221, 5), (220, 5), (219, 5), (218, 5), (217, 4), (207, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (196, 7), (205, 7), (216, 5), (215, 5), (214, 5), (213, 5), (212, 5),
    (211, 5), (210, 5), (209, 5), (208, 5), (207, 5), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (206, 5), (205, 5), (204, 5), (203, 5), (202, 5), (201, 5), (200, 5),
    (199, 5), (198, 5), (197, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (196, 5), (195, 5), (194, 5), (193, 5), (192, 5), (191, 5), (190, 5),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 09 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup09At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup09At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (9, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup09At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (9, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup09At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 09 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock09 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup09At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup09At16]

end Freely290
