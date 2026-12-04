/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 02 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (242, 2),
    (243, 2), (244, 2), (245, 2), (246, 2), (247, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (248, 2), (249, 2), (250, 2),
    (251, 2), (252, 2), (253, 2), (254, 2), (255, 2), (256, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (257, 2), (258, 2), (259, 2), (260, 2), (261, 2),
    (262, 2), (263, 2), (264, 2), (265, 0), (255, 0), (247, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (248, 3), (258, 3), (266, 2), (267, 2), (268, 2), (269, 2), (270, 2),
    (271, 2), (272, 0), (264, 0), (254, 0), (246, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (249, 3), (259, 3), (267, 3), (273, 2), (274, 2), (275, 2), (276, 2),
    (277, 0), (271, 0), (263, 0), (253, 0), (245, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (242, 3),
    (250, 3), (260, 3), (268, 3), (274, 3), (278, 2), (279, 2), (280, 0), (276, 0),
    (270, 0), (262, 0), (252, 0), (244, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (243, 3), (251, 3),
    (261, 3), (269, 3), (275, 3), (279, 3), (281, 0), (279, 0), (275, 0), (269, 0),
    (261, 0), (251, 0), (243, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (244, 3), (252, 3), (262, 3),
    (270, 3), (276, 3), (280, 1), (279, 1), (278, 0), (274, 0), (268, 0), (260, 0),
    (250, 0), (242, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (245, 3), (253, 3), (263, 3),
    (271, 3), (277, 1), (276, 1), (275, 1), (274, 1), (273, 0), (267, 0), (259, 0),
    (249, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (246, 3), (254, 3), (264, 3), (272, 1),
    (271, 1), (270, 1), (269, 1), (268, 1), (267, 1), (266, 0), (258, 0), (248, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (247, 3), (255, 3), (265, 1), (264, 1), (263, 1),
    (262, 1), (261, 1), (260, 1), (259, 1), (258, 1), (257, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (256, 1), (255, 1), (254, 1), (253, 1), (252, 1),
    (251, 1), (250, 1), (249, 1), (248, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (247, 1), (246, 1), (245, 1), (244, 1), (243, 1),
    (242, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 02 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup02At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup02At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (2, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup02At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (2, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup02At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 02 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock02 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup02At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup02At16]

end Freely290
