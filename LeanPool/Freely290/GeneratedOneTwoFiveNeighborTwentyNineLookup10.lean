/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 10 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (242, 6),
    (243, 6), (244, 6), (245, 6), (246, 6), (247, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (248, 6), (249, 6), (250, 6),
    (251, 6), (252, 6), (253, 6), (254, 6), (255, 6), (256, 4), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (257, 6), (258, 6), (259, 6), (260, 6), (261, 6),
    (262, 6), (263, 6), (264, 6), (265, 4), (255, 4), (247, 4), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (248, 7), (258, 7), (266, 6), (267, 6), (268, 6), (269, 6), (270, 6),
    (271, 6), (272, 4), (264, 4), (254, 4), (246, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (249, 7), (259, 7), (267, 7), (273, 6), (274, 6), (275, 6), (276, 6),
    (277, 4), (271, 4), (263, 4), (253, 4), (245, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (242, 7),
    (250, 7), (260, 7), (268, 7), (274, 7), (278, 6), (279, 6), (280, 4), (276, 4),
    (270, 4), (262, 4), (252, 4), (244, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (243, 7), (251, 7),
    (261, 7), (269, 7), (275, 7), (279, 7), (281, 4), (279, 4), (275, 4), (269, 4),
    (261, 4), (251, 4), (243, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (244, 7), (252, 7), (262, 7),
    (270, 7), (276, 7), (280, 5), (279, 5), (278, 4), (274, 4), (268, 4), (260, 4),
    (250, 4), (242, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (245, 7), (253, 7), (263, 7),
    (271, 7), (277, 5), (276, 5), (275, 5), (274, 5), (273, 4), (267, 4), (259, 4),
    (249, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (246, 7), (254, 7), (264, 7), (272, 5),
    (271, 5), (270, 5), (269, 5), (268, 5), (267, 5), (266, 4), (258, 4), (248, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (247, 7), (255, 7), (265, 5), (264, 5), (263, 5),
    (262, 5), (261, 5), (260, 5), (259, 5), (258, 5), (257, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (256, 5), (255, 5), (254, 5), (253, 5), (252, 5),
    (251, 5), (250, 5), (249, 5), (248, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (247, 5), (246, 5), (245, 5), (244, 5), (243, 5),
    (242, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 10 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup10At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup10At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (10, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup10At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (10, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup10At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 10 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock10 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup10At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup10At16]

end Freely290
