/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 11

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 11 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (282, 6),
    (283, 6), (284, 6), (285, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (286, 6), (287, 6), (288, 6),
    (289, 6), (290, 6), (291, 6), (292, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (293, 6), (294, 6), (295, 6), (296, 6), (297, 6),
    (298, 6), (299, 4), (291, 4), (285, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (286, 7), (294, 7), (300, 6), (301, 6), (302, 6), (303, 6), (304, 4),
    (298, 4), (290, 4), (284, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (287, 7), (295, 7), (301, 7), (305, 6), (306, 6), (307, 4), (303, 4),
    (297, 4), (289, 4), (283, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (282, 7),
    (288, 7), (296, 7), (302, 7), (306, 7), (308, 4), (306, 4), (302, 4), (296, 4),
    (288, 4), (282, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (283, 7), (289, 7),
    (297, 7), (303, 7), (307, 5), (306, 5), (305, 4), (301, 4), (295, 4), (287, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (284, 7), (290, 7), (298, 7),
    (304, 5), (303, 5), (302, 5), (301, 5), (300, 4), (294, 4), (286, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (285, 7), (291, 7), (299, 5),
    (298, 5), (297, 5), (296, 5), (295, 5), (294, 5), (293, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (292, 5), (291, 5), (290, 5),
    (289, 5), (288, 5), (287, 5), (286, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (285, 5), (284, 5), (283, 5),
    (282, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 11 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup11At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup11At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (11, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup11At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (11, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup11At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 11 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock11 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup11At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup11At16]

end Freely290
