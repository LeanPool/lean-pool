/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 08 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (129, 6), (130, 6), (131, 6), (132, 6), (133, 6), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (134, 6),
    (135, 6), (136, 6), (137, 6), (138, 6), (139, 6), (140, 6), (141, 6), (142, 6),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (143, 6), (144, 6), (145, 6),
    (146, 6), (147, 6), (148, 6), (149, 6), (150, 6), (151, 6), (152, 6), (153, 4),
    (142, 4), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (154, 6), (155, 6), (156, 6), (157, 6), (158, 6),
    (159, 6), (160, 6), (161, 6), (162, 6), (163, 6), (164, 4), (152, 4), (141, 4),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (143, 7), (155, 7), (165, 6), (166, 6), (167, 6), (168, 6), (169, 6),
    (170, 6), (171, 6), (172, 6), (173, 4), (163, 4), (151, 4), (140, 4), (133, 4),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (144, 7), (156, 7), (166, 7), (174, 6), (175, 6), (176, 6), (177, 6),
    (178, 6), (179, 6), (180, 4), (172, 4), (162, 4), (150, 4), (139, 4), (132, 4),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (134, 7),
    (145, 7), (157, 7), (167, 7), (175, 7), (181, 6), (182, 6), (183, 6), (184, 6),
    (185, 4), (179, 4), (171, 4), (161, 4), (149, 4), (138, 4), (131, 4), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (135, 7), (146, 7),
    (158, 7), (168, 7), (176, 7), (182, 7), (186, 6), (187, 6), (188, 4), (184, 4),
    (178, 4), (170, 4), (160, 4), (148, 4), (137, 4), (130, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (129, 7), (136, 7), (147, 7),
    (159, 7), (169, 7), (177, 7), (183, 7), (187, 7), (189, 4), (187, 4), (183, 4),
    (177, 4), (169, 4), (159, 4), (147, 4), (136, 4), (129, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 7), (137, 7), (148, 7), (160, 7),
    (170, 7), (178, 7), (184, 7), (188, 5), (187, 5), (186, 4), (182, 4), (176, 4),
    (168, 4), (158, 4), (146, 4), (135, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (131, 7), (138, 7), (149, 7), (161, 7), (171, 7),
    (179, 7), (185, 5), (184, 5), (183, 5), (182, 5), (181, 4), (175, 4), (167, 4),
    (157, 4), (145, 4), (134, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (132, 7), (139, 7), (150, 7), (162, 7), (172, 7), (180, 5),
    (179, 5), (178, 5), (177, 5), (176, 5), (175, 5), (174, 4), (166, 4), (156, 4),
    (144, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (133, 7), (140, 7), (151, 7), (163, 7), (173, 5), (172, 5), (171, 5),
    (170, 5), (169, 5), (168, 5), (167, 5), (166, 5), (165, 4), (155, 4), (143, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (141, 7), (152, 7), (164, 5), (163, 5), (162, 5), (161, 5), (160, 5),
    (159, 5), (158, 5), (157, 5), (156, 5), (155, 5), (154, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (142, 7), (153, 5), (152, 5), (151, 5), (150, 5), (149, 5), (148, 5),
    (147, 5), (146, 5), (145, 5), (144, 5), (143, 5), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (142, 5), (141, 5), (140, 5), (139, 5), (138, 5), (137, 5), (136, 5),
    (135, 5), (134, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 08 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup08At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (133, 5), (132, 5), (131, 5), (130, 5), (129, 5), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup08At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (8, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup08At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (8, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup08At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 08 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock08 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup08At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup08At16]

end Freely290
