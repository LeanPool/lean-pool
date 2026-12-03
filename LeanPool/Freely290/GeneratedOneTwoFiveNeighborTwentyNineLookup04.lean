/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 04 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (129, 2), (130, 2), (131, 2), (132, 2), (133, 2), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (134, 2),
    (135, 2), (136, 2), (137, 2), (138, 2), (139, 2), (140, 2), (141, 2), (142, 2),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (143, 2), (144, 2), (145, 2),
    (146, 2), (147, 2), (148, 2), (149, 2), (150, 2), (151, 2), (152, 2), (153, 0),
    (142, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (154, 2), (155, 2), (156, 2), (157, 2), (158, 2),
    (159, 2), (160, 2), (161, 2), (162, 2), (163, 2), (164, 0), (152, 0), (141, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (143, 3), (155, 3), (165, 2), (166, 2), (167, 2), (168, 2), (169, 2),
    (170, 2), (171, 2), (172, 2), (173, 0), (163, 0), (151, 0), (140, 0), (133, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (144, 3), (156, 3), (166, 3), (174, 2), (175, 2), (176, 2), (177, 2),
    (178, 2), (179, 2), (180, 0), (172, 0), (162, 0), (150, 0), (139, 0), (132, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (134, 3),
    (145, 3), (157, 3), (167, 3), (175, 3), (181, 2), (182, 2), (183, 2), (184, 2),
    (185, 0), (179, 0), (171, 0), (161, 0), (149, 0), (138, 0), (131, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (135, 3), (146, 3),
    (158, 3), (168, 3), (176, 3), (182, 3), (186, 2), (187, 2), (188, 0), (184, 0),
    (178, 0), (170, 0), (160, 0), (148, 0), (137, 0), (130, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (129, 3), (136, 3), (147, 3),
    (159, 3), (169, 3), (177, 3), (183, 3), (187, 3), (189, 0), (187, 0), (183, 0),
    (177, 0), (169, 0), (159, 0), (147, 0), (136, 0), (129, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (130, 3), (137, 3), (148, 3), (160, 3),
    (170, 3), (178, 3), (184, 3), (188, 1), (187, 1), (186, 0), (182, 0), (176, 0),
    (168, 0), (158, 0), (146, 0), (135, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (131, 3), (138, 3), (149, 3), (161, 3), (171, 3),
    (179, 3), (185, 1), (184, 1), (183, 1), (182, 1), (181, 0), (175, 0), (167, 0),
    (157, 0), (145, 0), (134, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (132, 3), (139, 3), (150, 3), (162, 3), (172, 3), (180, 1),
    (179, 1), (178, 1), (177, 1), (176, 1), (175, 1), (174, 0), (166, 0), (156, 0),
    (144, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (133, 3), (140, 3), (151, 3), (163, 3), (173, 1), (172, 1), (171, 1),
    (170, 1), (169, 1), (168, 1), (167, 1), (166, 1), (165, 0), (155, 0), (143, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (141, 3), (152, 3), (164, 1), (163, 1), (162, 1), (161, 1), (160, 1),
    (159, 1), (158, 1), (157, 1), (156, 1), (155, 1), (154, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (142, 3), (153, 1), (152, 1), (151, 1), (150, 1), (149, 1), (148, 1),
    (147, 1), (146, 1), (145, 1), (144, 1), (143, 1), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (142, 1), (141, 1), (140, 1), (139, 1), (138, 1), (137, 1), (136, 1),
    (135, 1), (134, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 04 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup04At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (133, 1), (132, 1), (131, 1), (130, 1), (129, 1), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup04At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (4, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup04At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (4, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup04At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 04 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock04 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup04At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup04At16]

end Freely290
