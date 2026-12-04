/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 05 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (65, 2), (66, 2), (67, 2), (68, 2), (69, 2), (70, 2), (71, 2), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (72, 2), (73, 2),
    (74, 2), (75, 2), (76, 2), (77, 2), (78, 2), (79, 2), (80, 2), (81, 2), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (82, 2), (83, 2), (84, 2), (85, 2),
    (86, 2), (87, 2), (88, 2), (89, 2), (90, 2), (91, 2), (92, 0), (81, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (93, 2), (94, 2), (95, 2), (96, 2), (97, 2), (98, 2),
    (99, 2), (100, 2), (101, 2), (102, 2), (103, 0), (91, 0), (80, 0), (71, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (82, 3), (94, 3), (104, 2), (105, 2), (106, 2), (107, 2), (108, 2),
    (109, 2), (110, 2), (111, 2), (112, 0), (102, 0), (90, 0), (79, 0), (70, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (72, 3), (83, 3), (95, 3), (105, 3), (113, 2), (114, 2), (115, 2), (116, 2), (117, 2),
    (118, 2), (119, 0), (111, 0), (101, 0), (89, 0), (78, 0), (69, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (73, 3),
    (84, 3), (96, 3), (106, 3), (114, 3), (120, 2), (121, 2), (122, 2), (123, 2),
    (124, 0), (118, 0), (110, 0), (100, 0), (88, 0), (77, 0), (68, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (65, 3), (74, 3), (85, 3),
    (97, 3), (107, 3), (115, 3), (121, 3), (125, 2), (126, 2), (127, 0), (123, 0),
    (117, 0), (109, 0), (99, 0), (87, 0), (76, 0), (67, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (66, 3), (75, 3), (86, 3), (98, 3),
    (108, 3), (116, 3), (122, 3), (126, 3), (128, 0), (126, 0), (122, 0), (116, 0),
    (108, 0), (98, 0), (86, 0), (75, 0), (66, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (67, 3), (76, 3), (87, 3), (99, 3), (109, 3),
    (117, 3), (123, 3), (127, 1), (126, 1), (125, 0), (121, 0), (115, 0), (107, 0),
    (97, 0), (85, 0), (74, 0), (65, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (68, 3), (77, 3), (88, 3), (100, 3), (110, 3),
    (118, 3), (124, 1), (123, 1), (122, 1), (121, 1), (120, 0), (114, 0), (106, 0),
    (96, 0), (84, 0), (73, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (69, 3), (78, 3), (89, 3), (101, 3), (111, 3), (119, 1),
    (118, 1), (117, 1), (116, 1), (115, 1), (114, 1), (113, 0), (105, 0), (95, 0),
    (83, 0), (72, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (70, 3), (79, 3), (90, 3), (102, 3), (112, 1), (111, 1), (110, 1),
    (109, 1), (108, 1), (107, 1), (106, 1), (105, 1), (104, 0), (94, 0), (82, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (71, 3), (80, 3), (91, 3), (103, 1), (102, 1), (101, 1), (100, 1), (99, 1),
    (98, 1), (97, 1), (96, 1), (95, 1), (94, 1), (93, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (81, 3), (92, 1), (91, 1), (90, 1), (89, 1), (88, 1), (87, 1), (86, 1),
    (85, 1), (84, 1), (83, 1), (82, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (81, 1), (80, 1), (79, 1), (78, 1), (77, 1), (76, 1), (75, 1), (74, 1),
    (73, 1), (72, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 05 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup05At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (71, 1), (70, 1), (69, 1), (68, 1), (67, 1), (66, 1), (65, 1), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup05At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (5, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup05At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (5, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup05At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 05 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock05 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup05At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup05At16]

end Freely290
