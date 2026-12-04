/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborTwentyNineEscalationRepresentatives

/-! # Generated one two five neighbor twenty nine lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor twenty nine upgrade lookup 07 00 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At00 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (65, 6), (66, 6), (67, 6), (68, 6), (69, 6), (70, 6), (71, 6), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At00 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 0, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 01 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At01 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (72, 6), (73, 6),
    (74, 6), (75, 6), (76, 6), (77, 6), (78, 6), (79, 6), (80, 6), (81, 6), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At01 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 1, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 02 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At02 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (82, 6), (83, 6), (84, 6), (85, 6),
    (86, 6), (87, 6), (88, 6), (89, 6), (90, 6), (91, 6), (92, 4), (81, 4), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At02 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 2, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 03 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At03 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (93, 6), (94, 6), (95, 6), (96, 6), (97, 6), (98, 6),
    (99, 6), (100, 6), (101, 6), (102, 6), (103, 4), (91, 4), (80, 4), (71, 4), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At03 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 3, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 04 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At04 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (82, 7), (94, 7), (104, 6), (105, 6), (106, 6), (107, 6), (108, 6),
    (109, 6), (110, 6), (111, 6), (112, 4), (102, 4), (90, 4), (79, 4), (70, 4), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At04 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 4, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 05 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At05 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (72, 7), (83, 7), (95, 7), (105, 7), (113, 6), (114, 6), (115, 6), (116, 6), (117, 6),
    (118, 6), (119, 4), (111, 4), (101, 4), (89, 4), (78, 4), (69, 4), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At05 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 5, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 06 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At06 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (73, 7),
    (84, 7), (96, 7), (106, 7), (114, 7), (120, 6), (121, 6), (122, 6), (123, 6),
    (124, 4), (118, 4), (110, 4), (100, 4), (88, 4), (77, 4), (68, 4), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At06 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 6, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 07 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At07 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (65, 7), (74, 7), (85, 7),
    (97, 7), (107, 7), (115, 7), (121, 7), (125, 6), (126, 6), (127, 4), (123, 4),
    (117, 4), (109, 4), (99, 4), (87, 4), (76, 4), (67, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At07 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 7, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 08 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At08 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (66, 7), (75, 7), (86, 7), (98, 7),
    (108, 7), (116, 7), (122, 7), (126, 7), (128, 4), (126, 4), (122, 4), (116, 4),
    (108, 4), (98, 4), (86, 4), (75, 4), (66, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At08 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 8, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 09 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At09 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (67, 7), (76, 7), (87, 7), (99, 7), (109, 7),
    (117, 7), (123, 7), (127, 5), (126, 5), (125, 4), (121, 4), (115, 4), (107, 4),
    (97, 4), (85, 4), (74, 4), (65, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At09 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 9, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 10 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At10 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (68, 7), (77, 7), (88, 7), (100, 7), (110, 7),
    (118, 7), (124, 5), (123, 5), (122, 5), (121, 5), (120, 4), (114, 4), (106, 4),
    (96, 4), (84, 4), (73, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At10 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 10, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 11 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At11 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (69, 7), (78, 7), (89, 7), (101, 7), (111, 7), (119, 5),
    (118, 5), (117, 5), (116, 5), (115, 5), (114, 5), (113, 4), (105, 4), (95, 4),
    (83, 4), (72, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At11 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 11, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 12 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At12 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (0, 0), (70, 7), (79, 7), (90, 7), (102, 7), (112, 5), (111, 5), (110, 5),
    (109, 5), (108, 5), (107, 5), (106, 5), (105, 5), (104, 4), (94, 4), (82, 4), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At12 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 12, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 13 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At13 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (71, 7), (80, 7), (91, 7), (103, 5), (102, 5), (101, 5), (100, 5), (99, 5),
    (98, 5), (97, 5), (96, 5), (95, 5), (94, 5), (93, 4), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At13 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 13, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 14 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At14 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (81, 7), (92, 5), (91, 5), (90, 5), (89, 5), (88, 5), (87, 5), (86, 5),
    (85, 5), (84, 5), (83, 5), (82, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At14 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 14, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 15 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At15 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (81, 5), (80, 5), (79, 5), (78, 5), (77, 5), (76, 5), (75, 5), (74, 5),
    (73, 5), (72, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At15 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 15, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup 07 16 table for finite certificate replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookup07At16 : Fin 29 → (Fin 317 × Fin 8) :=
  ![(0, 0), (71, 5), (70, 5), (69, 5), (68, 5), (67, 5), (66, 5), (65, 5), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborTwentyNineUpgradeLookup07At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveNeighborTwentyNineUpgradeValid (7, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix
              (oneTwoFiveNeighborTwentyNineUpgradeRepresentativeCodes
                (oneTwoFiveNeighborTwentyNineUpgradeLookup07At16 k).1))
            (oneTwoFiveNeighborTwentyNineUpgradeMatrix (7, 16, k))
            (oneTwoFiveNeighborTwentyNineUpgradeAutomorphisms
              (oneTwoFiveNeighborTwentyNineUpgradeLookup07At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor twenty nine upgrade lookup block 07 table for finite certificate
replay.
-/
def oneTwoFiveNeighborTwentyNineUpgradeLookupBlock07 :
    Fin 17 → (Fin 29 → (Fin 317 × Fin 8)) :=
  ![oneTwoFiveNeighborTwentyNineUpgradeLookup07At00,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At01,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At02,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At03,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At04,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At05,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At06,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At07,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At08,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At09,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At10,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At11,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At12,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At13,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At14,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At15,
    oneTwoFiveNeighborTwentyNineUpgradeLookup07At16]

end Freely290
