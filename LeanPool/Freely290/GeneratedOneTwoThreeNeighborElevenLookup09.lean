/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborElevenEscalationRepresentatives

/-! # Generated one two three neighbor eleven lookup 09

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor eleven upgrade lookup 09 00 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At00 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At00_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At00 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 0, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 01 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At01 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (93, 1), (94, 1), (95, 1), (96, 1),
    (96, 4), (95, 4), (94, 4), (93, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At01_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At01 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 1, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 02 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At02 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (97, 1), (98, 1), (99, 1), (100, 1), (101, 1),
    (102, 1), (102, 4), (101, 4), (100, 4), (99, 4), (98, 4), (97, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At02_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At02 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 2, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 03 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At03 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (103, 1), (104, 1), (105, 1), (106, 1), (107, 1), (108, 1),
    (109, 1), (109, 4), (108, 4), (107, 4), (106, 4), (105, 4), (104, 4), (103, 4),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At03_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At03 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 3, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 04 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At04 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (110, 1), (111, 1), (112, 1), (113, 1), (114, 1), (115, 1), (116, 1),
    (117, 1), (117, 4), (116, 4), (115, 4), (114, 4), (113, 4), (112, 4), (111, 4),
    (110, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At04_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At04 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 4, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 05 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At05 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (118, 1), (119, 1), (120, 1), (121, 1), (122, 1), (123, 1), (124, 1),
    (125, 1), (126, 1), (126, 4), (125, 4), (124, 4), (123, 4), (122, 4), (121, 4),
    (120, 4), (119, 4), (118, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At05_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At05 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 5, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 06 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At06 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (127, 1), (128, 1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1),
    (134, 1), (135, 1), (135, 4), (134, 4), (133, 4), (132, 4), (131, 4), (130, 4),
    (129, 4), (128, 4), (127, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At06_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At06 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 6, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 07 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At07 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (136, 1), (137, 1), (138, 1), (139, 1), (140, 1), (141, 1), (142, 1),
    (143, 1), (144, 1), (144, 4), (143, 4), (142, 4), (141, 4), (140, 4), (139, 4),
    (138, 4), (137, 4), (136, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At07_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At07 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 7, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 08 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At08 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (145, 1), (146, 1), (147, 1), (148, 1), (149, 1), (150, 1), (151, 1),
    (152, 1), (153, 1), (153, 4), (152, 4), (151, 4), (150, 4), (149, 4), (148, 4),
    (147, 4), (146, 4), (145, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At08_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At08 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 8, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 09 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At09 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (136, 3), (137, 3), (138, 3), (139, 3), (140, 3), (141, 3), (142, 3),
    (143, 3), (144, 3), (144, 6), (143, 6), (142, 6), (141, 6), (140, 6), (139, 6),
    (138, 6), (137, 6), (136, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At09_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At09 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 9, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 10 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At10 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (127, 3), (128, 3), (129, 3), (130, 3), (131, 3), (132, 3), (133, 3),
    (134, 3), (135, 3), (135, 6), (134, 6), (133, 6), (132, 6), (131, 6), (130, 6),
    (129, 6), (128, 6), (127, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At10_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At10 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 10, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 11 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At11 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (118, 3), (119, 3), (120, 3), (121, 3), (122, 3), (123, 3), (124, 3),
    (125, 3), (126, 3), (126, 6), (125, 6), (124, 6), (123, 6), (122, 6), (121, 6),
    (120, 6), (119, 6), (118, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At11_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At11 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 11, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 12 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At12 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (110, 3), (111, 3), (112, 3), (113, 3), (114, 3), (115, 3), (116, 3),
    (117, 3), (117, 6), (116, 6), (115, 6), (114, 6), (113, 6), (112, 6), (111, 6),
    (110, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At12_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At12 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 12, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 13 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At13 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (103, 3), (104, 3), (105, 3), (106, 3), (107, 3), (108, 3),
    (109, 3), (109, 6), (108, 6), (107, 6), (106, 6), (105, 6), (104, 6), (103, 6),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At13_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At13 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 13, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 14 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At14 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (97, 3), (98, 3), (99, 3), (100, 3), (101, 3),
    (102, 3), (102, 6), (101, 6), (100, 6), (99, 6), (98, 6), (97, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At14_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At14 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 14, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 15 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At15 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (93, 3), (94, 3), (95, 3), (96, 3),
    (96, 6), (95, 6), (94, 6), (93, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At15_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At15 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 15, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 09 16 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup09At16 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup09At16_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (9, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup09At16 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (9, 16, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup09At16 k).2) =
          true :=
  by decide +kernel

end Freely290
