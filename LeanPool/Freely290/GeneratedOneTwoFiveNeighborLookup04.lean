/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 04 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (109, 1), (110, 1), (111, 1), (112, 1), (113, 1), (114, 1),
    (115, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (109, 3), (116, 1), (117, 1), (118, 1), (119, 1), (120, 1), (121, 1),
    (122, 1), (123, 1), (124, 1)]

theorem oneTwoFiveNeighborUpgradeLookup04At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (110, 3), (117, 3), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 1),
    (131, 1), (132, 1), (133, 1)]

theorem oneTwoFiveNeighborUpgradeLookup04At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (111, 3),
    (118, 3), (126, 3), (134, 1), (135, 1), (136, 1), (137, 1), (138, 1), (139, 1),
    (140, 1), (141, 1), (142, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (112, 3), (119, 3),
    (127, 3), (135, 3), (143, 1), (144, 1), (145, 1), (146, 1), (147, 1), (148, 1),
    (149, 0), (141, 0), (133, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (113, 3), (120, 3), (128, 3),
    (136, 3), (144, 3), (150, 1), (151, 1), (152, 1), (153, 1), (154, 0), (148, 0),
    (140, 0), (132, 0), (124, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (114, 3), (121, 3), (129, 3),
    (137, 3), (145, 3), (151, 3), (155, 1), (156, 1), (157, 0), (153, 0), (147, 0),
    (139, 0), (131, 0), (123, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (115, 3), (122, 3), (130, 3), (138, 3),
    (146, 3), (152, 3), (156, 3), (158, 0), (156, 0), (152, 0), (146, 0), (138, 0),
    (130, 0), (122, 0), (115, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (123, 3), (131, 3), (139, 3), (147, 3),
    (153, 3), (157, 2), (156, 2), (155, 0), (151, 0), (145, 0), (137, 0), (129, 0),
    (121, 0), (114, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (124, 3), (132, 3), (140, 3), (148, 3), (154, 2),
    (153, 2), (152, 2), (151, 2), (150, 0), (144, 0), (136, 0), (128, 0), (120, 0),
    (113, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (133, 3), (141, 3), (149, 2), (148, 2), (147, 2),
    (146, 2), (145, 2), (144, 2), (143, 0), (135, 0), (127, 0), (119, 0), (112, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (142, 2), (141, 2), (140, 2), (139, 2), (138, 2),
    (137, 2), (136, 2), (135, 2), (134, 0), (126, 0), (118, 0), (111, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (133, 2), (132, 2), (131, 2), (130, 2), (129, 2),
    (128, 2), (127, 2), (126, 2), (125, 0), (117, 0), (110, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (124, 2), (123, 2), (122, 2), (121, 2), (120, 2),
    (119, 2), (118, 2), (117, 2), (116, 0), (109, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (115, 2), (114, 2), (113, 2), (112, 2),
    (111, 2), (110, 2), (109, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 04 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup04At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup04At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (4, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup04At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (4, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup04At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock04 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup04At00, oneTwoFiveNeighborUpgradeLookup04At01,
    oneTwoFiveNeighborUpgradeLookup04At02, oneTwoFiveNeighborUpgradeLookup04At03,
    oneTwoFiveNeighborUpgradeLookup04At04, oneTwoFiveNeighborUpgradeLookup04At05,
    oneTwoFiveNeighborUpgradeLookup04At06, oneTwoFiveNeighborUpgradeLookup04At07,
    oneTwoFiveNeighborUpgradeLookup04At08, oneTwoFiveNeighborUpgradeLookup04At09,
    oneTwoFiveNeighborUpgradeLookup04At10, oneTwoFiveNeighborUpgradeLookup04At11,
    oneTwoFiveNeighborUpgradeLookup04At12, oneTwoFiveNeighborUpgradeLookup04At13,
    oneTwoFiveNeighborUpgradeLookup04At14, oneTwoFiveNeighborUpgradeLookup04At15,
    oneTwoFiveNeighborUpgradeLookup04At16]

end Freely290
