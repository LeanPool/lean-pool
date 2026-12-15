/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveNeighborEscalationRepresentatives

/-! # Generated one two five neighbor lookup 05

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five neighbor upgrade lookup 05 00 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At00 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (56, 1), (57, 1), (58, 1), (59, 1), (60, 1), (61, 1), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At00_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At00 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 0, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 01 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At01 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (62, 1), (63, 1), (64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1),
    (70, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At01_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At01 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 1, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 02 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At02 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (56, 3),
    (63, 3), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1),
    (79, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At02_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At02 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 2, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 03 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At03 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (57, 3), (64, 3),
    (72, 3), (80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1),
    (88, 1), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At03_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At03 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 3, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 04 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At04 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (58, 3), (65, 3), (73, 3),
    (81, 3), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (96, 0),
    (88, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At04_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At04 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 4, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At05 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (59, 3), (66, 3), (74, 3), (82, 3),
    (90, 3), (97, 1), (98, 1), (99, 1), (100, 1), (101, 1), (102, 0), (95, 0), (87, 0),
    (79, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At05_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At05 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 5, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 06 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At06 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 3), (67, 3), (75, 3), (83, 3), (91, 3),
    (98, 3), (103, 1), (104, 1), (105, 1), (106, 0), (101, 0), (94, 0), (86, 0), (78, 0),
    (70, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At06_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At06 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 6, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 07 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At07 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (61, 3), (68, 3), (76, 3), (84, 3), (92, 3), (99, 3),
    (104, 3), (107, 1), (108, 0), (105, 0), (100, 0), (93, 0), (85, 0), (77, 0), (69, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At07_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At07 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 7, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 08 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At08 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (69, 3), (77, 3), (85, 3), (93, 3), (100, 3),
    (105, 3), (108, 2), (107, 0), (104, 0), (99, 0), (92, 0), (84, 0), (76, 0), (68, 0),
    (61, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At08_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At08 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 8, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 09 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At09 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (70, 3), (78, 3), (86, 3), (94, 3), (101, 3), (106, 2),
    (105, 2), (104, 2), (103, 0), (98, 0), (91, 0), (83, 0), (75, 0), (67, 0), (60, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At09_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At09 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 9, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 10 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At10 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (79, 3), (87, 3), (95, 3), (102, 2), (101, 2), (100, 2),
    (99, 2), (98, 2), (97, 0), (90, 0), (82, 0), (74, 0), (66, 0), (59, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At10_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At10 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 10, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 11 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At11 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (88, 3), (96, 2), (95, 2), (94, 2), (93, 2), (92, 2), (91, 2),
    (90, 2), (89, 0), (81, 0), (73, 0), (65, 0), (58, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At11_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At11 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 11, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 12 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At12 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (88, 2), (87, 2), (86, 2), (85, 2), (84, 2), (83, 2), (82, 2),
    (81, 2), (80, 0), (72, 0), (64, 0), (57, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At12_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At12 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 12, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 13 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At13 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (79, 2), (78, 2), (77, 2), (76, 2), (75, 2), (74, 2), (73, 2),
    (72, 2), (71, 0), (63, 0), (56, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At13_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At13 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 13, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 14 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At14 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (70, 2), (69, 2), (68, 2), (67, 2), (66, 2), (65, 2), (64, 2),
    (63, 2), (62, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At14_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At14 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 14, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 15 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At15 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (61, 2), (60, 2), (59, 2), (58, 2), (57, 2), (56, 2),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At15_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At15 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 15, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup 05 16 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookup05At16 : Fin 21 → (Fin 264 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveNeighborUpgradeLookup05At16_checked :
    ∀ k : Fin 21,
      OneTwoFiveNeighborUpgradeValid (5, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveNeighborUpgradeMatrix
              (oneTwoFiveNeighborUpgradeRepresentativeCodes
                (oneTwoFiveNeighborUpgradeLookup05At16 k).1))
            (oneTwoFiveNeighborUpgradeMatrix (5, 16, k))
            (oneTwoFiveNeighborUpgradeAutomorphisms
              (oneTwoFiveNeighborUpgradeLookup05At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five neighbor upgrade lookup block 05 table for finite certificate replay. -/
def oneTwoFiveNeighborUpgradeLookupBlock05 : Fin 17 → (Fin 21 → (Fin 264 × Fin 8)) :=
  ![oneTwoFiveNeighborUpgradeLookup05At00, oneTwoFiveNeighborUpgradeLookup05At01,
    oneTwoFiveNeighborUpgradeLookup05At02, oneTwoFiveNeighborUpgradeLookup05At03,
    oneTwoFiveNeighborUpgradeLookup05At04, oneTwoFiveNeighborUpgradeLookup05At05,
    oneTwoFiveNeighborUpgradeLookup05At06, oneTwoFiveNeighborUpgradeLookup05At07,
    oneTwoFiveNeighborUpgradeLookup05At08, oneTwoFiveNeighborUpgradeLookup05At09,
    oneTwoFiveNeighborUpgradeLookup05At10, oneTwoFiveNeighborUpgradeLookup05At11,
    oneTwoFiveNeighborUpgradeLookup05At12, oneTwoFiveNeighborUpgradeLookup05At13,
    oneTwoFiveNeighborUpgradeLookup05At14, oneTwoFiveNeighborUpgradeLookup05At15,
    oneTwoFiveNeighborUpgradeLookup05At16]

end Freely290
