/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 02 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 0), (34, 0), (35, 0), (35, 3), (34, 3), (33, 3), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (36, 0), (37, 0), (38, 0), (39, 0), (40, 0), (39, 3), (38, 3), (37, 3),
    (36, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (41, 0), (42, 0), (43, 0), (44, 0), (45, 0), (45, 3), (44, 3), (43, 3),
    (42, 3), (41, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (46, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0), (50, 3), (49, 3),
    (48, 3), (47, 3), (46, 3), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (52, 0), (53, 0), (54, 0), (55, 0), (56, 0), (57, 0), (57, 3), (56, 3),
    (55, 3), (54, 3), (53, 3), (52, 3), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (58, 0), (59, 0), (60, 0), (61, 0), (62, 0), (63, 0), (64, 0), (63, 2),
    (62, 2), (61, 2), (60, 2), (59, 2), (58, 2), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (52, 1), (53, 1), (54, 1), (55, 1), (56, 1), (57, 1), (57, 2),
    (56, 2), (55, 2), (54, 2), (53, 2), (52, 2), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (46, 1), (47, 1), (48, 1), (49, 1), (50, 1), (51, 1), (50, 2),
    (49, 2), (48, 2), (47, 2), (46, 2), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (45, 2),
    (44, 2), (43, 2), (42, 2), (41, 2), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1),
    (39, 2), (38, 2), (37, 2), (36, 2), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (33, 1), (34, 1), (35, 1),
    (35, 2), (34, 2), (33, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 02 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup02At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup02At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup02At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (2, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

end Freely290
