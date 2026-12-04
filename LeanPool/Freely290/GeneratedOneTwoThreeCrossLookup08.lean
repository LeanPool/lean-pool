/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 08 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (1, 4), (2, 4), (1, 7), (0, 7), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (4, 4), (5, 4), (5, 7), (4, 7), (3, 7),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (6, 4), (7, 4), (8, 4), (9, 4), (8, 6), (7, 6),
    (6, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 5), (4, 5), (5, 5), (5, 6), (4, 6),
    (3, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 5), (1, 5), (2, 5), (1, 6),
    (0, 6), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 08 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup08At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup08At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (8, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup08At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (8, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup08At12 k).2) =
          true :=
  by decide +kernel

end Freely290
