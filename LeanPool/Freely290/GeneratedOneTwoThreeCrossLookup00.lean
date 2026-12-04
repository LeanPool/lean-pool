/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (2, 0), (1, 3), (0, 3), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 0), (4, 0), (5, 0), (5, 3), (4, 3), (3, 3),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (7, 0), (8, 0), (9, 0), (8, 2), (7, 2),
    (6, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2),
    (3, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 1), (2, 1), (1, 2),
    (0, 2), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup00At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup00At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup00At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (0, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

end Freely290
