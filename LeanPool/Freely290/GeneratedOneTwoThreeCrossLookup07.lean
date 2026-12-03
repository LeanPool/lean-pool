/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 07

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 07 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (10, 4), (11, 4), (12, 4), (11, 7), (10, 7), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (13, 4), (14, 4), (15, 4), (16, 4), (16, 7), (15, 7), (14, 7),
    (13, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (17, 4), (18, 4), (19, 4), (20, 4), (21, 4), (20, 7), (19, 7),
    (18, 7), (17, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (22, 4), (23, 4), (24, 4), (25, 4), (26, 4), (26, 7), (25, 7),
    (24, 7), (23, 7), (22, 7), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (27, 4), (28, 4), (29, 4), (30, 4), (31, 4), (32, 4), (31, 6),
    (30, 6), (29, 6), (28, 6), (27, 6), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (22, 5), (23, 5), (24, 5), (25, 5), (26, 5), (26, 6), (25, 6),
    (24, 6), (23, 6), (22, 6), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (17, 5), (18, 5), (19, 5), (20, 5), (21, 5), (20, 6),
    (19, 6), (18, 6), (17, 6), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 5), (14, 5), (15, 5), (16, 5), (16, 6),
    (15, 6), (14, 6), (13, 6), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 5), (11, 5), (12, 5),
    (11, 6), (10, 6), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 07 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup07At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup07At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (7, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup07At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (7, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup07At12 k).2) =
          true :=
  by decide +kernel

end Freely290
