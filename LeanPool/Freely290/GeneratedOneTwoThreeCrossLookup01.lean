/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (10, 0), (11, 0), (12, 0), (11, 3), (10, 3), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (13, 0), (14, 0), (15, 0), (16, 0), (16, 3), (15, 3), (14, 3),
    (13, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (17, 0), (18, 0), (19, 0), (20, 0), (21, 0), (20, 3), (19, 3),
    (18, 3), (17, 3), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (26, 3), (25, 3),
    (24, 3), (23, 3), (22, 3), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (31, 2),
    (30, 2), (29, 2), (28, 2), (27, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (26, 2), (25, 2),
    (24, 2), (23, 2), (22, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (20, 2),
    (19, 2), (18, 2), (17, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 1), (14, 1), (15, 1), (16, 1), (16, 2),
    (15, 2), (14, 2), (13, 2), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 1), (11, 1), (12, 1),
    (11, 2), (10, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup01At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup01At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup01At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (1, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

end Freely290
