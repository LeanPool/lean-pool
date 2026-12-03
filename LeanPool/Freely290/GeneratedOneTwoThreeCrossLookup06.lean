/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossEscalationRepresentatives

/-! # Generated one two three cross lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three cross upgrade lookup 06 00 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At00 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At00_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At00 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 0, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 01 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At01 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (33, 4), (34, 4), (35, 4), (35, 7), (34, 7), (33, 7), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At01_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At01 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 1, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 02 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At02 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (36, 4), (37, 4), (38, 4), (39, 4), (40, 4), (39, 7), (38, 7), (37, 7),
    (36, 7), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At02_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At02 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 2, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 03 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At03 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (41, 4), (42, 4), (43, 4), (44, 4), (45, 4), (45, 7), (44, 7), (43, 7),
    (42, 7), (41, 7), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At03_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At03 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 3, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 04 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At04 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (46, 4), (47, 4), (48, 4), (49, 4), (50, 4), (51, 4), (50, 7), (49, 7),
    (48, 7), (47, 7), (46, 7), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At04_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At04 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 4, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 05 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At05 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (52, 4), (53, 4), (54, 4), (55, 4), (56, 4), (57, 4), (57, 7), (56, 7),
    (55, 7), (54, 7), (53, 7), (52, 7), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At05_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At05 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 5, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 06 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At06 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (58, 4), (59, 4), (60, 4), (61, 4), (62, 4), (63, 4), (64, 4), (63, 6),
    (62, 6), (61, 6), (60, 6), (59, 6), (58, 6), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At06_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At06 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 6, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 07 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At07 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (52, 5), (53, 5), (54, 5), (55, 5), (56, 5), (57, 5), (57, 6),
    (56, 6), (55, 6), (54, 6), (53, 6), (52, 6), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At07_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At07 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 7, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 08 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At08 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (46, 5), (47, 5), (48, 5), (49, 5), (50, 5), (51, 5), (50, 6),
    (49, 6), (48, 6), (47, 6), (46, 6), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At08_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At08 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 8, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 09 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At09 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (41, 5), (42, 5), (43, 5), (44, 5), (45, 5), (45, 6),
    (44, 6), (43, 6), (42, 6), (41, 6), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At09_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At09 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 9, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 10 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At10 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 5), (37, 5), (38, 5), (39, 5), (40, 5),
    (39, 6), (38, 6), (37, 6), (36, 6), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At10_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At10 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 10, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 11 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At11 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (33, 5), (34, 5), (35, 5),
    (35, 6), (34, 6), (33, 6), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At11_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At11 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 11, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three cross upgrade lookup 06 12 table for finite certificate replay. -/
def oneTwoThreeCrossUpgradeLookup06At12 : Fin 15 → (Fin 145 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeCrossUpgradeLookup06At12_checked :
    ∀ k : Fin 15,
      OneTwoThreeCrossUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeCrossUpgradeMatrix
              (oneTwoThreeCrossUpgradeRepresentativeCodes
                (oneTwoThreeCrossUpgradeLookup06At12 k).1))
            (oneTwoThreeCrossUpgradeMatrix (6, 12, k))
            (oneTwoThreeCrossUpgradeAutomorphisms
              (oneTwoThreeCrossUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

end Freely290
