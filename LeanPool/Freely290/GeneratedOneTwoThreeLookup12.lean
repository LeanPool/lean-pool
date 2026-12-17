/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 12

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 12 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At00 k).1))
            (oneTwoThreeUpgradeMatrix (12, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At01 k).1))
            (oneTwoThreeUpgradeMatrix (12, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At02 k).1))
            (oneTwoThreeUpgradeMatrix (12, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At03 k).1))
            (oneTwoThreeUpgradeMatrix (12, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At04 k).1))
            (oneTwoThreeUpgradeMatrix (12, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At05 k).1))
            (oneTwoThreeUpgradeMatrix (12, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (414, 3), (413, 3),
    (412, 2), (413, 2), (414, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At06 k).1))
            (oneTwoThreeUpgradeMatrix (12, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (411, 3), (410, 3), (409, 3),
    (408, 2), (409, 2), (410, 2), (411, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup12At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At07 k).1))
            (oneTwoThreeUpgradeMatrix (12, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (407, 1), (406, 1), (405, 1),
    (404, 0), (405, 0), (406, 0), (407, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup12At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At08 k).1))
            (oneTwoThreeUpgradeMatrix (12, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (411, 1), (410, 1), (409, 1),
    (408, 0), (409, 0), (410, 0), (411, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup12At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At09 k).1))
            (oneTwoThreeUpgradeMatrix (12, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (414, 1), (413, 1),
    (412, 0), (413, 0), (414, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At10 k).1))
            (oneTwoThreeUpgradeMatrix (12, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At11 k).1))
            (oneTwoThreeUpgradeMatrix (12, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At12 k).1))
            (oneTwoThreeUpgradeMatrix (12, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At13 k).1))
            (oneTwoThreeUpgradeMatrix (12, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At14 k).1))
            (oneTwoThreeUpgradeMatrix (12, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At15 k).1))
            (oneTwoThreeUpgradeMatrix (12, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 12 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup12At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup12At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (12, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup12At16 k).1))
            (oneTwoThreeUpgradeMatrix (12, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup12At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock12 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup12At00, oneTwoThreeUpgradeLookup12At01,
    oneTwoThreeUpgradeLookup12At02, oneTwoThreeUpgradeLookup12At03,
    oneTwoThreeUpgradeLookup12At04, oneTwoThreeUpgradeLookup12At05,
    oneTwoThreeUpgradeLookup12At06, oneTwoThreeUpgradeLookup12At07,
    oneTwoThreeUpgradeLookup12At08, oneTwoThreeUpgradeLookup12At09,
    oneTwoThreeUpgradeLookup12At10, oneTwoThreeUpgradeLookup12At11,
    oneTwoThreeUpgradeLookup12At12, oneTwoThreeUpgradeLookup12At13,
    oneTwoThreeUpgradeLookup12At14, oneTwoThreeUpgradeLookup12At15,
    oneTwoThreeUpgradeLookup12At16]

end Freely290
