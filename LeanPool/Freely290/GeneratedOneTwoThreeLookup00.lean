/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 00 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At00 k).1))
            (oneTwoThreeUpgradeMatrix (0, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At01 k).1))
            (oneTwoThreeUpgradeMatrix (0, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At02 k).1))
            (oneTwoThreeUpgradeMatrix (0, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At03 k).1))
            (oneTwoThreeUpgradeMatrix (0, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At04 k).1))
            (oneTwoThreeUpgradeMatrix (0, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At05 k).1))
            (oneTwoThreeUpgradeMatrix (0, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (414, 7), (413, 7),
    (412, 6), (413, 6), (414, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At06 k).1))
            (oneTwoThreeUpgradeMatrix (0, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (411, 7), (410, 7), (409, 7),
    (408, 6), (409, 6), (410, 6), (411, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup00At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At07 k).1))
            (oneTwoThreeUpgradeMatrix (0, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (407, 5), (406, 5), (405, 5),
    (404, 4), (405, 4), (406, 4), (407, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup00At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At08 k).1))
            (oneTwoThreeUpgradeMatrix (0, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (411, 5), (410, 5), (409, 5),
    (408, 4), (409, 4), (410, 4), (411, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup00At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At09 k).1))
            (oneTwoThreeUpgradeMatrix (0, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (414, 5), (413, 5),
    (412, 4), (413, 4), (414, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At10 k).1))
            (oneTwoThreeUpgradeMatrix (0, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At11 k).1))
            (oneTwoThreeUpgradeMatrix (0, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At12 k).1))
            (oneTwoThreeUpgradeMatrix (0, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At13 k).1))
            (oneTwoThreeUpgradeMatrix (0, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At14 k).1))
            (oneTwoThreeUpgradeMatrix (0, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At15 k).1))
            (oneTwoThreeUpgradeMatrix (0, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 00 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup00At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup00At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (0, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup00At16 k).1))
            (oneTwoThreeUpgradeMatrix (0, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup00At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock00 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup00At00, oneTwoThreeUpgradeLookup00At01,
    oneTwoThreeUpgradeLookup00At02, oneTwoThreeUpgradeLookup00At03,
    oneTwoThreeUpgradeLookup00At04, oneTwoThreeUpgradeLookup00At05,
    oneTwoThreeUpgradeLookup00At06, oneTwoThreeUpgradeLookup00At07,
    oneTwoThreeUpgradeLookup00At08, oneTwoThreeUpgradeLookup00At09,
    oneTwoThreeUpgradeLookup00At10, oneTwoThreeUpgradeLookup00At11,
    oneTwoThreeUpgradeLookup00At12, oneTwoThreeUpgradeLookup00At13,
    oneTwoThreeUpgradeLookup00At14, oneTwoThreeUpgradeLookup00At15,
    oneTwoThreeUpgradeLookup00At16]

end Freely290
