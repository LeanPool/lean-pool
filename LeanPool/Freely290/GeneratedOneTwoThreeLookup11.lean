/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 11

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 11 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At00 k).1))
            (oneTwoThreeUpgradeMatrix (11, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At01 k).1))
            (oneTwoThreeUpgradeMatrix (11, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At02 k).1))
            (oneTwoThreeUpgradeMatrix (11, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (403, 3), (402, 3),
    (401, 2), (402, 2), (403, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At03 k).1))
            (oneTwoThreeUpgradeMatrix (11, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (400, 3), (399, 3), (398, 3),
    (397, 3), (396, 2), (397, 2), (398, 2), (399, 2), (400, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At04 k).1))
            (oneTwoThreeUpgradeMatrix (11, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (395, 3), (394, 3), (393, 3), (392, 3),
    (391, 3), (390, 2), (391, 2), (392, 2), (393, 2), (394, 2), (395, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At05 k).1))
            (oneTwoThreeUpgradeMatrix (11, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (389, 3), (388, 3), (387, 3), (386, 3), (385, 3),
    (384, 3), (383, 2), (384, 2), (385, 2), (386, 2), (387, 2), (388, 2), (389, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At06 k).1))
            (oneTwoThreeUpgradeMatrix (11, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (382, 3), (381, 3), (380, 3), (379, 3), (378, 3),
    (377, 3), (376, 2), (377, 2), (378, 2), (379, 2), (380, 2), (381, 2), (382, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At07 k).1))
            (oneTwoThreeUpgradeMatrix (11, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (375, 1), (374, 1), (373, 1), (372, 1), (371, 1),
    (370, 1), (369, 0), (370, 0), (371, 0), (372, 0), (373, 0), (374, 0), (375, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At08 k).1))
            (oneTwoThreeUpgradeMatrix (11, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (382, 1), (381, 1), (380, 1), (379, 1), (378, 1),
    (377, 1), (376, 0), (377, 0), (378, 0), (379, 0), (380, 0), (381, 0), (382, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At09 k).1))
            (oneTwoThreeUpgradeMatrix (11, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (389, 1), (388, 1), (387, 1), (386, 1), (385, 1),
    (384, 1), (383, 0), (384, 0), (385, 0), (386, 0), (387, 0), (388, 0), (389, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At10 k).1))
            (oneTwoThreeUpgradeMatrix (11, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (395, 1), (394, 1), (393, 1), (392, 1),
    (391, 1), (390, 0), (391, 0), (392, 0), (393, 0), (394, 0), (395, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At11 k).1))
            (oneTwoThreeUpgradeMatrix (11, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (400, 1), (399, 1), (398, 1),
    (397, 1), (396, 0), (397, 0), (398, 0), (399, 0), (400, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup11At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At12 k).1))
            (oneTwoThreeUpgradeMatrix (11, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (403, 1), (402, 1),
    (401, 0), (402, 0), (403, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At13 k).1))
            (oneTwoThreeUpgradeMatrix (11, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At14 k).1))
            (oneTwoThreeUpgradeMatrix (11, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At15 k).1))
            (oneTwoThreeUpgradeMatrix (11, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 11 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup11At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup11At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (11, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup11At16 k).1))
            (oneTwoThreeUpgradeMatrix (11, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup11At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock11 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup11At00, oneTwoThreeUpgradeLookup11At01,
    oneTwoThreeUpgradeLookup11At02, oneTwoThreeUpgradeLookup11At03,
    oneTwoThreeUpgradeLookup11At04, oneTwoThreeUpgradeLookup11At05,
    oneTwoThreeUpgradeLookup11At06, oneTwoThreeUpgradeLookup11At07,
    oneTwoThreeUpgradeLookup11At08, oneTwoThreeUpgradeLookup11At09,
    oneTwoThreeUpgradeLookup11At10, oneTwoThreeUpgradeLookup11At11,
    oneTwoThreeUpgradeLookup11At12, oneTwoThreeUpgradeLookup11At13,
    oneTwoThreeUpgradeLookup11At14, oneTwoThreeUpgradeLookup11At15,
    oneTwoThreeUpgradeLookup11At16]

end Freely290
