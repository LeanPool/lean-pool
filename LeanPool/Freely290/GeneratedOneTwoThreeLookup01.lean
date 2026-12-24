/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At00 k).1))
            (oneTwoThreeUpgradeMatrix (1, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At01 k).1))
            (oneTwoThreeUpgradeMatrix (1, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At02 k).1))
            (oneTwoThreeUpgradeMatrix (1, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (403, 7), (402, 7),
    (401, 6), (402, 6), (403, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At03 k).1))
            (oneTwoThreeUpgradeMatrix (1, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (400, 7), (399, 7), (398, 7),
    (397, 7), (396, 6), (397, 6), (398, 6), (399, 6), (400, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At04 k).1))
            (oneTwoThreeUpgradeMatrix (1, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (395, 7), (394, 7), (393, 7), (392, 7),
    (391, 7), (390, 6), (391, 6), (392, 6), (393, 6), (394, 6), (395, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At05 k).1))
            (oneTwoThreeUpgradeMatrix (1, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (389, 7), (388, 7), (387, 7), (386, 7), (385, 7),
    (384, 7), (383, 6), (384, 6), (385, 6), (386, 6), (387, 6), (388, 6), (389, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At06 k).1))
            (oneTwoThreeUpgradeMatrix (1, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (382, 7), (381, 7), (380, 7), (379, 7), (378, 7),
    (377, 7), (376, 6), (377, 6), (378, 6), (379, 6), (380, 6), (381, 6), (382, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At07 k).1))
            (oneTwoThreeUpgradeMatrix (1, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (375, 5), (374, 5), (373, 5), (372, 5), (371, 5),
    (370, 5), (369, 4), (370, 4), (371, 4), (372, 4), (373, 4), (374, 4), (375, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At08 k).1))
            (oneTwoThreeUpgradeMatrix (1, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (382, 5), (381, 5), (380, 5), (379, 5), (378, 5),
    (377, 5), (376, 4), (377, 4), (378, 4), (379, 4), (380, 4), (381, 4), (382, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At09 k).1))
            (oneTwoThreeUpgradeMatrix (1, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (389, 5), (388, 5), (387, 5), (386, 5), (385, 5),
    (384, 5), (383, 4), (384, 4), (385, 4), (386, 4), (387, 4), (388, 4), (389, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At10 k).1))
            (oneTwoThreeUpgradeMatrix (1, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (395, 5), (394, 5), (393, 5), (392, 5),
    (391, 5), (390, 4), (391, 4), (392, 4), (393, 4), (394, 4), (395, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At11 k).1))
            (oneTwoThreeUpgradeMatrix (1, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (400, 5), (399, 5), (398, 5),
    (397, 5), (396, 4), (397, 4), (398, 4), (399, 4), (400, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup01At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At12 k).1))
            (oneTwoThreeUpgradeMatrix (1, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (403, 5), (402, 5),
    (401, 4), (402, 4), (403, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At13 k).1))
            (oneTwoThreeUpgradeMatrix (1, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At14 k).1))
            (oneTwoThreeUpgradeMatrix (1, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At15 k).1))
            (oneTwoThreeUpgradeMatrix (1, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 01 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup01At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup01At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (1, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup01At16 k).1))
            (oneTwoThreeUpgradeMatrix (1, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup01At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock01 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup01At00, oneTwoThreeUpgradeLookup01At01,
    oneTwoThreeUpgradeLookup01At02, oneTwoThreeUpgradeLookup01At03,
    oneTwoThreeUpgradeLookup01At04, oneTwoThreeUpgradeLookup01At05,
    oneTwoThreeUpgradeLookup01At06, oneTwoThreeUpgradeLookup01At07,
    oneTwoThreeUpgradeLookup01At08, oneTwoThreeUpgradeLookup01At09,
    oneTwoThreeUpgradeLookup01At10, oneTwoThreeUpgradeLookup01At11,
    oneTwoThreeUpgradeLookup01At12, oneTwoThreeUpgradeLookup01At13,
    oneTwoThreeUpgradeLookup01At14, oneTwoThreeUpgradeLookup01At15,
    oneTwoThreeUpgradeLookup01At16]

end Freely290
