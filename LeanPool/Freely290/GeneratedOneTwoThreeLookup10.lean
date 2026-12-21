/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 10

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 10 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup10At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At00 k).1))
            (oneTwoThreeUpgradeMatrix (10, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup10At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At01 k).1))
            (oneTwoThreeUpgradeMatrix (10, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (368, 3), (367, 3), (366, 3),
    (365, 3), (364, 2), (365, 2), (366, 2), (367, 2), (368, 2), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At02 k).1))
            (oneTwoThreeUpgradeMatrix (10, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (363, 3), (362, 3), (361, 3), (360, 3),
    (359, 3), (358, 2), (359, 2), (360, 2), (361, 2), (362, 2), (363, 2), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At03 k).1))
            (oneTwoThreeUpgradeMatrix (10, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (357, 3), (356, 3), (355, 3), (354, 3), (353, 3),
    (352, 3), (351, 2), (352, 2), (353, 2), (354, 2), (355, 2), (356, 2), (357, 2),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At04 k).1))
            (oneTwoThreeUpgradeMatrix (10, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (350, 3), (349, 3), (348, 3), (347, 3), (346, 3), (345, 3),
    (344, 3), (343, 2), (344, 2), (345, 2), (346, 2), (347, 2), (348, 2), (349, 2),
    (350, 2), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At05 k).1))
            (oneTwoThreeUpgradeMatrix (10, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (342, 3), (341, 3), (340, 3), (339, 3), (338, 3), (337, 3), (336, 3),
    (335, 3), (334, 2), (335, 2), (336, 2), (337, 2), (338, 2), (339, 2), (340, 2),
    (341, 2), (342, 2), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At06 k).1))
            (oneTwoThreeUpgradeMatrix (10, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (333, 3), (332, 3), (331, 3), (330, 3), (329, 3), (328, 3), (327, 3),
    (326, 3), (325, 2), (326, 2), (327, 2), (328, 2), (329, 2), (330, 2), (331, 2),
    (332, 2), (333, 2), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At07 k).1))
            (oneTwoThreeUpgradeMatrix (10, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (324, 1), (323, 1), (322, 1), (321, 1), (320, 1), (319, 1), (318, 1),
    (317, 1), (316, 0), (317, 0), (318, 0), (319, 0), (320, 0), (321, 0), (322, 0),
    (323, 0), (324, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At08 k).1))
            (oneTwoThreeUpgradeMatrix (10, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (333, 1), (332, 1), (331, 1), (330, 1), (329, 1), (328, 1), (327, 1),
    (326, 1), (325, 0), (326, 0), (327, 0), (328, 0), (329, 0), (330, 0), (331, 0),
    (332, 0), (333, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At09 k).1))
            (oneTwoThreeUpgradeMatrix (10, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (342, 1), (341, 1), (340, 1), (339, 1), (338, 1), (337, 1), (336, 1),
    (335, 1), (334, 0), (335, 0), (336, 0), (337, 0), (338, 0), (339, 0), (340, 0),
    (341, 0), (342, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At10 k).1))
            (oneTwoThreeUpgradeMatrix (10, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (350, 1), (349, 1), (348, 1), (347, 1), (346, 1), (345, 1),
    (344, 1), (343, 0), (344, 0), (345, 0), (346, 0), (347, 0), (348, 0), (349, 0),
    (350, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At11 k).1))
            (oneTwoThreeUpgradeMatrix (10, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (357, 1), (356, 1), (355, 1), (354, 1), (353, 1),
    (352, 1), (351, 0), (352, 0), (353, 0), (354, 0), (355, 0), (356, 0), (357, 0),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At12 k).1))
            (oneTwoThreeUpgradeMatrix (10, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (363, 1), (362, 1), (361, 1), (360, 1),
    (359, 1), (358, 0), (359, 0), (360, 0), (361, 0), (362, 0), (363, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At13 k).1))
            (oneTwoThreeUpgradeMatrix (10, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (368, 1), (367, 1), (366, 1),
    (365, 1), (364, 0), (365, 0), (366, 0), (367, 0), (368, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup10At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At14 k).1))
            (oneTwoThreeUpgradeMatrix (10, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup10At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At15 k).1))
            (oneTwoThreeUpgradeMatrix (10, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 10 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup10At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup10At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (10, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup10At16 k).1))
            (oneTwoThreeUpgradeMatrix (10, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup10At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock10 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup10At00, oneTwoThreeUpgradeLookup10At01,
    oneTwoThreeUpgradeLookup10At02, oneTwoThreeUpgradeLookup10At03,
    oneTwoThreeUpgradeLookup10At04, oneTwoThreeUpgradeLookup10At05,
    oneTwoThreeUpgradeLookup10At06, oneTwoThreeUpgradeLookup10At07,
    oneTwoThreeUpgradeLookup10At08, oneTwoThreeUpgradeLookup10At09,
    oneTwoThreeUpgradeLookup10At10, oneTwoThreeUpgradeLookup10At11,
    oneTwoThreeUpgradeLookup10At12, oneTwoThreeUpgradeLookup10At13,
    oneTwoThreeUpgradeLookup10At14, oneTwoThreeUpgradeLookup10At15,
    oneTwoThreeUpgradeLookup10At16]

end Freely290
