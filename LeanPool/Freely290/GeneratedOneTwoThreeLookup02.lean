/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives
import LeanPool.Freely290.OneTwoThreeBasisReplay

/-! # Generated one two three lookup 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped OneTwoThreeBasisReplay

/-- The one two three upgrade lookup 02 00 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At00 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup02At00_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At00 k).1))
            (oneTwoThreeUpgradeMatrix (2, 0, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 01 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At01 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup02At01_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At01 k).1))
            (oneTwoThreeUpgradeMatrix (2, 1, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At02 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (368, 7), (367, 7), (366, 7),
    (365, 7), (364, 6), (365, 6), (366, 6), (367, 6), (368, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At02_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At02 k).1))
            (oneTwoThreeUpgradeMatrix (2, 2, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 03 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At03 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (363, 7), (362, 7), (361, 7), (360, 7),
    (359, 7), (358, 6), (359, 6), (360, 6), (361, 6), (362, 6), (363, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At03_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At03 k).1))
            (oneTwoThreeUpgradeMatrix (2, 3, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 04 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At04 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (357, 7), (356, 7), (355, 7), (354, 7), (353, 7),
    (352, 7), (351, 6), (352, 6), (353, 6), (354, 6), (355, 6), (356, 6), (357, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At04_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At04 k).1))
            (oneTwoThreeUpgradeMatrix (2, 4, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 05 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At05 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (350, 7), (349, 7), (348, 7), (347, 7), (346, 7), (345, 7),
    (344, 7), (343, 6), (344, 6), (345, 6), (346, 6), (347, 6), (348, 6), (349, 6),
    (350, 6), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At05_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At05 k).1))
            (oneTwoThreeUpgradeMatrix (2, 5, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 06 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At06 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (342, 7), (341, 7), (340, 7), (339, 7), (338, 7), (337, 7), (336, 7),
    (335, 7), (334, 6), (335, 6), (336, 6), (337, 6), (338, 6), (339, 6), (340, 6),
    (341, 6), (342, 6), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At06_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At06 k).1))
            (oneTwoThreeUpgradeMatrix (2, 6, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 07 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At07 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (333, 7), (332, 7), (331, 7), (330, 7), (329, 7), (328, 7), (327, 7),
    (326, 7), (325, 6), (326, 6), (327, 6), (328, 6), (329, 6), (330, 6), (331, 6),
    (332, 6), (333, 6), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At07_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At07 k).1))
            (oneTwoThreeUpgradeMatrix (2, 7, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 08 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At08 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (324, 5), (323, 5), (322, 5), (321, 5), (320, 5), (319, 5), (318, 5),
    (317, 5), (316, 4), (317, 4), (318, 4), (319, 4), (320, 4), (321, 4), (322, 4),
    (323, 4), (324, 4), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At08_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At08 k).1))
            (oneTwoThreeUpgradeMatrix (2, 8, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 09 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At09 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (333, 5), (332, 5), (331, 5), (330, 5), (329, 5), (328, 5), (327, 5),
    (326, 5), (325, 4), (326, 4), (327, 4), (328, 4), (329, 4), (330, 4), (331, 4),
    (332, 4), (333, 4), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At09_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At09 k).1))
            (oneTwoThreeUpgradeMatrix (2, 9, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 10 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At10 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (342, 5), (341, 5), (340, 5), (339, 5), (338, 5), (337, 5), (336, 5),
    (335, 5), (334, 4), (335, 4), (336, 4), (337, 4), (338, 4), (339, 4), (340, 4),
    (341, 4), (342, 4), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At10_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At10 k).1))
            (oneTwoThreeUpgradeMatrix (2, 10, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 11 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At11 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (350, 5), (349, 5), (348, 5), (347, 5), (346, 5), (345, 5),
    (344, 5), (343, 4), (344, 4), (345, 4), (346, 4), (347, 4), (348, 4), (349, 4),
    (350, 4), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At11_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At11 k).1))
            (oneTwoThreeUpgradeMatrix (2, 11, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 12 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At12 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (357, 5), (356, 5), (355, 5), (354, 5), (353, 5),
    (352, 5), (351, 4), (352, 4), (353, 4), (354, 4), (355, 4), (356, 4), (357, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At12_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At12 k).1))
            (oneTwoThreeUpgradeMatrix (2, 12, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 13 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At13 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (363, 5), (362, 5), (361, 5), (360, 5),
    (359, 5), (358, 4), (359, 4), (360, 4), (361, 4), (362, 4), (363, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At13_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At13 k).1))
            (oneTwoThreeUpgradeMatrix (2, 13, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 14 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At14 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (368, 5), (367, 5), (366, 5),
    (365, 5), (364, 4), (365, 4), (366, 4), (367, 4), (368, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeUpgradeLookup02At14_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At14 k).1))
            (oneTwoThreeUpgradeMatrix (2, 14, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 15 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At15 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup02At15_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At15 k).1))
            (oneTwoThreeUpgradeMatrix (2, 15, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup 02 16 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookup02At16 : Fin 21 → (Fin 415 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeUpgradeLookup02At16_checked :
    ∀ k : Fin 21,
      OneTwoThreeUpgradeValid (2, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeUpgradeMatrix
              (oneTwoThreeUpgradeRepresentativeCodes (oneTwoThreeUpgradeLookup02At16 k).1))
            (oneTwoThreeUpgradeMatrix (2, 16, k))
            (oneTwoThreeUpgradeSignedPermutations (oneTwoThreeUpgradeLookup02At16 k).2) =
          true :=
  by decide +kernel

/-- The one two three upgrade lookup block 02 table for finite certificate replay. -/
def oneTwoThreeUpgradeLookupBlock02 : Fin 17 → (Fin 21 → (Fin 415 × Fin 8)) :=
  ![oneTwoThreeUpgradeLookup02At00, oneTwoThreeUpgradeLookup02At01,
    oneTwoThreeUpgradeLookup02At02, oneTwoThreeUpgradeLookup02At03,
    oneTwoThreeUpgradeLookup02At04, oneTwoThreeUpgradeLookup02At05,
    oneTwoThreeUpgradeLookup02At06, oneTwoThreeUpgradeLookup02At07,
    oneTwoThreeUpgradeLookup02At08, oneTwoThreeUpgradeLookup02At09,
    oneTwoThreeUpgradeLookup02At10, oneTwoThreeUpgradeLookup02At11,
    oneTwoThreeUpgradeLookup02At12, oneTwoThreeUpgradeLookup02At13,
    oneTwoThreeUpgradeLookup02At14, oneTwoThreeUpgradeLookup02At15,
    oneTwoThreeUpgradeLookup02At16]

end Freely290
