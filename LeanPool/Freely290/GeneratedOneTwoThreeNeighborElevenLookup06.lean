/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeNeighborElevenEscalationRepresentatives

/-! # Generated one two three neighbor eleven lookup 06

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two three neighbor eleven upgrade lookup 06 00 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At00 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (306, 0), (307, 0), (308, 0), (309, 0), (310, 0), (309, 4), (308, 4), (307, 4),
    (306, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At00_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At00 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 0, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At00 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 01 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At01 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (311, 0), (312, 0),
    (313, 0), (314, 0), (315, 0), (316, 0), (317, 0), (316, 4), (315, 4), (314, 4),
    (313, 4), (312, 4), (311, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At01_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At01 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 1, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At01 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 02 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At02 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (318, 0), (319, 0), (320, 0),
    (321, 0), (322, 0), (323, 0), (324, 0), (325, 0), (324, 4), (323, 4), (322, 4),
    (321, 4), (320, 4), (319, 4), (318, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At02_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At02 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 2, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At02 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 03 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At03 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (326, 0), (327, 0), (328, 0),
    (329, 0), (330, 0), (331, 0), (332, 0), (333, 0), (334, 0), (333, 4), (332, 4),
    (331, 4), (330, 4), (329, 4), (328, 4), (327, 4), (326, 4), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At03_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At03 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 3, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At03 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 04 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At04 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (335, 0), (336, 0), (337, 0), (338, 0),
    (339, 0), (340, 0), (341, 0), (342, 0), (343, 0), (344, 0), (343, 4), (342, 4),
    (341, 4), (340, 4), (339, 4), (338, 4), (337, 4), (336, 4), (335, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At04_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At04 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 4, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At04 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 05 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At05 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (345, 0), (346, 0), (347, 0), (348, 0),
    (349, 0), (350, 0), (351, 0), (352, 0), (353, 0), (354, 0), (353, 4), (352, 4),
    (351, 4), (350, 4), (349, 4), (348, 4), (347, 4), (346, 4), (345, 4), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At05_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At05 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 5, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At05 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 06 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At06 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (355, 0), (356, 0), (357, 0), (358, 0), (359, 0),
    (360, 0), (361, 0), (362, 0), (363, 0), (364, 0), (365, 0), (364, 4), (363, 4),
    (362, 4), (361, 4), (360, 4), (359, 4), (358, 4), (357, 4), (356, 4), (355, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At06_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At06 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 6, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At06 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 07 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At07 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (366, 0), (367, 0), (368, 0), (369, 0), (370, 0),
    (371, 0), (372, 0), (373, 0), (374, 0), (375, 0), (376, 0), (375, 4), (374, 4),
    (373, 4), (372, 4), (371, 4), (370, 4), (369, 4), (368, 4), (367, 4), (366, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At07_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At07 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 7, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At07 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 08 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At08 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (377, 0), (378, 0), (379, 0), (380, 0), (381, 0),
    (382, 0), (383, 0), (384, 0), (385, 0), (386, 0), (387, 0), (386, 4), (385, 4),
    (384, 4), (383, 4), (382, 4), (381, 4), (380, 4), (379, 4), (378, 4), (377, 4),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At08_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At08 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 8, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At08 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 09 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At09 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (366, 2), (367, 2), (368, 2), (369, 2), (370, 2),
    (371, 2), (372, 2), (373, 2), (374, 2), (375, 2), (376, 2), (375, 6), (374, 6),
    (373, 6), (372, 6), (371, 6), (370, 6), (369, 6), (368, 6), (367, 6), (366, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At09_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At09 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 9, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At09 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 10 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At10 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (355, 2), (356, 2), (357, 2), (358, 2), (359, 2),
    (360, 2), (361, 2), (362, 2), (363, 2), (364, 2), (365, 2), (364, 6), (363, 6),
    (362, 6), (361, 6), (360, 6), (359, 6), (358, 6), (357, 6), (356, 6), (355, 6),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At10_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At10 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 10, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At10 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 11 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At11 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (345, 2), (346, 2), (347, 2), (348, 2),
    (349, 2), (350, 2), (351, 2), (352, 2), (353, 2), (354, 2), (353, 6), (352, 6),
    (351, 6), (350, 6), (349, 6), (348, 6), (347, 6), (346, 6), (345, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At11_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At11 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 11, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At11 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 12 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At12 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (335, 2), (336, 2), (337, 2), (338, 2),
    (339, 2), (340, 2), (341, 2), (342, 2), (343, 2), (344, 2), (343, 6), (342, 6),
    (341, 6), (340, 6), (339, 6), (338, 6), (337, 6), (336, 6), (335, 6), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At12_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At12 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 12, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At12 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 13 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At13 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (326, 2), (327, 2), (328, 2),
    (329, 2), (330, 2), (331, 2), (332, 2), (333, 2), (334, 2), (333, 6), (332, 6),
    (331, 6), (330, 6), (329, 6), (328, 6), (327, 6), (326, 6), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At13_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At13 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 13, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At13 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 14 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At14 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (318, 2), (319, 2), (320, 2),
    (321, 2), (322, 2), (323, 2), (324, 2), (325, 2), (324, 6), (323, 6), (322, 6),
    (321, 6), (320, 6), (319, 6), (318, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At14_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At14 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 14, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At14 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 15 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At15 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (311, 2), (312, 2),
    (313, 2), (314, 2), (315, 2), (316, 2), (317, 2), (316, 6), (315, 6), (314, 6),
    (313, 6), (312, 6), (311, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At15_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At15 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 15, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At15 k).2) =
          true :=
  by decide +kernel

/-- The one two three neighbor eleven upgrade lookup 06 16 table for finite certificate replay. -/
def oneTwoThreeNeighborElevenUpgradeLookup06At16 : Fin 29 → (Fin 388 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (306, 2), (307, 2), (308, 2), (309, 2), (310, 2), (309, 6), (308, 6), (307, 6),
    (306, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoThreeNeighborElevenUpgradeLookup06At16_checked :
    ∀ k : Fin 29,
      OneTwoThreeNeighborElevenUpgradeValid (6, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoThreeNeighborElevenUpgradeMatrix
              (oneTwoThreeNeighborElevenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborElevenUpgradeLookup06At16 k).1))
            (oneTwoThreeNeighborElevenUpgradeMatrix (6, 16, k))
            (oneTwoThreeNeighborElevenUpgradeAutomorphisms
              (oneTwoThreeNeighborElevenUpgradeLookup06At16 k).2) =
          true :=
  by decide +kernel

end Freely290
