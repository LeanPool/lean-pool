/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveEscalationRepresentatives

/-! # Generated one two five lookup 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup 03 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At00 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At00 k).1))
            (oneTwoFiveUpgradeMatrix (3, 0, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At01 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (404, 0),
    (403, 0), (402, 0), (401, 0), (400, 0), (399, 1), (400, 1), (401, 1), (402, 1),
    (403, 1), (404, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup03At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At01 k).1))
            (oneTwoFiveUpgradeMatrix (3, 1, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 02 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At02 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (398, 0), (397, 0), (396, 0),
    (395, 0), (394, 0), (393, 0), (392, 0), (391, 0), (390, 1), (391, 1), (392, 1),
    (393, 1), (394, 1), (395, 1), (396, 1), (397, 1), (398, 1), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At02 k).1))
            (oneTwoFiveUpgradeMatrix (3, 2, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At03 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (389, 0), (388, 0), (387, 0), (386, 0),
    (385, 0), (384, 0), (383, 0), (382, 0), (381, 0), (380, 1), (381, 1), (382, 1),
    (383, 1), (384, 1), (385, 1), (386, 1), (387, 1), (388, 1), (389, 1), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At03 k).1))
            (oneTwoFiveUpgradeMatrix (3, 3, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 04 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At04 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (379, 0), (378, 0), (377, 0), (376, 0), (375, 0),
    (374, 0), (373, 0), (372, 0), (371, 0), (370, 0), (369, 1), (370, 1), (371, 1),
    (372, 1), (373, 1), (374, 1), (375, 1), (376, 1), (377, 1), (378, 1), (379, 1),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At04 k).1))
            (oneTwoFiveUpgradeMatrix (3, 4, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 05 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At05 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (368, 0), (367, 0), (366, 0), (365, 0), (364, 0), (363, 0),
    (362, 0), (361, 0), (360, 0), (359, 0), (358, 0), (357, 1), (358, 1), (359, 1),
    (360, 1), (361, 1), (362, 1), (363, 1), (364, 1), (365, 1), (366, 1), (367, 1),
    (368, 1), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At05 k).1))
            (oneTwoFiveUpgradeMatrix (3, 5, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 06 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At06 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (356, 0), (355, 0), (354, 0), (353, 0), (352, 0), (351, 0), (350, 0),
    (349, 0), (348, 0), (347, 0), (346, 0), (345, 0), (344, 1), (345, 1), (346, 1),
    (347, 1), (348, 1), (349, 1), (350, 1), (351, 1), (352, 1), (353, 1), (354, 1),
    (355, 1), (356, 1), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At06 k).1))
            (oneTwoFiveUpgradeMatrix (3, 6, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 07 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At07 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (343, 0), (342, 0), (341, 0), (340, 0), (339, 0), (338, 0), (337, 0),
    (336, 0), (335, 0), (334, 0), (333, 0), (332, 0), (331, 1), (332, 1), (333, 1),
    (334, 1), (335, 1), (336, 1), (337, 1), (338, 1), (339, 1), (340, 1), (341, 1),
    (342, 1), (343, 1), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At07 k).1))
            (oneTwoFiveUpgradeMatrix (3, 7, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 08 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At08 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (330, 2), (329, 2), (328, 2), (327, 2), (326, 2), (325, 2), (324, 2),
    (323, 2), (322, 2), (321, 2), (320, 2), (319, 2), (318, 3), (319, 3), (320, 3),
    (321, 3), (322, 3), (323, 3), (324, 3), (325, 3), (326, 3), (327, 3), (328, 3),
    (329, 3), (330, 3), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At08 k).1))
            (oneTwoFiveUpgradeMatrix (3, 8, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 09 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At09 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (343, 2), (342, 2), (341, 2), (340, 2), (339, 2), (338, 2), (337, 2),
    (336, 2), (335, 2), (334, 2), (333, 2), (332, 2), (331, 3), (332, 3), (333, 3),
    (334, 3), (335, 3), (336, 3), (337, 3), (338, 3), (339, 3), (340, 3), (341, 3),
    (342, 3), (343, 3), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At09 k).1))
            (oneTwoFiveUpgradeMatrix (3, 9, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 10 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At10 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (356, 2), (355, 2), (354, 2), (353, 2), (352, 2), (351, 2), (350, 2),
    (349, 2), (348, 2), (347, 2), (346, 2), (345, 2), (344, 3), (345, 3), (346, 3),
    (347, 3), (348, 3), (349, 3), (350, 3), (351, 3), (352, 3), (353, 3), (354, 3),
    (355, 3), (356, 3), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At10 k).1))
            (oneTwoFiveUpgradeMatrix (3, 10, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At11 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (368, 2), (367, 2), (366, 2), (365, 2), (364, 2), (363, 2),
    (362, 2), (361, 2), (360, 2), (359, 2), (358, 2), (357, 3), (358, 3), (359, 3),
    (360, 3), (361, 3), (362, 3), (363, 3), (364, 3), (365, 3), (366, 3), (367, 3),
    (368, 3), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At11 k).1))
            (oneTwoFiveUpgradeMatrix (3, 11, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At12 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (379, 2), (378, 2), (377, 2), (376, 2), (375, 2),
    (374, 2), (373, 2), (372, 2), (371, 2), (370, 2), (369, 3), (370, 3), (371, 3),
    (372, 3), (373, 3), (374, 3), (375, 3), (376, 3), (377, 3), (378, 3), (379, 3),
    (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At12 k).1))
            (oneTwoFiveUpgradeMatrix (3, 12, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 13 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At13 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (389, 2), (388, 2), (387, 2), (386, 2),
    (385, 2), (384, 2), (383, 2), (382, 2), (381, 2), (380, 3), (381, 3), (382, 3),
    (383, 3), (384, 3), (385, 3), (386, 3), (387, 3), (388, 3), (389, 3), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At13 k).1))
            (oneTwoFiveUpgradeMatrix (3, 13, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 14 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At14 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (398, 2), (397, 2), (396, 2),
    (395, 2), (394, 2), (393, 2), (392, 2), (391, 2), (390, 3), (391, 3), (392, 3),
    (393, 3), (394, 3), (395, 3), (396, 3), (397, 3), (398, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At14 k).1))
            (oneTwoFiveUpgradeMatrix (3, 14, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 15 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At15 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (404, 2),
    (403, 2), (402, 2), (401, 2), (400, 2), (399, 3), (400, 3), (401, 3), (402, 3),
    (403, 3), (404, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup03At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At15 k).1))
            (oneTwoFiveUpgradeMatrix (3, 15, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 03 16 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup03At16 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup03At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (3, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup03At16 k).1))
            (oneTwoFiveUpgradeMatrix (3, 16, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup03At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup block 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookupBlock03 : Fin 17 → (Fin 29 → (Fin 530 × Fin 8)) :=
  ![oneTwoFiveUpgradeLookup03At00, oneTwoFiveUpgradeLookup03At01,
    oneTwoFiveUpgradeLookup03At02, oneTwoFiveUpgradeLookup03At03,
    oneTwoFiveUpgradeLookup03At04, oneTwoFiveUpgradeLookup03At05,
    oneTwoFiveUpgradeLookup03At06, oneTwoFiveUpgradeLookup03At07,
    oneTwoFiveUpgradeLookup03At08, oneTwoFiveUpgradeLookup03At09,
    oneTwoFiveUpgradeLookup03At10, oneTwoFiveUpgradeLookup03At11,
    oneTwoFiveUpgradeLookup03At12, oneTwoFiveUpgradeLookup03At13,
    oneTwoFiveUpgradeLookup03At14, oneTwoFiveUpgradeLookup03At15,
    oneTwoFiveUpgradeLookup03At16]

end Freely290
