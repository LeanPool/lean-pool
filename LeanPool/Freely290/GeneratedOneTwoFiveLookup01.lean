/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoFiveEscalationRepresentatives

/-! # Generated one two five lookup 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

/-- The one two five upgrade lookup 01 00 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At00 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At00_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 0, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At00 k).1))
            (oneTwoFiveUpgradeMatrix (1, 0, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At00 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At01 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At01_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 1, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At01 k).1))
            (oneTwoFiveUpgradeMatrix (1, 1, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At01 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 02 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At02 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At02_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 2, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At02 k).1))
            (oneTwoFiveUpgradeMatrix (1, 2, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At02 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 03 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At03 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (515, 0), (514, 0), (513, 0), (512, 1), (513, 1), (514, 1), (515, 1), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At03_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 3, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At03 k).1))
            (oneTwoFiveUpgradeMatrix (1, 3, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At03 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 04 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At04 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 0),
    (510, 0), (509, 0), (508, 0), (507, 0), (506, 1), (507, 1), (508, 1), (509, 1),
    (510, 1), (511, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup01At04_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 4, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At04 k).1))
            (oneTwoFiveUpgradeMatrix (1, 4, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At04 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 05 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At05 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (505, 0), (504, 0), (503, 0),
    (502, 0), (501, 0), (500, 0), (499, 0), (498, 1), (499, 1), (500, 1), (501, 1),
    (502, 1), (503, 1), (504, 1), (505, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At05_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 5, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At05 k).1))
            (oneTwoFiveUpgradeMatrix (1, 5, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At05 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 06 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At06 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (497, 0), (496, 0), (495, 0),
    (494, 0), (493, 0), (492, 0), (491, 0), (490, 0), (489, 1), (490, 1), (491, 1),
    (492, 1), (493, 1), (494, 1), (495, 1), (496, 1), (497, 1), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At06_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 6, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At06 k).1))
            (oneTwoFiveUpgradeMatrix (1, 6, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At06 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 07 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At07 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (488, 0), (487, 0), (486, 0),
    (485, 0), (484, 0), (483, 0), (482, 0), (481, 0), (480, 1), (481, 1), (482, 1),
    (483, 1), (484, 1), (485, 1), (486, 1), (487, 1), (488, 1), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At07_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 7, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At07 k).1))
            (oneTwoFiveUpgradeMatrix (1, 7, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At07 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 08 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At08 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (479, 2), (478, 2), (477, 2),
    (476, 2), (475, 2), (474, 2), (473, 2), (472, 2), (471, 3), (472, 3), (473, 3),
    (474, 3), (475, 3), (476, 3), (477, 3), (478, 3), (479, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At08_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 8, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At08 k).1))
            (oneTwoFiveUpgradeMatrix (1, 8, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At08 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 09 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At09 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (488, 2), (487, 2), (486, 2),
    (485, 2), (484, 2), (483, 2), (482, 2), (481, 2), (480, 3), (481, 3), (482, 3),
    (483, 3), (484, 3), (485, 3), (486, 3), (487, 3), (488, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At09_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 9, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At09 k).1))
            (oneTwoFiveUpgradeMatrix (1, 9, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At09 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 10 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At10 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (497, 2), (496, 2), (495, 2),
    (494, 2), (493, 2), (492, 2), (491, 2), (490, 2), (489, 3), (490, 3), (491, 3),
    (492, 3), (493, 3), (494, 3), (495, 3), (496, 3), (497, 3), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At10_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 10, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At10 k).1))
            (oneTwoFiveUpgradeMatrix (1, 10, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At10 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 11 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At11 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (505, 2), (504, 2), (503, 2),
    (502, 2), (501, 2), (500, 2), (499, 2), (498, 3), (499, 3), (500, 3), (501, 3),
    (502, 3), (503, 3), (504, 3), (505, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At11_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 11, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At11 k).1))
            (oneTwoFiveUpgradeMatrix (1, 11, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At11 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 12 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At12 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (511, 2),
    (510, 2), (509, 2), (508, 2), (507, 2), (506, 3), (507, 3), (508, 3), (509, 3),
    (510, 3), (511, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0)]

theorem oneTwoFiveUpgradeLookup01At12_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 12, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At12 k).1))
            (oneTwoFiveUpgradeMatrix (1, 12, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At12 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 13 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At13 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (515, 2), (514, 2), (513, 2), (512, 3), (513, 3), (514, 3), (515, 3), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At13_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 13, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At13 k).1))
            (oneTwoFiveUpgradeMatrix (1, 13, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At13 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 14 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At14 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At14_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 14, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At14 k).1))
            (oneTwoFiveUpgradeMatrix (1, 14, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At14 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 15 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At15 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At15_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 15, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At15 k).1))
            (oneTwoFiveUpgradeMatrix (1, 15, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At15 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup 01 16 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookup01At16 : Fin 29 → (Fin 530 × Fin 8) :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem oneTwoFiveUpgradeLookup01At16_checked :
    ∀ k : Fin 29,
      OneTwoFiveUpgradeValid (1, 16, k) →
        matrixChangeOfBasisCheck
            (oneTwoFiveUpgradeMatrix
              (oneTwoFiveUpgradeRepresentativeCodes (oneTwoFiveUpgradeLookup01At16 k).1))
            (oneTwoFiveUpgradeMatrix (1, 16, k))
            (oneTwoFiveUpgradeAutomorphisms (oneTwoFiveUpgradeLookup01At16 k).2) =
          true :=
  by decide +kernel

/-- The one two five upgrade lookup block 01 table for finite certificate replay. -/
def oneTwoFiveUpgradeLookupBlock01 : Fin 17 → (Fin 29 → (Fin 530 × Fin 8)) :=
  ![oneTwoFiveUpgradeLookup01At00, oneTwoFiveUpgradeLookup01At01,
    oneTwoFiveUpgradeLookup01At02, oneTwoFiveUpgradeLookup01At03,
    oneTwoFiveUpgradeLookup01At04, oneTwoFiveUpgradeLookup01At05,
    oneTwoFiveUpgradeLookup01At06, oneTwoFiveUpgradeLookup01At07,
    oneTwoFiveUpgradeLookup01At08, oneTwoFiveUpgradeLookup01At09,
    oneTwoFiveUpgradeLookup01At10, oneTwoFiveUpgradeLookup01At11,
    oneTwoFiveUpgradeLookup01At12, oneTwoFiveUpgradeLookup01At13,
    oneTwoFiveUpgradeLookup01At14, oneTwoFiveUpgradeLookup01At15,
    oneTwoFiveUpgradeLookup01At16]

end Freely290
